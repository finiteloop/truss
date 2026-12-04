#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-lifecycle.sh PLATFORM BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
platform=$1
case "$platform" in
    darwin)
        target=aarch64-apple-darwin; variant=macos
        docker_platform=linux/arm64; architecture=aarch64
        ;;
    linux)
        target=aarch64-unknown-linux-gnu; variant=linux
        docker_platform=linux/arm64; architecture=aarch64; loader=ld-linux-aarch64.so.1
        ;;
    linux-amd64)
        platform=linux
        target=x86_64-unknown-linux-gnu; variant=linux
        docker_platform=linux/amd64; architecture=x86_64; loader=ld-linux-x86-64.so.2
        ;;
    *) printf 'unsupported PostgreSQL fixture platform %s\n' "$platform" >&2; exit 2 ;;
esac
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
postgres=sha256:5773fe724c49c42a7a9ca70202e11e1dff21fb7235b335a73f39297d200b73a2
builder=sha256:82150a52ec202c1b14d7817e14516c392bb7f5cfebd88f1ed531cb37ebd39922
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
openssl_fixture="$checkout/library/network/tls-stream/tests/openssl"
tls_fixture="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
provider="$here/client"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-postgres-$platform.XXXXXX")
container=
peer=
cleanup() {
    if [ -n "$container" ]; then
        docker --context "$context" rm --force --volumes "$container" >/dev/null 2>&1 || :
    fi
    if [ -n "$peer" ]; then
        kill "$peer" 2>/dev/null || :
        wait "$peer" 2>/dev/null || :
    fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

app="$work/lifecycle"
bundle="$work/bundle"
mkdir "$app"
lifecycle="$provider/macos/tests/lifecycle"
cp "$lifecycle/main.truss" "$lifecycle/portal.truss" \
    "$lifecycle/typed_columns.truss" "$lifecycle/cancel.truss" "$checkout/library/database/sql/tests/driver/expect.truss" "$app/"
cp "$provider/$variant/tests/lifecycle/package.truss" "$provider/$variant/tests/lifecycle/package.lock" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
sh "$provider/linux/sync-sources.sh" --check

if [ "$platform" = darwin ]; then
    rejected="$work/stale-column"
    mkdir "$rejected"
    cp "$app/package.truss" "$app/package.lock" "$rejected/"
    cp -R "$app/packages" "$rejected/packages"
    cp "$lifecycle/column-after-finish-reject.truss" "$rejected/main.truss"
    for compiler in "$bootstrap" "$self_hosted"; do
        if env PATH=/nonexistent "$compiler" check --offline --locked "$rejected" > "$work/rejected-column.txt" 2>&1; then
            printf 'accepted column access after finish\n' >&2
            exit 1
        fi
        grep -Fq column_byte "$work/rejected-column.txt"
        grep -Eq 'precondition of column_byte is not established|call precondition is not established' "$work/rejected-column.txt"
    done
fi

docker --context "$context" run --rm --pull never --network none --platform "$docker_platform" \
    --mount "type=bind,source=$openssl_fixture,target=/openssl-fixture,readonly" \
    --mount "type=bind,source=$here/test-fixtures,target=/postgres-fixture,readonly" \
    --mount "type=bind,source=$work,target=/out" "$builder" sh -ceu '
        test "$(uname -m)" = "$2"
        if [ "$1" = linux ]; then
            cc -std=c11 -O2 -static -Wall -Wextra -Werror /postgres-fixture/plaintext-peer.c -o /out/plaintext-peer
        fi
        mkdir /out/certificates
        . /openssl-fixture/fixture-certs.sh
        create_fixture_certificates /usr/bin/openssl /out/certificates
    ' sh "$platform" "$architecture"

sh "$tls_fixture" "$bootstrap" "$target" "$app" "$bundle"
if [ "$platform" = darwin ]; then
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/test-fixtures/plaintext-peer.c" -o "$work/plaintext-peer"
    "$bootstrap" build-native "$app" "$bundle" c0
    "$bootstrap" build-native --compiler "$self_hosted" "$app" "$bundle" c2
    for stage in c0 c2; do
        "$bootstrap" verify-native --bound --package "$app" "$bundle" "$stage"
    done
    "$bootstrap" verify "$app" --host --image "$bundle/c2" > "$work/linked-c2.txt"
    for symbol in open call close; do
        grep -Fq "assumption darwin.libtruss-tls-engine.truss_tls_engine_$symbol.v1" "$work/linked-c2.txt"
    done
else
    "$bootstrap" build-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    "$bootstrap" build-native --compiler "$self_hosted" --linux-tls-engine --target "$target" "$app" "$bundle" c2
    "$bootstrap" verify-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    "$bootstrap" verify-native --compiler "$self_hosted" --linux-tls-engine --target "$target" --replay-only "$app" "$bundle" c2
fi

if [ "$platform" = darwin ]; then
    set -- --publish 127.0.0.1::5432/tcp
else
    set -- --network none
fi
container=$(docker --context "$context" run --detach --rm --pull never --platform "$docker_platform" "$@" \
    --mount "type=bind,source=$work,target=/fixture,readonly" --tmpfs /var/lib/postgresql:rw,size=134217728 \
    --env POSTGRES_DB=truss_provider --env POSTGRES_PASSWORD=truss-disposable-admin \
    --env POSTGRES_INITDB_ARGS=--auth-host=scram-sha-256 \
    --env POSTGRES_HOST_AUTH_METHOD=scram-sha-256 --entrypoint /bin/sh "$postgres" -ceu '
        mkdir /tmp/truss-certs
        cp /fixture/certificates/server.pem /fixture/certificates/server.key /tmp/truss-certs/
        chown -R postgres:postgres /tmp/truss-certs
        chmod 600 /tmp/truss-certs/server.key
        exec /usr/local/bin/docker-entrypoint.sh postgres -c ssl=on -c bytea_output=escape \
            -c ssl_cert_file=/tmp/truss-certs/server.pem -c ssl_key_file=/tmp/truss-certs/server.key
    ')
waited=0
until docker --context "$context" exec "$container" pg_isready -q -h 127.0.0.1; do
    waited=$((waited + 1))
    if [ "$waited" -ge 100 ]; then docker --context "$context" logs "$container"; exit 1; fi
    sleep 0.2
done
sql() {
    docker --context "$context" exec --user postgres "$container" \
        psql -qAt -U postgres -d truss_provider -v ON_ERROR_STOP=1 -c "$1"
}
port() {
    mapping=$(docker --context "$context" port "$container" "$1/tcp")
    case "$mapping" in
        127.0.0.1:*) number=${mapping#127.0.0.1:} ;;
        *) printf 'unexpected PostgreSQL fixture loopback mapping\n' >&2; exit 1 ;;
    esac
    case "$number" in ""|*[!0-9]*) exit 1 ;; esac
    printf '%s\n' "$number"
}
if [ "$platform" = darwin ]; then
    postgres_port=$(port 5432)
    certs="$work/certificates"
else
    postgres_port=5432
    certs=/fixture/certificates
fi
docker --context "$context" exec --user postgres "$container" postgres --version | grep -E '^postgres \(PostgreSQL\) 18\.1[[:space:]]|^postgres \(PostgreSQL\) 18\.1$'
password=$(printf '%0256d' 0)
sql "CREATE ROLE truss_client LOGIN PASSWORD '$password'"
sql 'CREATE TABLE counter (id bigint PRIMARY KEY, value bigint NOT NULL); GRANT SELECT, UPDATE ON counter TO truss_client'

client() {
    stage=$1
    description=$2
    target_config=$(printf '127.0.0.1\n%s\n%s\n%s\ntruss_client\ntruss_provider\n%s' "$3" "$4" "$5" "$6")
    status=0
    if [ "$platform" = darwin ]; then
        env -i "$bundle/$stage" "$target_config" "$7" || status=$?
    else
        docker --context "$context" exec "$container" timeout 30 env -i \
            "/fixture/bundle/$loader" --inhibit-cache --library-path /fixture/bundle \
            "/fixture/bundle/$stage" "$target_config" "$7" || status=$?
    fi
    printf '%s %s status %s (expected 0)\n' "$stage" "$description" "$status"
    [ "$status" -eq 0 ]
}
wait_protocol_limit() {
    waited=0
    until [ "$(sql 'SHOW ssl_max_protocol_version')" = "$1" ]; do
        waited=$((waited + 1))
        if [ "$waited" -ge 30 ]; then
            printf 'PostgreSQL TLS maximum version was not reloaded\n' >&2
            exit 1
        fi
        sleep 0.2
    done
}

max_protocol=$(sql 'SHOW ssl_max_protocol_version')
root="$certs/trusted.pem"
for stage in c0 c2; do
    sql 'TRUNCATE TABLE counter; INSERT INTO counter VALUES (1, 0)'
    client "$stage" queries "$postgres_port" fixture.local "$root" "$password" q
    client "$stage" reopen "$postgres_port" fixture.local "$root" "$password" r
    client "$stage" cancel-transfer "$postgres_port" fixture.local "$root" "$password" a
    test "$(sql 'SELECT value FROM counter WHERE id = 1')" = 42
    client "$stage" lost-peer "$postgres_port" fixture.local "$root" "$password" d
    client "$stage" portal-progression "$postgres_port" fixture.local "$root" "$password" p
    client "$stage" portal-loss "$postgres_port" fixture.local "$root" "$password" k

    client "$stage" typed-columns "$postgres_port" fixture.local "$root" "$password" c
    client "$stage" column-size-limit "$postgres_port" fixture.local "$root" "$password" l
    client "$stage" row-size-limit "$postgres_port" fixture.local "$root" "$password" m
    client "$stage" column-count-limit "$postgres_port" fixture.local "$root" "$password" n
    client "$stage" unsupported-column-type "$postgres_port" fixture.local "$root" "$password" t
    client "$stage" oversized-portal-row "$postgres_port" fixture.local "$root" "$password" v
    client "$stage" wrong-name "$postgres_port" wrong.local "$root" "$password" f
    client "$stage" wrong-root "$postgres_port" fixture.local "$certs/wrong.pem" "$password" f
    client "$stage" wrong-password "$postgres_port" fixture.local "$root" wrong-password f
    client "$stage" invalid-target "$postgres_port" fixture.local trust-relative.pem "$password" i
    client "$stage" oversized-password "$postgres_port" fixture.local "$root" "${password}x" i

    if [ "$platform" = darwin ]; then
        "$work/plaintext-peer" --ephemeral > "$work/peer.log" 2>&1 &
    else
        docker --context "$context" exec "$container" /fixture/plaintext-peer > "$work/peer.log" 2>&1 &
    fi
    peer=$!
    waited=0
    until plaintext_port=$(sed -n 's/^ready \([0-9][0-9]*\)$/\1/p' "$work/peer.log") && [ -n "$plaintext_port" ]; do
        waited=$((waited + 1))
        if [ "$waited" -ge 30 ] || ! kill -0 "$peer" 2>/dev/null; then cat "$work/peer.log"; exit 1; fi
        sleep 0.2
    done
    client "$stage" plaintext "$plaintext_port" fixture.local "$root" "$password" f
    peer_status=0
    wait "$peer" || peer_status=$?
    peer=
    if [ "$peer_status" -ne 0 ]; then cat "$work/peer.log"; exit 1; fi
    grep -Fx 'direct ClientHello with postgresql ALPN and no plaintext fallback' "$work/peer.log"

    sql "ALTER SYSTEM SET ssl_max_protocol_version = 'TLSv1.2'"
    sql 'SELECT pg_reload_conf()' >/dev/null
    wait_protocol_limit TLSv1.2
    client "$stage" tls12-only "$postgres_port" fixture.local "$root" "$password" f
    sql 'ALTER SYSTEM RESET ssl_max_protocol_version'
    sql 'SELECT pg_reload_conf()' >/dev/null
    wait_protocol_limit "$max_protocol"
done
printf '%s %s PostgreSQL direct TLS lifecycle passed on C0 and C2\n' "$architecture" "$platform"

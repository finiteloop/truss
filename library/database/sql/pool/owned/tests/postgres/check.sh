#!/bin/sh
set -eu

proof_only=false
if [ "${1:-}" = --proof-only ]; then
    proof_only=true
    shift
fi
if [ "$#" -ne 3 ]; then
    printf 'usage: sh check.sh [--proof-only] PLATFORM BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
platform=$1
case "$platform" in
    darwin) target=aarch64-apple-darwin; variant=macos ;;
    linux) target=aarch64-unknown-linux-gnu; variant=linux ;;
    *) printf 'unsupported fixture platform %s\n' "$platform" >&2; exit 2 ;;
esac
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
pool=$(CDPATH= cd -- "$here/../.." && pwd -P)
checkout=$(CDPATH= cd -- "$pool/../../../../.." && pwd -P)
openssl_fixture="$checkout/library/network/tls-stream/tests/openssl"
tls_fixture="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
release="$pool/postgres"
published="$release/$variant"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-postgres-pool-$platform.XXXXXX")
app="$work/app"
provider="$work/provider"
implementation="$provider/$variant"
bundle="$work/bundle"
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
postgres=sha256:5773fe724c49c42a7a9ca70202e11e1dff21fb7235b335a73f39297d200b73a2
builder=sha256:82150a52ec202c1b14d7817e14516c392bb7f5cfebd88f1ed531cb37ebd39922
container=
relay_pid=
client_pid=
cleanup() {
    if [ -n "$relay_pid" ]; then kill "$relay_pid" 2>/dev/null || :; fi
    if [ -n "$client_pid" ]; then kill "$client_pid" 2>/dev/null || :; fi
    if [ -n "$container" ]; then docker --context "$context" rm --force --volumes "$container" >/dev/null 2>&1 || :; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

cmp "$pool/sqlite/macos/inline_owned_pool.truss" "$published/inline_owned_pool.truss"
mkdir -p "$app" "$implementation"
cp "$here/darwin/main.truss" "$here/darwin/rows.truss" "$here/darwin/lost-commit.truss" \
    "$checkout/library/database/sql/tests/driver/expect.truss" \
    "$here/$platform/package.truss" "$here/$platform/package.lock" "$app/"
cp "$release/package.truss" "$release/package.lock" "$provider/"
cp "$published/inline_owned_pool.truss" "$published/package.truss" "$published/package.proof" "$implementation/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$provider"

for compiler in "$bootstrap" "$self_hosted"; do
    env PATH=/nonexistent "$compiler" proof check "$provider" --target "$target"
    rm "$implementation/package.proof"
    env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target"
    cmp "$published/package.proof" "$implementation/package.proof"
    sed 's/D.transaction_active(owner)/D.autocommit(owner)/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    if env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target" > "$work/reject.log" 2>&1; then
        printf 'accepted false autocommit after begin: %s\n' "$compiler" >&2
        exit 1
    fi
    grep -q 'begin' "$work/reject.log" && grep -Eq \
        'could not prove an affine source obligation|package.proof does not support these declarations yet' \
        "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
    cmp "$published/package.proof" "$implementation/package.proof"
    cp "$published/inline_owned_pool.truss" "$implementation/"
done
printf '%s PostgreSQL pool passed cross-stage replay, identical proof authoring, and rejection\n' "$platform"
if $proof_only; then exit 0; fi

# The pinned builder creates local certificates and the independent SQL fault peer.
docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$openssl_fixture,target=/openssl-fixture,readonly" \
    --mount "type=bind,source=$here,target=/pool-fixture,readonly" \
    --mount "type=bind,source=$work,target=/out" "$builder" sh -ceu '
        test "$(uname -m)" = aarch64
        if [ "$1" = linux ]; then
            cc -std=c11 -O2 -Wall -Wextra -Werror /pool-fixture/commit-ack-relay.c \
                -o /out/commit-ack-relay -lssl -lcrypto
        fi
        mkdir /out/certificates
        . /openssl-fixture/fixture-certs.sh
        create_fixture_certificates /usr/bin/openssl /out/certificates
    ' sh "$platform"

sh "$tls_fixture" "$bootstrap" "$target" "$app" "$bundle"
if [ "$platform" = darwin ]; then
    prefix=${TRUSS_OPENSSL_PREFIX:-/opt/homebrew/Cellar/openssl@3/3.6.3}
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I"$prefix/include" -L"$prefix/lib" \
        "$here/commit-ack-relay.c" -o "$work/commit-ack-relay" -lssl -lcrypto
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
container=$(docker --context "$context" run --detach --rm --pull never --platform linux/arm64 "$@" \
    --mount "type=bind,source=$work,target=/fixture,readonly" --tmpfs /var/lib/postgresql:rw,size=134217728 \
    --env POSTGRES_DB=truss_provider --env POSTGRES_PASSWORD=truss-disposable-admin \
    --env POSTGRES_INITDB_ARGS=--auth-host=scram-sha-256 \
    --env POSTGRES_HOST_AUTH_METHOD=scram-sha-256 --entrypoint /bin/sh "$postgres" -ceu '
        mkdir /tmp/truss-certs
        cp /fixture/certificates/server.pem /fixture/certificates/server.key /tmp/truss-certs/
        chown -R postgres:postgres /tmp/truss-certs
        chmod 600 /tmp/truss-certs/server.key
        exec /usr/local/bin/docker-entrypoint.sh postgres -c ssl=on \
            -c ssl_cert_file=/tmp/truss-certs/server.pem -c ssl_key_file=/tmp/truss-certs/server.key
    ')
waited=0
until docker --context "$context" exec "$container" pg_isready -q -h 127.0.0.1; do
    waited=$((waited + 1))
    if [ "$waited" -ge 100 ]; then docker --context "$context" logs "$container"; exit 1; fi
    sleep 0.2
done
psql() {
    docker --context "$context" exec -i --user postgres "$container" \
        psql -qAt -U postgres -d truss_provider -v ON_ERROR_STOP=1 "$@"
}
if [ "$platform" = darwin ]; then
    address=$(docker --context "$context" port "$container" 5432/tcp)
    case "$address" in
        127.0.0.1:*) port=${address#127.0.0.1:} ;;
        *) printf 'expected PostgreSQL loopback port\n' >&2; exit 1 ;;
    esac
    case "$port" in ""|*[!0-9]*) exit 1 ;; esac
    certs="$work/certificates"
else
    port=5432
    certs=/fixture/certificates
fi
docker --context "$context" exec --user postgres "$container" postgres --version | grep -E '^postgres \(PostgreSQL\) 18\.1[[:space:]]|^postgres \(PostgreSQL\) 18\.1$'
password=$(printf '%0256d' 0)
psql -c "CREATE ROLE truss_client LOGIN PASSWORD '$password'"
psql -c 'CREATE TABLE counter (id bigint PRIMARY KEY, value bigint NOT NULL); GRANT SELECT, UPDATE ON counter TO truss_client'
psql -v table=counter < "$checkout/library/database/postgres/test-fixtures/commit-fault.sql"

invoke_client() {
    target_config=$(printf '127.0.0.1\n%s\n%s\n%s\ntruss_client\ntruss_provider\n%s' "$1" "$3" "$4" "$password")
    if [ "$platform" = darwin ]; then
        env -i "$bundle/$stage" "$target_config" "$2"
    else
        docker --context "$context" exec "$container" timeout 30 env -i \
            /fixture/bundle/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture/bundle \
            "/fixture/bundle/$stage" "$target_config" "$2"
    fi
}
client() {
    rc=0
    invoke_client "$port" "$2" "$3" "$4" || rc=$?
    printf '%s %s status %s (expected 0)\n' "$stage" "$1" "$rc"
    [ "$rc" -eq 0 ]
}
durable_values() {
    psql -c "SELECT string_agg(value::text, ',' ORDER BY id) FROM counter"
}
wait_relay_line() {
    for waited in $(seq 1 50); do
        if grep -Eq "$1" "$relay_log"; then return 0; fi
        if ! kill -0 "$relay_pid" 2>/dev/null; then break; fi
        sleep 0.1
    done
    cat "$relay_log" >&2
    return 1
}
drop_commit_acknowledgement() {
    relay_log="$work/relay-$stage.log"
    release="$work/release-$stage"
    if [ "$platform" = darwin ]; then
        "$work/commit-ack-relay" "$port" "$certs/server.pem" "$certs/server.key" \
            "$certs/trusted.pem" "$release" > "$relay_log" 2>&1 &
    else
        docker --context "$context" exec "$container" \
            /fixture/bundle/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture/bundle \
            /fixture/commit-ack-relay "$port" "$certs/server.pem" "$certs/server.key" \
            "$certs/trusted.pem" "/fixture/release-$stage" > "$relay_log" 2>&1 &
    fi
    relay_pid=$!
    wait_relay_line '^ready [0-9]+$'
    relay_port=$(sed -n 's/^ready \([0-9][0-9]*\)$/\1/p' "$relay_log")
    invoke_client "$relay_port" l fixture.local "$certs/trusted.pem" > "$work/commit-$stage.log" 2>&1 &
    client_pid=$!
    wait_relay_line '^held COMMIT acknowledgement and idle ReadyForQuery$'
    visible=$(durable_values)
    test "$visible" = 903,20
    kill -0 "$client_pid" "$relay_pid"
    printf '%s independent psql observed %s while COMMIT acknowledgement was held\n' "$stage" "$visible"
    : > "$release"
    rc=0
    wait "$client_pid" || rc=$?
    client_pid=
    printf '%s commit-acknowledgement-lost status %s (expected 0)\n' "$stage" "$rc"
    if [ "$rc" -ne 0 ]; then
        cat "$relay_log" "$work/commit-$stage.log" >&2
        return 1
    fi
    wait "$relay_pid" || { cat "$relay_log" >&2; return 1; }
    relay_pid=
    grep -Fx 'closed original connection with COMMIT acknowledgement withheld' "$relay_log"
    grep -Fx 'forwarded replacement connection through Terminate' "$relay_log"
    test "$(durable_values)" = 903,20
    printf '%s verified retired original, rejected stale generation, and generation-2 read of 903\n' "$stage"
}
test "$(psql -c 'SHOW synchronous_commit')" = on
test "$(psql -c 'SHOW fsync')" = on
for stage in c0 c2; do
    psql -c 'TRUNCATE TABLE counter; INSERT INTO counter VALUES (1, 10), (2, 20)'
    client two-live-leases q fixture.local "$certs/trusted.pem"
    client typed-portal-rows p fixture.local "$certs/trusted.pem"
    test "$(durable_values)" = 10,20
    printf '%s confirmed psql values 10,20 after rollback and dirty retirement\n' "$stage"
    client commit-rejected r fixture.local "$certs/trusted.pem"
    test "$(durable_values)" = 10,20
    client commit-interrupted u fixture.local "$certs/trusted.pem"
    test "$(durable_values)" = 10,20
    printf '%s confirmed psql values 10,20 after rejected and interrupted commits\n' "$stage"
    client wrong-name f wrong.local "$certs/trusted.pem"
    client wrong-root f fixture.local "$certs/wrong.pem"
    client invalid-target i fixture.local relative.pem
    drop_commit_acknowledgement
    printf '%s image-sha256 %s\n' "$stage" "$(sha256 "$bundle/$stage")"
done
test "$(docker --context "$context" logs "$container" 2>&1 | grep -c 'LOG:.*truss fixture interrupted COMMIT')" -eq 2
test "$(docker --context "$context" logs "$container" 2>&1 | grep -c 'ERROR:.*truss fixture rejected COMMIT')" -eq 2
printf 'ARM64 %s PostgreSQL opaque pool passed on C0 and C2\n' "$platform"

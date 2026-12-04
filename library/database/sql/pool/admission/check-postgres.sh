#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-postgres.sh BOOTSTRAP SELF_HOSTED LINUX_TLS_ENGINE_DIRECTORY\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
assets=$3
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
target=aarch64-unknown-linux-gnu
cert_fixture="$checkout/library/network/tls-stream/tests/openssl"
stage_native="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
image=sha256:5773fe724c49c42a7a9ca70202e11e1dff21fb7235b335a73f39297d200b73a2
builder=sha256:82150a52ec202c1b14d7817e14516c392bb7f5cfebd88f1ed531cb37ebd39922
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sql-admission-postgres.XXXXXX")
server=
cleanup() {
    if [ -n "$server" ]; then docker --context "$context" rm --force --volumes "$server" >/dev/null 2>&1 || :; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

source="$here/tests/concurrent"
profile="$source/linux-postgres"
app="$work/app"
bundle="$work/bundle"
mkdir "$app"
cp "$source/main.truss" "$source/transport.truss" "$source/coordinator.truss" \
    "$profile/backend.truss" "$profile/package.truss" "$profile/package.lock" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
TRUSS_RUSTLS_NATIVE_DIR="$assets" sh "$stage_native" "$bootstrap" "$target" "$app" "$bundle"
env PATH=/nonexistent "$bootstrap" build-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" \
    --linux-tls-engine --target "$target" "$app" "$bundle" c2
env PATH=/nonexistent "$bootstrap" verify-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
env PATH=/nonexistent "$bootstrap" verify-native --compiler "$self_hosted" \
    --linux-tls-engine --target "$target" --replay-only "$app" "$bundle" c2

docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture" \
    --mount "type=bind,source=$cert_fixture,target=/tls-fixture,readonly" "$builder" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            readelf --wide --file-header --program-headers --dynamic --use-dynamic --relocs \
                "/fixture/bundle/$stage" > /tmp/elf-audit
            grep -Fq AArch64 /tmp/elf-audit
            grep -Fq GNU_RELRO /tmp/elf-audit
            grep -Fq "\$ORIGIN/libtruss_tls_engine.so.1" /tmp/elf-audit
            test "$(grep -c R_AARCH64_GLOB_DAT /tmp/elf-audit)" -eq 3
            for symbol in open call close; do
                grep -Eq "R_AARCH64_GLOB_DAT.*truss_tls_engine_$symbol" /tmp/elf-audit
            done
        done
        mkdir /fixture/certificates
        . /tls-fixture/fixture-certs.sh
        create_fixture_certificates /usr/bin/openssl /fixture/certificates
    '
server=$(docker --context "$context" run --detach --rm --pull never --platform linux/arm64 --network none \
    --mount "type=bind,source=$work,target=/fixture,readonly" --tmpfs /var/lib/postgresql:rw,size=134217728 \
    --env POSTGRES_DB=truss_provider --env POSTGRES_PASSWORD=truss-disposable-admin \
    --env POSTGRES_INITDB_ARGS=--auth-host=scram-sha-256 --env POSTGRES_HOST_AUTH_METHOD=scram-sha-256 \
    --entrypoint /bin/sh "$image" -ceu '
        mkdir /tmp/truss-certs
        cp /fixture/certificates/server.pem /fixture/certificates/server.key /tmp/truss-certs/
        chown -R postgres:postgres /tmp/truss-certs
        chmod 600 /tmp/truss-certs/server.key
        exec /usr/local/bin/docker-entrypoint.sh postgres -c ssl=on \
            -c ssl_cert_file=/tmp/truss-certs/server.pem -c ssl_key_file=/tmp/truss-certs/server.key
    ')
attempt=0
until docker --context "$context" exec "$server" pg_isready -q -h 127.0.0.1; do
    attempt=$((attempt + 1))
    if [ "$attempt" -ge 100 ]; then docker --context "$context" logs "$server"; exit 1; fi
    sleep 0.2
done
docker --context "$context" exec --user postgres "$server" postgres --version | grep -E '^postgres \(PostgreSQL\) 18\.1([[:space:]]|$)'
password=$(printf '%0256d' 0)
docker --context "$context" exec --user postgres "$server" psql -qAt -v ON_ERROR_STOP=1 -U postgres \
    -d truss_provider -c "CREATE ROLE truss_client LOGIN PASSWORD '$password'"
config=$(printf '127.0.0.1\n5432\nfixture.local\n/fixture/certificates/trusted.pem\ntruss_client\ntruss_provider\n%s' "$password")
for stage in c0 c2; do
    docker --context "$context" exec "$server" timeout 20 env -i \
        /fixture/bundle/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture/bundle "/fixture/bundle/$stage" "$config"
    printf 'linux-postgres %s passed concurrent admission and retirement\n' "$stage"
done

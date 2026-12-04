#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check.sh [--amd64] BOOTSTRAP SELF_HOSTED APPROVED_ENGINE_DIRECTORY\n' >&2
    printf 'Set TRUSS_DOCKER_PLATFORM to select the helper platform, and TRUSS_POSTGRES_IMAGE_ID and TRUSS_RUNNER_IMAGE_ID to select cached images.\n' >&2
    exit 2
}

if [ "${1-}" = --amd64 ]; then
    shift
    target=x86_64-unknown-linux-gnu
    loader=ld-linux-x86-64.so.2
else
    target=aarch64-unknown-linux-gnu
    loader=ld-linux-aarch64.so.1
fi
native_lock=package.linux-native.lock
[ "$#" -eq 3 ] || usage
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
approved=$(CDPATH= cd -- "$3" && pwd -P)
context=${TRUSS_DOCKER_CONTEXT:-$(docker context show)}
engine=$(docker --context "$context" info --format '{{.OSType}}/{{.Architecture}}')
case "$engine" in
    linux/aarch64|linux/arm64) engine_platform=linux/arm64 ;;
    linux/x86_64|linux/amd64) engine_platform=linux/amd64 ;;
    *) printf 'Unsupported Docker engine platform: %s\n' "$engine" >&2; exit 1 ;;
esac
platform=${TRUSS_DOCKER_PLATFORM:-$engine_platform}
case "$platform" in
    linux/arm64)
        runner_arch=aarch64
        postgres=${TRUSS_POSTGRES_IMAGE_ID:-sha256:5773fe724c49c42a7a9ca70202e11e1dff21fb7235b335a73f39297d200b73a2}
        runner=${TRUSS_RUNNER_IMAGE_ID:-sha256:82150a52ec202c1b14d7817e14516c392bb7f5cfebd88f1ed531cb37ebd39922}
        ;;
    linux/amd64)
        runner_arch=x86_64
        postgres=${TRUSS_POSTGRES_IMAGE_ID-}
        runner=${TRUSS_RUNNER_IMAGE_ID-}
        ;;
    *) printf 'Unsupported Docker helper platform: %s\n' "$platform" >&2; exit 1 ;;
esac

check_image() {
    digest=${2#sha256:}
    if [ "$digest" = "$2" ] || [ "${#digest}" -ne 64 ]; then
        printf '%s must be a cached %s image ID in the form sha256:<64 hex digits>.\n' "$1" "$platform" >&2
        exit 1
    fi
    case "$digest" in
        *[!0123456789abcdef]*) printf '%s has an invalid image ID.\n' "$1" >&2; exit 1 ;;
    esac
    selected=$(docker --context "$context" image inspect --format '{{.Os}}/{{.Architecture}}' "$2")
    if [ "$selected" != "$platform" ]; then
        printf '%s selects %s, expected %s.\n' "$1" "$selected" "$platform" >&2
        exit 1
    fi
}
check_image TRUSS_POSTGRES_IMAGE_ID "$postgres"
check_image TRUSS_RUNNER_IMAGE_ID "$runner"
printf 'Testing %s with %s Docker helpers on a %s Docker engine\n' "$target" "$platform" "$engine_platform"

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-web-database-linux.XXXXXX")
container=
cleanup() {
    if [ -n "$container" ]; then
        docker --context "$context" rm --force --volumes "$container" >/dev/null 2>&1 || :
    fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

runtime="$work/runtime"
bundle="$runtime/bundle"
app="$work/app"
tls_fixture="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
mkdir "$runtime" "$app"
cp "$here/../"*.truss "$here/../package.lock" "$app/"
cp "$here/../scheduling/counter_admission.truss" "$app/"
cp "$here/../../counter.truss" "$here/../../form.truss" "$here/../../json.truss" \
    "$here/../../request.truss" "$here/../../routes.truss" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
TRUSS_RUSTLS_NATIVE_DIR="$approved" sh "$tls_fixture" "$bootstrap" "$target" "$app" "$bundle"
awk -v target="$target" -f "$checkout/tools/project-target-lock.awk" "$here/$native_lock" > "$work/approved-native.lock"
cmp "$work/approved-native.lock" "$bundle/$native_lock"

env PATH=/nonexistent "$bootstrap" build-native --linux-tls-engine --target "$target" "$app" "$bundle" web-database-c0
env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" --linux-tls-engine --target "$target" \
    "$app" "$bundle" web-database-c2
env PATH=/nonexistent "$bootstrap" verify-native --linux-tls-engine --target "$target" "$app" "$bundle" web-database-c0
env PATH=/nonexistent "$bootstrap" verify-native --compiler "$self_hosted" --linux-tls-engine --target "$target" --replay-only \
    "$app" "$bundle" web-database-c2

for stage in c0 c2; do
    cat > "$runtime/$stage" <<RUNNER
#!/bin/sh
exec env -i /fixture/bundle/$loader --inhibit-cache --library-path /fixture/bundle /fixture/bundle/web-database-$stage "\$@"
RUNNER
    chmod 755 "$runtime/$stage"
done

cp "$here/../test_https.py" "$checkout/library/network/tls-stream/tests/openssl/fixture-certs.sh" "$runtime/"
fixture_password=$(printf '%0256d' 0)
printf '%s' "$fixture_password" > "$runtime/password"
docker --context "$context" run --rm --pull never --network none --platform "$platform" \
    --mount "type=bind,source=$runtime,target=/fixture" --entrypoint /bin/sh "$runner" -ceu '
        . /fixture/fixture-certs.sh
        for directory in /fixture/https-certs /fixture/database-certs; do
            mkdir "$directory"
            create_fixture_certificates /usr/bin/openssl "$directory"
        done
    '
container=$(docker --context "$context" run --detach --rm --pull never --network none --platform "$platform" \
    --tmpfs /var/lib/postgresql:rw,size=134217728 \
    --mount "type=bind,source=$runtime/database-certs,target=/source,readonly" \
    --env POSTGRES_DB=truss_provider --env POSTGRES_PASSWORD=truss-disposable-admin \
    --env POSTGRES_INITDB_ARGS=--auth-host=scram-sha-256 \
    --env POSTGRES_HOST_AUTH_METHOD=scram-sha-256 --entrypoint /bin/sh "$postgres" -ceu '
        mkdir /tmp/truss-certs
        cp /source/server.pem /source/server.key /tmp/truss-certs/
        chown -R postgres:postgres /tmp/truss-certs
        chmod 600 /tmp/truss-certs/server.key
        exec /usr/local/bin/docker-entrypoint.sh postgres -c ssl=on \
            -c ssl_cert_file=/tmp/truss-certs/server.pem -c ssl_key_file=/tmp/truss-certs/server.key
    ')

attempts=0
until docker --context "$context" exec "$container" pg_isready -q -h 127.0.0.1; do
    attempts=$((attempts + 1))
    if [ "$attempts" -ge 100 ]; then
        docker --context "$context" logs "$container"
        exit 1
    fi
    sleep 0.2
done

sql() {
    docker --context "$context" exec -i --user postgres "$container" \
        psql -qAt -U postgres -d truss_provider -v ON_ERROR_STOP=1 "$@"
}
docker --context "$context" exec --user postgres "$container" postgres --version
sql -c "CREATE ROLE truss_client LOGIN PASSWORD '$fixture_password'"
sql -c 'CREATE TABLE truss_live_counter (id int4 PRIMARY KEY, value int8 NOT NULL CHECK (value >= 0)); GRANT SELECT, INSERT, UPDATE ON truss_live_counter TO truss_client'
sql -v table=truss_live_counter < "$checkout/library/database/postgres/test-fixtures/commit-fault.sql"
sql < "$here/../database-gate.sql"
. "$here/../database-gate.sh"


for stage in c0 c2; do
    sql -c 'TRUNCATE TABLE truss_live_counter'
    start_database_gate "$work/gate-$stage"
    test_result=0
    docker --context "$context" run --rm --pull never --network "container:$container" --platform "$platform" \
        --mount "type=bind,source=$runtime,target=/fixture,readonly" \
        --mount "type=bind,source=$gate_path,target=/database-gate" --entrypoint /bin/sh "$runner" -ceu '
            test "$(uname -m)" = "$3"
            image="/fixture/bundle/web-database-$1"
            readelf --file-header --program-headers --use-dynamic --relocs --dynamic --wide \
                "$image" > /tmp/web-database-elf
            if [ "$2" = x86_64-unknown-linux-gnu ]; then
                grep -E "Machine:[[:space:]]+Advanced Micro Devices X86-64$" /tmp/web-database-elf
                grep -F "[Requesting program interpreter: /lib64/ld-linux-x86-64.so.2]" /tmp/web-database-elf
                relocation=R_X86_64_GLOB_DAT
            else
                grep -E "Machine:[[:space:]]+AArch64$" /tmp/web-database-elf
                grep -F "[Requesting program interpreter: /lib/ld-linux-aarch64.so.1]" /tmp/web-database-elf
                relocation=R_AARCH64_GLOB_DAT
            fi
            test "$(grep -c "(NEEDED)" /tmp/web-database-elf)" -eq 1
            grep -F "Shared library: [\$ORIGIN/libtruss_tls_engine.so.1]" /tmp/web-database-elf
            grep -E "^  GNU_RELRO[[:space:]]" /tmp/web-database-elf
            for symbol in open call close; do
                grep -E "$relocation.*[[:space:]]truss_tls_engine_$symbol([[:space:]]|$)" /tmp/web-database-elf
            done
            timeout 120 python3 -B /fixture/test_https.py "/fixture/$1" 5432 /fixture/password \
                /fixture/https-certs /fixture/database-certs /database-gate
        ' sh "$stage" "$target" "$runner_arch" || test_result=$?
    finish_database_gate
    [ "$test_result" -eq 0 ]
    value=$(sql -c 'SELECT value FROM truss_live_counter WHERE id = 1')
    [ "$value" = 9223372036854775807 ]
    printf 'PostgreSQL %s confirmed committed value after app restart = %s\n' "$stage" "$value"
done

#!/bin/sh
set -eu

target=aarch64-unknown-linux-gnu
docker_platform=linux/arm64
architecture=aarch64
loader=ld-linux-aarch64.so.1
if [ "${1:-}" = --amd64 ]; then
    shift
    target=x86_64-unknown-linux-gnu
    docker_platform=linux/amd64
    architecture=x86_64
    loader=ld-linux-x86-64.so.2
fi
if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-linux.sh [--amd64] BOOTSTRAP SELF_HOSTED LOCAL_BUILD_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in
    sha256:*) ;;
    *) printf 'Supply a local development image ID beginning with sha256:\n' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$fixture/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-linux-tls-fixture.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

docker --context "$context" run --rm --pull never --network none --platform "$docker_platform" \
    --mount "type=bind,source=$fixture,target=/source,readonly" \
    --mount "type=bind,source=$work,target=/out" "$image" sh -ceu '
        test "$(uname -m)" = "$1"
        mkdir /out/certificates
        . /source/fixture-certs.sh
        create_fixture_certificates /usr/bin/openssl /out/certificates
        cc -D_GNU_SOURCE -std=c11 -O2 -Wall -Wextra -Werror /source/loopback-peer.c \
            -lssl -lcrypto -o /out/loopback-peer
        cc -D_GNU_SOURCE -std=c11 -O2 -Wall -Wextra -Werror /source/http-peer.c \
            /source/client.c /source/linux-socket.c -lssl -lcrypto -pthread -o /out/http-peer
    ' sh "$architecture"

export TRUSS_LIBRARY_ROOT="$checkout"
for role in live-client live-server reactor; do
    app="$work/$role"
    bundle="$work/$role-bundle"
    mkdir "$app"
    cp "$fixture/$role/"*.truss "$app/"
    cp "$fixture/linux/$role/package.truss" "$fixture/linux/$role/package.lock" "$app/"
    "$bootstrap" fetch --offline --locked --target "$target" "$app"
    sh "$fixture/../../engine/backend/tests/stage-native-fixture.sh" "$bootstrap" "$target" "$app" "$bundle"
    "$bootstrap" build-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    "$bootstrap" build-native --compiler "$self_hosted" --linux-tls-engine --target "$target" "$app" "$bundle" c2
    "$bootstrap" verify-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    "$bootstrap" verify-native --compiler "$self_hosted" --linux-tls-engine --target "$target" --replay-only "$app" "$bundle" c2
    for stage in c0 c2; do
        directory="/fixture/$role-bundle"
        launcher="$work/$role-$stage"
        printf '#!/bin/sh\nexec %s/%s --inhibit-cache --library-path %s %s/%s "$@"\n' \
            "$directory" "$loader" "$directory" "$directory" "$stage" > "$launcher"
        chmod 755 "$launcher"
    done
done

cp -R "$work/live-client-bundle" "$work/rejected"
printf '\001' >> "$work/rejected/libtruss_tls_engine.so.1"
if "$bootstrap" build-native --linux-tls-engine --target "$target" "$work/live-client" "$work/rejected" rejected \
    > "$work/rejected.log" 2>&1; then
    exit 1
fi
grep -Fq 'TLS engine bundle digest mismatch for libtruss_tls_engine.so.1' "$work/rejected.log"
test ! -e "$work/rejected/rejected"

docker --context "$context" run --rm --pull never --network none --platform "$docker_platform" \
    --mount "type=bind,source=$fixture,target=/source,readonly" \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = "$1"
        timeout 120 python3 -B /source/live-loopback.py /fixture/certificates /fixture/loopback-peer \
            /fixture/live-client-c0 /fixture/live-client-c2
        timeout 100 python3 -B /source/server-loopback.py /fixture/certificates /fixture/http-peer \
            /fixture/live-server-c0 /fixture/live-server-c2
        for stage in c0 c2; do
            timeout 100 python3 -B /source/reactor-loopback.py /fixture/certificates "/fixture/reactor-$stage"
        done
    ' sh "$architecture"

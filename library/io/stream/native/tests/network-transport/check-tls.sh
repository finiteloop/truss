#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check-tls.sh TARGET TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED TLS_ENGINE_DIRECTORY PEER CERTIFICATES [LOCAL_ARM64_IMAGE_ID]\n' >&2
    exit 2
}

[ "$#" -ge 6 ] && [ "$#" -le 7 ] || usage
target=$1
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
prebuilt=$4
peer=$5
certificates=$6
image=${7:-}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../.." && pwd -P)
case "$target" in
    aarch64-apple-darwin)
        [ "$#" -eq 6 ] || usage
        manifest="$here/tls"
        ;;
    aarch64-unknown-linux-gnu)
        case "$image" in sha256:*) ;; *) usage ;; esac
        manifest="$here/tls/linux"
        ;;
    *) usage ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-counted-tls.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
app="$work/application"
bundle="$work/bundle"
mkdir "$app"
cp "$here/pump.truss" "$here/time.truss" "$here/tls/"*.truss "$manifest/package.truss" "$manifest/package.lock" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
TRUSS_RUSTLS_NATIVE_DIR="$prebuilt" sh \
    "$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh" \
    "$bootstrap" "$target" "$app" "$bundle"

if [ "$target" = aarch64-apple-darwin ]; then
    for compiler in "$bootstrap" "$self_hosted"; do
        env PATH=/nonexistent "$compiler" check --offline --locked "$app"
    done
    env PATH=/nonexistent "$bootstrap" build-native "$app" "$bundle" c0
    env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" "$app" "$bundle" c2
    for stage in c0 c2; do
        env PATH=/nonexistent "$bootstrap" verify-native --bound --package "$app" "$bundle" "$stage"
    done
    env PATH=/nonexistent "$bootstrap" verify "$app" --host --image "$bundle/c2"
    sh "$here/run-peer.sh" "$peer" "$certificates" "$bundle/c0" "$bundle/c2"
else
    mkdir "$work/certificates"
    env PATH=/nonexistent "$bootstrap" build-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" \
        --linux-tls-engine --target "$target" "$app" "$bundle" c2
    env PATH=/nonexistent "$bootstrap" verify-native --linux-tls-engine --target "$target" "$app" "$bundle" c0
    env PATH=/nonexistent "$bootstrap" verify-native --compiler "$self_hosted" \
        --linux-tls-engine --target "$target" --replay-only "$app" "$bundle" c2
    cp "$peer" "$work/peer"
    cp "$here/run-peer.sh" "$work/"
    for file in server.pem server.key trusted.pem wrong.pem; do
        cp "$certificates/$file" "$work/certificates/"
    done
    for name in c0 c2; do
        printf '#!/bin/sh\nexec /fixture/bundle/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture/bundle /fixture/bundle/%s "$@"\n' \
            "$name" > "$bundle/launch-$name"
        chmod 755 "$bundle/launch-$name"
    done
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ec '
            timeout 35 sh /fixture/run-peer.sh /fixture/peer /fixture/certificates \
                /fixture/bundle/launch-c0 /fixture/bundle/launch-c2
        '
fi

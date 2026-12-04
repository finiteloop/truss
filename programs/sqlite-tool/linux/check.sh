#!/bin/sh
set -eu

if [ "$#" -ne 4 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED APPROVED_BUNDLE LOCAL_ARM64_IMAGE_ID' >&2
    exit 2
fi

bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
approved=$3
image=$4
case "$image" in
    sha256:*) ;;
    *) printf '%s\n' 'Supply a local ARM64 Linux image ID beginning with sha256:' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
target=aarch64-unknown-linux-gnu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sqlite-tool-linux.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

app="$work/application"
mkdir "$app"
cp "$here/../main.truss" "$here/../store.truss" "$app/"
cp "$here/../package.truss" "$here/../package.lock" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
cp "$here/package.linux-native.lock" "$work/"
for file in libsqlite3.so.0 libm.so.6 libc.so.6 ld-linux-aarch64.so.1; do
    test -f "$approved/$file" && test ! -L "$approved/$file"
    cp "$approved/$file" "$work/$file"
done
env PATH=/nonexistent "$bootstrap" build-native --linux-sqlite-tool --target "$target" "$app" "$work" c0-tool
env PATH=/nonexistent "$bootstrap" verify-native --linux-sqlite-tool --target "$target" --replay-only \
    "$app" "$work" c0-tool
env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" --linux-sqlite-tool --target "$target" \
    "$app" "$work" c2-tool
env PATH=/nonexistent "$bootstrap" verify-native --compiler "$self_hosted" --linux-sqlite-tool --target "$target" --replay-only \
    "$app" "$work" c2-tool
cp "$here/native-cases.sh" "$work/"

docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        timeout 20 sh /fixture/native-cases.sh /fixture c0-tool /tmp/sqlite-c0
        timeout 20 sh /fixture/native-cases.sh /fixture c2-tool /tmp/sqlite-c2
    '

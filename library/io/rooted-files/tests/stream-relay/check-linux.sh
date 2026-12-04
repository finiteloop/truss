#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: sh check-linux.sh BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-rooted-stream.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
target=aarch64-unknown-linux-gnu

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage-app"
    mkdir "$app"
    cp "$here/relay.truss" "$here/linux/"*.truss "$here/linux/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app" -o "$work/$stage"
    env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" --replay-only "$app"
done
"$bootstrap" verify --target "$target" "$work/c0-app" --image "$work/c0"

docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" \
    sha256:88200866dfff7ea7f5cbcb6ec7c8a701889efe6fe859fe64d6990e4b07ea4171 sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            timeout 10 "/fixture/$stage"
            printf "%s passed ARM64 Linux rooted counted relay\n" "$stage"
        done
    '

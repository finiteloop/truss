#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_ARM64_LINUX_IMAGE_ID]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
if [ "$#" -eq 3 ]; then
    case "$image" in
        sha256:*) ;;
        *) printf '%s\n' 'Supply a cached ARM64 Linux image ID beginning with sha256:' >&2; exit 2 ;;
    esac
fi
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-record-array.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    package=$work/$stage-case
    mkdir "$package"
    cp "$source/"*.truss "$source/package.lock" "$package/"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$package"
    output=$package/build/$target/amd64-record-array
    cp "$output" "$work/$stage"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$package"
    cmp "$output" "$work/$stage"
    printf '%s checked record array built and strictly replayed\n' "$stage"
done
"$bootstrap" verify --target "$target" "$work/c0-case" --image "$work/c0"
if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
        --platform linux/arm64 --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ec '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            status=0
            "/fixture/$stage" || status=$?
            test "$status" = 42
            printf "%s counted record array lifecycle passed\n" "$stage"
        done
    '
fi

#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in
    sha256:*) ;;
    *) printf 'supply a local ARM64 Linux image ID beginning with sha256:\n' >&2; exit 2 ;;
esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-linux-gzip-writer.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=aarch64-unknown-linux-gnu
rejected="$work/reject-count"
mkdir "$rejected"
cp "$here/tests/reject-count/main.truss" "$here/tests/reject-count/package.truss" "$here/tests/reject-count/package.lock" "$rejected/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$rejected"

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage-app"
    mkdir "$app"
    cp "$here/tests/window/main.truss" "$here/tests/window/package.truss" "$here/tests/window/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/gzip-writer-window" "$work/$stage"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" --diagnostic-format=json "$rejected" > "$work/$stage-rejected.log" 2>&1; then
        printf '%s accepted the forged byte count\n' "$stage" >&2
        exit 1
    fi
    grep -Eq '"code"[[:space:]]*:[[:space:]]*"proof\.assertion"' "$work/$stage-rejected.log"
done

docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            "/fixture/$stage"
            printf "%s passed native ARM64 Linux gzip writer cases\n" "$stage"
        done
    '

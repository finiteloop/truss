#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf '%s\n' 'Usage: check-linux.sh BOOTSTRAP SELF_HOSTED LOCAL_ARM64_BUILD_IMAGE_ID' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in sha256:*) ;; *) exit 2 ;; esac
target=aarch64-unknown-linux-gnu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-h2-frame-turn.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/images"

for test in framing reject-progress; do
    mkdir "$work/$test"
    cp "$here/tests/$test/"*.truss "$here/tests/$test/package.$target.lock" "$work/$test/"
done
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$work/framing" "$work/reject-progress"

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$work/framing"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$work/framing"
    cp "$work/framing/build/$target/h2-frame-turn-framing" "$work/images/$stage"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" --diagnostic-format=json \
        "$work/reject-progress" > "$work/$stage-reject.log" 2>&1; then
        printf '%s accepted a forged transfer count\n' "$stage" >&2
        exit 1
    fi
    grep -F '"code":"proof.assertion"' "$work/$stage-reject.log"
done
docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" sh -ceu '
        for stage in c0 c2; do
            timeout 12 "/fixture/$stage"
            printf "%s ARM64 Linux counted framing and retry vectors passed\n" "$stage"
        done
    '

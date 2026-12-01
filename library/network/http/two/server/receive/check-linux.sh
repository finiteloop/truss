#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
case "$3" in sha256:*) image=$3 ;; *) exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-http2-receive.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=aarch64-unknown-linux-gnu
lock=package.$target.lock
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    vectors="$work/$stage-consume"
    rejected="$work/$stage-reject"
    mkdir "$vectors" "$rejected"
    cp "$here/tests/consume/"*.truss "$here/tests/consume/$lock" "$vectors/"
    cp "$here/tests/reject-length/"*.truss "$here/tests/reject-length/$lock" "$rejected/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$vectors" "$rejected"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$vectors"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$vectors"
    cp "$vectors/build/$target/test-http-two-server-receive" "$work/$stage"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
        --diagnostic-format=json "$rejected" > "$work/$stage-reject.log" 2>&1; then
        printf '%s accepted premature HTTP/2 END_STREAM\n' "$stage" >&2
        exit 1
    fi
    grep -F '"code":"proof.postcondition"' "$work/$stage-reject.log"
done

docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            timeout 12 "/fixture/$stage"
            printf "%s passed native ARM64 Linux HTTP/2 receive vectors\n" "$stage"
        done
    '

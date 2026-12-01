#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check.sh TARGET TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [LOCAL_ARM64_IMAGE_ID]\n' >&2
    exit 2
}

[ "$#" -ge 3 ] || usage
target=$1
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
variant=
image=
case "$target" in
    aarch64-apple-darwin)
        [ "$#" -eq 3 ] || usage
        lock=package.lock
        ;;
    aarch64-unknown-linux-gnu)
        [ "$#" -le 4 ] || usage
        if [ "$#" -eq 4 ]; then
            case "$4" in sha256:*) image=$4 ;; *) usage ;; esac
        fi
        variant=linux/
        lock=package.aarch64-unknown-linux-gnu.lock
        ;;
    *) usage ;;
esac

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-http-reactor.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/images"

build_stage() (
    stage=$1
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage-app"
    mkdir "$app"
    cp "$here/body_stream.truss" "$here/client.truss" "$here/connection.truss" "$here/head.truss" "$here/load_static.truss" \
        "$here/main.truss" "$here/request.truss" "$here/static.truss" "$here/wake_cases.truss" "$app/"
    cp "$here/${variant}package.truss" "$here/$variant$lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/http-reactor" "$work/images/$stage"
)
build_stage c0 &
bootstrap_build=$!
build_stage c2 &
self_hosted_build=$!
status=0
wait "$bootstrap_build" || status=$?
wait "$self_hosted_build" || status=$?
[ "$status" -eq 0 ] || exit "$status"

if [ "$target" = aarch64-apple-darwin ]; then
    "$bootstrap" verify --host "$work/c2-app" --image "$work/images/c2"
    for stage in c0 c2; do
        "$work/images/$stage"
        printf '%s HTTP reactor passed\n' "$stage"
    done
else
    "$bootstrap" verify --target "$target" "$work/c0-app" --image "$work/images/c0"
    if [ -n "$image" ]; then
        docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
            --platform linux/arm64 --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" \
            sh -ec 'for stage in c0 c2; do timeout 12 "/fixture/$stage"; printf "%s HTTP reactor passed\n" "$stage"; done'
    fi
fi

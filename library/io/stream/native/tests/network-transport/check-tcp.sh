#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check-tcp.sh TARGET TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [LOCAL_LINUX_IMAGE_ID]\n' >&2
    exit 2
}

[ "$#" -ge 3 ] && [ "$#" -le 4 ] || usage
target=$1
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
image=${4:-}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../.." && pwd -P)
case "$target" in
    aarch64-apple-darwin)
        [ "$#" -eq 3 ] || usage
        manifest=$here
        ;;
    aarch64-unknown-linux-gnu|x86_64-unknown-linux-gnu)
        case "$image" in ''|sha256:*) ;; *) usage ;; esac
        manifest="$here/linux"
        case "$target" in
            aarch64-unknown-linux-gnu) platform=linux/arm64 ;;
            x86_64-unknown-linux-gnu) platform=linux/amd64 ;;
        esac
        ;;
    *) usage ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-counted-tcp.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/images"

for stage in c0 c2; do
    case "$stage" in
        c0) compiler=$bootstrap; owner_code=source.invalid-core ;;
        c2) compiler=$self_hosted; owner_code=source.20 ;;
    esac
    app="$work/$stage"
    reject="$work/$stage-reject"
    mkdir "$app" "$reject"
    for dir in "$app" "$reject"; do
        cp "$here/pump.truss" "$here/time.truss" "$here/tcp_transfer.truss" "$manifest/package.truss" "$manifest/package.lock" "$dir/"
    done
    cp "$here/main.truss" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app" "$reject"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/counted-tcp-fixture" "$work/images/$stage"
    for case_name in owner frame; do
        case "$case_name" in owner) code=$owner_code ;; frame) code=proof.assertion ;; esac
        cp "$here/reject-$case_name.truss.in" "$reject/main.truss"
        log="$reject/$case_name.log"
        if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
            --diagnostic-format=json "$reject" > "$log" 2>&1; then
            printf '%s unexpectedly accepted %s\n' "$stage" "$case_name" >&2
            exit 1
        fi
        grep -F '"code":"'"$code"'"' "$log"
    done
done

if [ "$target" = aarch64-apple-darwin ]; then
    "$bootstrap" verify --host "$work/c2" --image "$work/images/c2"
    for stage in c0 c2; do
        "$work/images/$stage"
        printf '%s counted TCP passed\n' "$stage"
    done
else
    "$bootstrap" verify --target "$target" "$work/c0" --image "$work/images/c0"
    if [ -n "$image" ]; then
        docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
            --platform "$platform" --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" \
            sh -ec 'for stage in c0 c2; do timeout 12 "/fixture/$stage"; printf "%s counted TCP passed\n" "$stage"; done'
    fi
fi

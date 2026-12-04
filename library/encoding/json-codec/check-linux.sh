#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf 'usage: sh check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [LOCAL_ARM64_IMAGE_ID]\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3:-}
case "$image" in ''|sha256:*) ;; *) exit 2 ;; esac

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-json-codec-linux.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
target=aarch64-unknown-linux-gnu
mkdir "$work/images"

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    suite="$work/$stage"
    for name in fields streamed reject-field; do
        package="$here/tests/$name"
        mkdir -p "$suite/$name"
        cp "$package"/*.truss "$package/package.lock" "$suite/$name/"
    done
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$suite/fields" "$suite/streamed" "$suite/reject-field"
    for name in fields streamed; do
        app="$suite/$name"
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
        cp "$app/build/$target/json-codec-$name" "$work/images/$stage-$name"
    done
    log="$suite/reject-field.log"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
        --diagnostic-format=json "$suite/reject-field" > "$log" 2>&1; then
        printf '%s unexpectedly accepted an out-of-range claimed ordinal\n' "$stage" >&2
        exit 1
    fi
    grep -F '"code":"proof.assertion"' "$log"
done

if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" sh -ec '
            for case_name in c0-fields c0-streamed c2-fields c2-streamed; do
                timeout 12 "/fixture/$case_name"
                printf "%s passed\n" "$case_name"
            done
        '
fi

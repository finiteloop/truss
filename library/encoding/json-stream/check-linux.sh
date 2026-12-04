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
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-json-stream-linux.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
target=aarch64-unknown-linux-gnu
mkdir "$work/images"

for name in vectors linux-native reject-span reject-shared-stack reject-output; do
    package="$here/tests/$name"
    source="$package"
    if [ "$name" = linux-native ]; then source="$here/tests/native"; fi
    mkdir "$work/$name"
    cp "$package/package.truss" "$package/package.lock" "$source/main.truss" "$work/$name/"
done
for source in expected writer_sample writer_vectors; do
    cp "$here/tests/vectors/$source.truss" "$work/vectors/"
    cp "$here/tests/vectors/$source.truss" "$work/linux-native/"
done
cp "$here/tests/native/writer.truss" "$work/linux-native/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" \
    "$work/vectors" "$work/linux-native" "$work/reject-span" "$work/reject-shared-stack" "$work/reject-output"

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    for runtime in vectors:json-stream-vectors linux-native:json-stream-native; do
        name=${runtime%:*}
        executable=${runtime#*:}
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$work/$name"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$work/$name"
        cp "$work/$name/build/$target/$executable" "$work/images/$stage-$name"
    done
    for reject in reject-span:proof.assertion reject-shared-stack:source.loan-conflict reject-output:proof.assertion; do
        name=${reject%:*}
        code=${reject#*:}
        log="$work/$stage-$name.log"
        if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
            --diagnostic-format=json "$work/$name" > "$log" 2>&1; then
            printf '%s unexpectedly accepted %s\n' "$stage" "$name" >&2
            exit 1
        fi
        grep -F '"code":"'"$code"'"' "$log"
    done
done

if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" sh -ec '
            for case_name in c0-vectors c0-linux-native c2-vectors c2-linux-native; do
                timeout 12 "/fixture/$case_name"
                printf "%s passed\n" "$case_name"
            done
        '
fi

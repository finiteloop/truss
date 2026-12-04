#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-reference.sh BOOTSTRAP SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in sha256:*) ;; *) exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../.." && pwd -P)
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-normalization-reference.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
source="$here/tests/reference"

vectors=$(shasum -a 256 "$source/vectors.bin")
test "${vectors%% *}" = cdf5fac28e1a4eeb42979e63129ae5471ca1a4b1a8b226fce29a5359aa888fac
cp "$source/vectors.bin" "$work/"

for platform in darwin linux; do
    case "$platform" in
        darwin) target=aarch64-apple-darwin; profile=$source ;;
        linux) target=aarch64-unknown-linux-gnu; profile=$source/linux ;;
    esac
    for stage in c0 c2; do
        case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
        app="$work/$platform-$stage"
        mkdir "$app"
        cp "$source/main.truss" "$profile/package.truss" "$profile/package.lock" "$app/"
        TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
        cp "$app/build/$target/unicode-normalization-reference" "$work/$platform-$stage-image"
    done
done
for stage in c0 c2; do
    "$work/darwin-$stage-image" < "$work/vectors.bin"
    printf 'Darwin %s passed all 19,965 Unicode 16.0.0 normalization rows\n' "$stage"
done
docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            timeout 60 "/fixture/linux-$stage-image" < /fixture/vectors.bin
            printf "Linux %s passed all 19,965 Unicode 16.0.0 normalization rows\n" "$stage"
        done
    '

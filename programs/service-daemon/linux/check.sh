#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in
    sha256:*) ;;
    *) printf 'supply a local ARM64 Linux image ID beginning with sha256:\n' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-linux-service.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=aarch64-unknown-linux-gnu
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage-app"
    mkdir "$app"
    cp "$here/../main.truss" "$here/../replacement.truss" "$here/../worker.truss" "$app/"
    cp -R "$here/../exec" "$app/"
    cp "$here/../package.truss" "$here/../package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    # The default output also retains caller proof receipts for strict replay.
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/service-daemon" "$work/$stage"
done
env PATH=/nonexistent "$bootstrap" verify --target "$target" "$work/c0-app" --image "$work/c0"
cp "$here/native-cases.sh" "$work/"
docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -c '
        set -eu
        mkdir /work
        cd /work
        timeout 20 sh /fixture/native-cases.sh /fixture/c0 /fixture/c2
    '

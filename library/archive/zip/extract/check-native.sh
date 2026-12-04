#!/bin/sh
set -eu

linux_target=aarch64-unknown-linux-gnu
if [ "${1-}" = --amd64 ]; then
    shift
    linux_target=x86_64-unknown-linux-gnu
fi
if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-native.sh [--amd64] TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_LINUX_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in
    sha256:*) ;;
    *) printf 'supply a local Linux image ID beginning with sha256:\n' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-$(docker context show)}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-rooted-zip.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

provider="$here/system"
cmp "$provider/macos/native_rooted_zip.truss" "$provider/linux/native_rooted_zip.truss"

build_profile() {
    platform=$1
    target=$2
    suffix=$3
    for stage in c0 c2; do
        case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
        app="$work/$platform-$stage"
        reject="$app-reject"
        mkdir "$app" "$reject"
        cp "$here/tests/native$suffix/package.truss" "$here/tests/native$suffix/package.lock" "$app/"
        cp "$here/tests/native/main.truss" "$app/"
        cp "$here/tests/reject-count$suffix/package.truss" "$here/tests/reject-count$suffix/package.lock" "$reject/"
        cp "$here/tests/reject-count/main.truss" "$reject/"
        TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app" "$reject"
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
        if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
            --diagnostic-format=json "$reject" > "$reject.log" 2>&1; then
            printf '%s accepted a publication count beyond the member limit on %s\n' "$stage" "$target" >&2
            exit 1
        fi
        if ! grep -q '"code":"proof.assertion"' "$reject.log"; then cat "$reject.log" >&2; exit 1; fi
        printf '%s %s passed locked build, strict replay and count rejection\n' "$platform" "$stage"
        cp "$app/build/$target/rooted-zip-native" "$work/$platform-$stage-image"
    done
}

if [ "$linux_target" = aarch64-unknown-linux-gnu ]; then
    build_profile darwin aarch64-apple-darwin ''
    env PATH=/nonexistent "$bootstrap" verify --host "$work/darwin-c2" --image "$work/darwin-c2-image" > "$work/darwin-audit"
    for assumption in openat.v1 write.shared-byte-span.v1 fsync.file-data-and-metadata.v1 renameat.v1 unlinkat.v1; do
        grep -Fqx "assumption darwin.libSystem.$assumption" "$work/darwin-audit"
    done
    printf 'Darwin checked rooted publication imports\n'
    mkdir "$work/darwin-native"
    (
        cd "$work/darwin-native"
        sh "$here/tests/native/native-cases.sh" "$work/darwin-c0-image" "$work/darwin-c2-image" "$here/tests/native/vectors"
    )
fi

build_profile linux "$linux_target" /linux
env PATH=/nonexistent "$bootstrap" verify --target "$linux_target" "$work/linux-c0" \
    --image "$work/linux-c0-image" > "$work/linux-audit"
if [ "$linux_target" = aarch64-unknown-linux-gnu ]; then
    grep -q 'checked descriptor-relative rooted file links and thunks' "$work/linux-audit"
fi
printf '%s checked rooted publication links and thunks\n' "$linux_target"
cp "$here/tests/native/native-cases.sh" "$work/"
cp -R "$here/tests/native/vectors" "$work/"
docker --context "$context" run --rm --pull never --network none \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        mkdir /work
        cd /work
        timeout 30 sh /fixture/native-cases.sh /fixture/linux-c0-image /fixture/linux-c2-image /fixture/vectors
    '

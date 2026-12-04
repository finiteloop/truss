#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_ARM64_LINUX_IMAGE_ID]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
if [ "$#" -eq 3 ]; then
    case "$image" in
        sha256:*) ;;
        *) printf '%s\n' 'Supply a cached ARM64 Linux image ID beginning with sha256:' >&2; exit 2 ;;
    esac
fi
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
checkout=$(CDPATH= cd -- "$fixture/../../../../.." && pwd)
source=$checkout/programs/service-daemon
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-daemon-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app=$work/$stage-app
    mkdir -p "$app/exec"
    cp "$source/main.truss" "$source/replacement.truss" "$source/worker.truss" "$app/"
    cp "$source/exec/worker.truss" "$app/exec/"
    cp "$source/package.truss" "$source/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"

    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    output=$app/build/$target/service-daemon
    cp "$output" "$work/$stage"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$app"
    cmp "$output" "$work/$stage"
    # All 20 daemon thunks occur in canonical order after earlier host
    # thunks. This closure has no image identity thunk or digest footer.
    tail -c 2287 "$output" > "$work/$stage-thunks"
    printf '%s daemon fresh and replay outputs agree\n' "$stage"
done

env PATH=/nonexistent "$bootstrap" verify --target "$target" "$work/c0-app" --image "$work/c0"
cmp "$work/c0-thunks" "$work/c2-thunks"
if command -v sha256sum > /dev/null; then
    digest=$(sha256sum "$work/c2-thunks" | cut -c 1-64)
else
    digest=$(shasum -a 256 "$work/c2-thunks" | cut -c 1-64)
fi
test "$digest" = f1acd3cba7a2926385a2657905b67288d5fac622446bcf4e5cdd68ef35aaac34
printf '%s\n' 'all 20 daemon thunk bodies match the independently verified bootstrap image'

raw=$work/raw-spawn
mkdir "$raw"
cp "$checkout/library/system/subprocess/tests/reject-linux-host/"*.truss "$raw/"
env PATH=/nonexistent "$bootstrap" lock --offline --target "$target" "$raw"
for stage in c0 c2; do
    case "$stage" in
        c0) compiler=$bootstrap; expected='external function linux_subprocess_spawn_stdio is only available in a provider' ;;
        c2) compiler=$self_hosted; expected='invalid external function declaration or unaudited host binding' ;;
    esac
    if env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$raw" > "$work/raw-$stage.log" 2>&1; then
        printf '%s admitted raw subprocess stdio outside a provider\n' "$stage" >&2
        exit 1
    fi
    grep -F "$expected" "$work/raw-$stage.log" >/dev/null
    test ! -e "$raw/build/$target"
    printf '%s rejected raw subprocess stdio before publication\n' "$stage"
done

if [ -n "$image" ]; then
    cp "$source/linux/native-cases.sh" "$source/linux/exec-native-cases.sh" "$work/"
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
        --platform linux/arm64 --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ec '
        test "$(uname -m)" = aarch64
        for runner in native-cases exec-native-cases; do
            cd "$(mktemp -d)"
            TRUSS_DAEMON_TRANSLATED=yes timeout 35 sh "/fixture/$runner.sh" /fixture/c0 /fixture/c2
        done
    '
fi

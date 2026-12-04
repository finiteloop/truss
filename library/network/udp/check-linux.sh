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
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-udp-linux.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
target=aarch64-unknown-linux-gnu
mkdir "$work/images"

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage"
    mkdir "$app"
    cp "$here/tests/loopback/main.truss" "$here/tests/linux-loopback/package.truss" \
        "$here/tests/linux-loopback/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/udp-loopback" "$work/images/$stage"
done

"$bootstrap" verify --target "$target" "$work/c0" --image "$work/images/c0" > "$work/linked.log"
rg -q 'checked UDP datagram links and thunks' "$work/linked.log"
cat "$work/linked.log"

# The three UDP thunks are the final 12, 15, and 38 AArch64 words in this fixture.
for stage in c0 c2; do
    tail -c 260 "$work/images/$stage" > "$work/$stage.thunks"
done
cmp "$work/c0.thunks" "$work/c2.thunks"

# Erase the local receive thunk's load of the kernel output flags.
size=$(wc -c < "$work/images/c0")
flag_load=$((size - 4 * (38 - 29)))
cp "$work/images/c0" "$work/changed"
printf '\000\000\000\000' | dd of="$work/changed" bs=1 seek="$flag_load" conv=notrunc 2>/dev/null
if "$bootstrap" verify --target "$target" "$work/c0" --image "$work/changed" > "$work/rejected.log" 2>&1; then
    printf 'UDP thunk mutation unexpectedly verified\n' >&2
    exit 1
fi
rg -q 'ELF UDP datagram thunk changed' "$work/rejected.log"

if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
        --platform linux/arm64 --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" \
        sh -ec 'for stage in c0 c2; do timeout 12 "/fixture/$stage"; printf "%s IPv4 and IPv6 UDP passed\n" "$stage"; done'
fi

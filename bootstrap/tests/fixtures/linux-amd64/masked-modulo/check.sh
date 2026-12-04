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
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-mask-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
package=$work/case
mkdir "$package"
cp "$source/main.truss" "$source/package.truss" "$source/package.lock" "$package/"
env PATH=/nonexistent "$bootstrap" proof update --target "$target" "$package"
mv "$package/package.proof" "$work/c0.proof"
env PATH=/nonexistent "$self_hosted" proof update --target "$target" "$package"
mv "$package/package.proof" "$work/c2.proof"
cmp "$work/c0.proof" "$work/c2.proof"

for stage in c0 c2; do
    case "$stage" in
        c0) compiler=$bootstrap; writer=c2 ;;
        c2) compiler=$self_hosted; writer=c0 ;;
    esac
    cp "$work/$writer.proof" "$package/package.proof"
    env PATH=/nonexistent "$compiler" proof check --target "$target" "$package"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$package" -o "$work/$stage"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$package" -o "$work/replayed"
    cmp "$work/$stage" "$work/replayed"
    test ! -e "$package/build"
    test ! -e "$work/.proof-cache"
    printf '%s strictly replayed the independently authored amd64 mask proof\n' "$stage"
done
"$bootstrap" verify --target "$target" "$package" --image "$work/c0"

# The import-free ELF starts its program text at byte 194. Each instruction
# sequence drops the divisor, pops the dividend, shifts left and right, then
# pushes the selected low bits. The shifts are 64 minus the retained width.
text=$(od -An -v -tx1 -j 194 "$work/c2" | tr -d '[:space:]')
for shift in 3d 2b 20 01; do
    case "$text" in
        *"594883c408584883c40848c1e0${shift}48c1e8${shift}4883ec0850"*) ;;
        *) printf 'missing checked remainder instruction sequence for shift 0x%s\n' "$shift" >&2; exit 1 ;;
    esac
done
printf '%s\n' 'C2 linked the exact 3/21/32/63-bit mask instructions'

sed 's/ retain 63 / retain 62 /' "$work/c0.proof" > "$package/package.proof"
grep -F 'claim lowering low63 at 2 unsigned-remainder-mask retain 62 {' "$package/package.proof" >/dev/null
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    if env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$package" \
        -o "$work/rejected" > "$work/rejection.log" 2>&1; then
        printf '%s accepted the forged mask width\n' "$stage" >&2
        exit 1
    fi
    grep -F 'package.proof' "$work/rejection.log" >/dev/null
    test ! -e "$work/rejected"
    printf '%s rejected the forged 63-to-62-bit claim before publication\n' "$stage"
done

if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
        --platform linux/arm64 --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ec '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            status=0
            "/fixture/$stage" || status=$?
            test "$status" = 42
            printf "%s masked remainder vectors returned 42\n" "$stage"
        done
    '
fi

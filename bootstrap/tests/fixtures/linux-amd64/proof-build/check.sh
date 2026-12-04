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
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-proof-build.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

amd64=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin
arm64=aarch64-unknown-linux-gnu
app=$work/witness
mkdir "$app"
source=$checkout/bootstrap/tests/fixtures/package-proof
cp "$source/package.truss" "$app/"
sed 's/^function main() -> UInt8 { 0 }$/function main() -> UInt8 { 42 }/' "$source/replace.truss" > "$app/replace.truss"

for target in "$darwin" "$arm64" "$amd64"; do
    env PATH=/nonexistent "$bootstrap" lock --offline --target "$target" "$app"
    for stage in c0 c2; do
        case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
        rm -f "$app/package.proof"
        env PATH=/nonexistent "$compiler" proof update --target "$target" "$app"
        cp "$app/package.proof" "$work/$target-$stage"
        env PATH=/nonexistent "$compiler" proof check "$app" --target "$target"
        env PATH=/nonexistent "$compiler" proof inspect --target "$target" "$app" > "$work/inspect"
        grep -F 'replace' "$work/inspect" >/dev/null
        grep -F '  root ' "$app/package.proof" >/dev/null
        printf '%s authored and inspected the checked %s witness\n' "$stage" "$target"
    done
    cmp "$work/$target-c0" "$work/$target-c2"
done
if cmp -s "$work/$darwin-c0" "$work/$amd64-c0" || cmp -s "$work/$arm64-c0" "$work/$amd64-c0"; then
    printf '%s\n' 'expected lock-bound proofs to differ across targets' >&2
    exit 1
fi

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    cp "$work/$darwin-c0" "$app/package.proof"
    env PATH=/nonexistent "$compiler" proof check "$app"
    if env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$amd64" "$app" \
        -o "$work/invalid" > "$work/wrong-lock" 2>&1; then exit 1; fi
    grep -F 'package.proof' "$work/wrong-lock" >/dev/null
    test ! -e "$work/invalid"

    cp "$work/$amd64-c0" "$app/package.proof"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$amd64" "$app" -o "$work/$stage"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$amd64" "$app"
    cmp "$work/$stage" "$app/build/$amd64/replace"
    lock="$app/package.lock"
    cp "$lock" "$work/exact-lock"
    awk -v target="$darwin" -f "$checkout/tools/project-target-lock.awk" "$work/exact-lock" > "$lock"
    if env PATH=/nonexistent "$compiler" proof update --target "$amd64" "$app" > "$work/stale-lock" 2>&1; then exit 1; fi
    grep -F 'lock' "$work/stale-lock" >/dev/null
    cmp "$work/$amd64-c0" "$app/package.proof"
    cp "$work/exact-lock" "$lock"
    sed 's/^  subject .*/  subject 0000000000000000000000000000000000000000000000000000000000000000/' \
        "$work/$amd64-c0" > "$app/package.proof"
    if env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$amd64" "$app" \
        -o "$work/invalid" > "$work/forged" 2>&1; then exit 1; fi
    grep -F 'package.proof' "$work/forged" >/dev/null
    test ! -e "$work/invalid"
    printf '%s replayed native amd64 output and rejected other-target and forged receipts\n' "$stage"
done
cp "$work/$amd64-c0" "$app/package.proof"
"$bootstrap" verify --target "$amd64" "$app" --image "$work/c0"

published=$work/inline
source=$checkout/library/memory/bytes/inline
mkdir "$published"
cp "$source/"*.truss "$source/package.lock" "$source/package.proof" "$published/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$published"
env PATH=/nonexistent "$bootstrap" lock --offline --target "$amd64" "$published"
for compiler in "$bootstrap" "$self_hosted"; do
    rm "$published/package.proof"
    env PATH=/nonexistent "$compiler" proof update --target "$amd64" "$published"
    cmp "$source/package.proof" "$published/package.proof"
    env PATH=/nonexistent "$compiler" proof check "$published"
done
printf '%s\n' 'both stages preserve the published InlineBytes proof'

if [ -n "$image" ]; then
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none \
        --platform linux/arm64 --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ec '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            status=0
            "/fixture/$stage" || status=$?
            test "$status" = 42
            printf "%s target-witness image returned 42\n" "$stage"
        done
    '
fi

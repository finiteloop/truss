#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [OFFLINE_AMD64_RUNNER]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
runner=
if [ "$#" -eq 3 ]; then runner=$(command -v "$3"); fi
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
compiler="$source/../../../../../compiler"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-elf-writer-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

amd64=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin
for role in local argc; do
    reference="$work/$role-reference"
    mkdir "$reference"
    cp "$source/$role-reference/"*.truss "$source/$role-reference/package.lock" "$reference/"
    "$bootstrap" build --locked --offline --target "$amd64" "$reference"
    "$bootstrap" verify --target "$amd64" "$reference" \
        --image "$reference/build/$amd64/amd64-$role-reference"
done
local_image="$work/local-reference/build/$amd64/amd64-local-reference"
argc_image="$work/argc-reference/build/$amd64/amd64-argc-reference"
local_size=$(wc -c < "$local_image" | tr -d ' ')
cat "$local_image" "$argc_image" > "$work/expected-images"

for stage in c0 c2; do
    case "$stage" in
        c0) tool=$bootstrap ;;
        c2) tool=$self_hosted ;;
    esac
    emit="$work/$stage-emit"
    bad_proof="$work/$stage-bad-proof"
    mkdir "$emit" "$bad_proof"
    cp "$source/emit/"*.truss "$source/emit/package.lock" "$emit/"
    cp "$source/bad-proof/"*.truss "$source/bad-proof/package.lock" "$bad_proof/"
    for app in "$emit" "$bad_proof"; do
        cp "$compiler/elf.truss" "$compiler/elf_amd64.truss" "$app/"
    done
    "$tool" check --locked --offline --target "$darwin" "$emit"
    "$tool" build --locked --offline --target "$darwin" "$emit"
    "$tool" check --locked --offline --replay-only --target "$darwin" "$emit"
    if "$tool" check --locked --offline --target "$darwin" "$bad_proof" > "$work/$stage-rejection" 2>&1; then
        printf '%s\n' "$stage accepted a false backward displacement proof" >&2
        exit 1
    fi
    grep -Fq 'postcondition is not established on every return' "$work/$stage-rejection"
    grep -Fq 'ensures result == 5' "$work/$stage-rejection"
    printf '%s\n' "$stage source check, proof replay and false postcondition rejection pass"

    "$emit/build/$darwin/amd64-elf-writer" > "$work/$stage-images"
    cmp "$work/expected-images" "$work/$stage-images"
    printf '%s\n' "$stage malformed-object rejection and complete ELF byte agreement pass"
    dd if="$work/$stage-images" of="$work/$stage-local" bs=1 count="$local_size" 2>/dev/null
    dd if="$work/$stage-images" of="$work/$stage-argc" bs=1 skip="$local_size" 2>/dev/null
    chmod +x "$work/$stage-local" "$work/$stage-argc"
    "$bootstrap" verify --target "$amd64" "$work/local-reference" --image "$work/$stage-local"
    "$bootstrap" verify --target "$amd64" "$work/argc-reference" --image "$work/$stage-argc"

    if [ -n "$runner" ]; then
        result=0
        "$runner" "$work/$stage-local" </dev/null || result=$?
        test "$result" = 42
        result=0
        "$runner" "$work/$stage-argc" fixture </dev/null || result=$?
        test "$result" = 42
        result=0
        "$runner" "$work/$stage-argc" </dev/null || result=$?
        test "$result" = 7
        printf '%s\n' "$stage amd64 local calls and entry argv runtime pass"
    fi
done

#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_AMD64_LINUX_IMAGE]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-signed-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)

target=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin
traps='add-int8 subtract-int64 multiply-int64 negate-int64 divide-int64 divide-int8 modulo-zero cast-negative cast-large cast-small'
for role in $traps; do
    app="$work/$role"
    mkdir "$app"
    printf 'package "amd64-signed-%s" {}\n' "$role" > "$app/package.truss"
    case "$role" in
        add-int8) signature='left: Int8, right: Int8) -> Int8 { left + right }'; arguments='127, 1' ;;
        subtract-int64) signature='left: Int64, right: Int64) -> Int64 { left - right }'; arguments='-9223372036854775808, 1' ;;
        multiply-int64) signature='left: Int64, right: Int64) -> Int64 { left * right }'; arguments='-9223372036854775808, -1' ;;
        negate-int64) signature='value: Int64) -> Int64 { -value }'; arguments='-9223372036854775808' ;;
        divide-int64) signature='left: Int64, right: Int64) -> Int64 { left / right }'; arguments='-9223372036854775808, -1' ;;
        divide-int8) signature='left: Int8, right: Int8) -> Int8 { left / right }'; arguments='-128, -1' ;;
        modulo-zero) signature='left: Int64, right: Int64) -> Int64 { left modulo right }'; arguments='-8, 0' ;;
        cast-negative) signature='value: Int16) -> UInt64 { UInt64(value) }'; arguments='-1' ;;
        cast-large) signature='value: UInt64) -> Int64 { Int64(value) }'; arguments='18446744073709551615' ;;
        cast-small) signature='value: Int64) -> Int16 { Int16(value) }'; arguments='-32769' ;;
    esac
    printf 'function exercise(%s\nfunction main() -> UInt8 { if exercise(%s) == 0 { 0 } else { 1 } }\n' \
        "$signature" "$arguments" > "$app/main.truss"
    "$bootstrap" lock --offline --target "$target" "$app"
done

for stage in c0 c2; do
    case "$stage" in
        c0) tool=$bootstrap ;;
        c2) tool=$self_hosted ;;
    esac
    for role in scalar checked $traps; do
        app="$work/$stage-$role"
        mkdir "$app"
        case "$role" in
            scalar) original="$source/scalar"; name=amd64-signed-scalar ;;
            checked) original="$source/checked"; name=amd64-checked-signed ;;
            *) original="$work/$role"; name=amd64-signed-$role ;;
        esac
        cp "$original/"*.truss "$original/package.lock" "$app/"
        PATH=/nonexistent "$tool" check --locked --offline --target "$target" "$app"
        PATH=/nonexistent "$tool" build --locked --offline --target "$target" "$app"
        PATH=/nonexistent "$tool" check --locked --offline --replay-only --target "$target" "$app"
        generated="$app/build/$target/$name"
        cp -p "$generated" "$work/$stage-image-$role"
        PATH=/nonexistent "$tool" build --locked --offline --replay-only --target "$target" "$app"
        cmp "$generated" "$work/$stage-image-$role"
        if [ "$stage" = c0 ]; then
            "$bootstrap" verify --target "$target" "$app" --image "$generated"
        fi
    done

    bad="$work/$stage-bad-proof"
    mkdir "$bad"
    cp "$source/scalar/package.truss" "$source/scalar/package.lock" "$bad/"
    sed 's/result == left - right/result == left + right/' "$source/scalar/main.truss" > "$bad/main.truss"
    if PATH=/nonexistent "$tool" check --locked --offline --target "$target" "$bad" > "$work/$stage-proof-error" 2>&1; then
        printf '%s\n' "$stage accepted the false signed subtraction postcondition" >&2
        exit 1
    fi
    grep -Fq 'postcondition is not established on every return' "$work/$stage-proof-error"
    printf '%s\n' "$stage signed scalar and ten trap packages checked, built and strictly replayed"
    printf '%s\n' "$stage amd64 checked Result built and strictly replayed"
    printf '%s\n' "$stage rejected the false signed subtraction postcondition"
done

# The Rust bootstrap runs the typed result reference through its Darwin backend.
reference="$work/checked-darwin"
mkdir "$reference"
cp "$source/checked/"*.truss "$source/checked/package.lock" "$reference/"
PATH=/nonexistent "$bootstrap" check --locked --offline --target "$darwin" "$reference"
PATH=/nonexistent "$bootstrap" build --locked --offline --target "$darwin" "$reference"
PATH=/nonexistent "$bootstrap" check --locked --offline --replay-only --target "$darwin" "$reference"
ref_status=0
"$reference/build/$darwin/amd64-checked-signed" </dev/null > "$work/darwin-stdout" 2> "$work/darwin-stderr" || ref_status=$?
test "$ref_status" = 42
test ! -s "$work/darwin-stdout" && test ! -s "$work/darwin-stderr"

printf '%s\n' 'C0 Darwin checked Result reference passed'

if [ -z "$image" ]; then exit 0; fi
case "$image" in
    sha256:*) ;;
    *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
endpoint=$(docker context inspect --format '{{(index .Endpoints "docker").Host}}' "$context")
case "$endpoint" in
    unix://*) ;;
    *) printf '%s\n' 'expected a local Docker Unix socket' >&2; exit 2 ;;
esac
docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" \
    timeout --kill-after=2 30 sh -ceu '
        test "$(uname -m)" = x86_64
        for role in c0-scalar c2-scalar c0-checked c2-checked; do
            stage=${role%-*}
            program=${role#*-}
            status=0
            "/fixture/$stage-image-$program" > /tmp/stdout 2>/tmp/stderr || status=$?
            test "$status" = 42
            test ! -s /tmp/stdout && test ! -s /tmp/stderr
            printf "%s returned 42\n" "$role"
        done
        for stage in c0 c2; do
            for trap_case do
                status=0
                "/fixture/$stage-image-$trap_case" > /tmp/stdout 2>/tmp/stderr || status=$?
                if [ "$status" != 132 ]; then
                    printf "%s %s returned %s, expected SIGILL\n" "$stage" "$trap_case" "$status" >&2
                    exit 1
                fi
                test ! -s /tmp/stdout
                printf "%s %s trapped\n" "$stage" "$trap_case"
            done
        done
    ' sh $traps

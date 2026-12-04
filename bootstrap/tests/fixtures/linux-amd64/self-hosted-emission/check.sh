#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_LINUX_IMAGE_ID]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
if [ "$#" -eq 3 ]; then
    case "$image" in
        sha256:*) ;;
        *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
    esac
fi
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-emission-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
successful='straight-line control'
traps='overflow-u8 overflow-u64 overflow-product underflow divide-zero narrow-u8'
for role in $successful $traps; do
    executable=amd64-core-$role
    if [ "$role" = straight-line ]; then executable=amd64-core-emission; fi
    for stage in c0 c2; do
        case "$stage" in
            c0) compiler=$bootstrap ;;
            c2) compiler=$self_hosted ;;
        esac
        package=$work/$stage-$role
        mkdir "$package"
        cp "$source/$role/"*.truss "$source/$role/package.lock" "$package/"
        env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" "$package"
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$package"
        output="$package/build/$target/$executable"
        cp "$output" "$work/$stage-$role-image"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$package"
        env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$target" "$package"
        cmp "$output" "$work/$stage-$role-image"
        printf '%s amd64 %s fresh and replay outputs agree\n' "$stage" "$role"
        if [ "$stage" = c0 ]; then
            "$bootstrap" verify --target "$target" "$package" --image "$output"
        else
            machine=$(od -An -tu1 -j18 -N2 "$output" | xargs)
            test "$machine" = '62 0'
        fi
    done
done

for kind in unsupported bad-proof; do
    package=$work/$kind
    mkdir "$package"
    cp "$source/$kind/"*.truss "$source/$kind/package.lock" "$package/"
    case "$kind" in
        unsupported) status=5; diagnostic='unsupported checked core operation or ABI' ;;
        bad-proof) status=4; diagnostic='postcondition is not established' ;;
    esac
    for action in check build; do
        actual=0
        env PATH=/nonexistent "$self_hosted" "$action" --offline --locked --target "$target" "$package" \
            > "$work/rejected-stdout" 2> "$work/rejected-stderr" || actual=$?
        test "$actual" = "$status"
        test ! -s "$work/rejected-stdout"
        grep -Fq "$diagnostic" "$work/rejected-stderr"
        test ! -e "$package/build"
    done
    printf 'rejected %s before publishing an amd64 image\n' "$kind"
done

if [ -z "$image" ]; then exit 0; fi
docker --context "$context" run --rm --pull never --network none \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        ulimit -c 0
        printf "runner architecture %s\n" "$(uname -m)"
        successful=$1
        traps=$2
        for role in $successful $traps; do
            expected=132
            case " $successful " in *" $role "*) expected=42 ;; esac
            for stage in c0 c2; do
                result=0
                env -i PATH=/nonexistent "/fixture/$stage-$role-image" > /tmp/stdout 2>/tmp/stderr || result=$?
                test "$result" = "$expected"
                test ! -s /tmp/stdout
                if [ "$expected" = 42 ]; then test ! -s /tmp/stderr; fi
                printf "%s amd64 %s exited %s\n" "$stage" "$role" "$expected"
            done
        done
    ' sh "$successful" "$traps"

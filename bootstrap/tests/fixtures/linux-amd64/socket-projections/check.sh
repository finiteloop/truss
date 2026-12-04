#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_AMD64_LINUX_IMAGE]' >&2
    exit 2
fi
c0=$(command -v "$1")
c2=$(command -v "$2")
image=${3-}
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
if [ -n "$image" ]; then
    case "$image" in sha256:*) ;; *) exit 2 ;; esac
    endpoint=$(docker context inspect --format '{{(index .Endpoints "docker").Host}}' "$context")
    case "$endpoint" in
        unix://*) ;;
        *) printf '%s\n' 'Expected a local Docker Unix socket' >&2; exit 2 ;;
    esac
fi
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
repo=$(CDPATH= cd -- "$source/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-socket-projections.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)
target=x86_64-unknown-linux-gnu
mkdir -p "$work/images/c0" "$work/images/c2"

for role in tcp tcp-reactor udp unix unix-reactor; do
    case "$role" in
        tcp)
            body="$repo/bootstrap/tests/fixtures/linux-tcp"
            profile="$body"
            executable=linux-tcp
            ;;
        tcp-reactor)
            body="$repo/bootstrap/tests/fixtures/tcp-reactor"
            profile="$source/tcp-reactor"
            executable=tcp-reactor-loopback
            ;;
        udp)
            body="$repo/library/network/udp/tests/loopback"
            profile="$repo/library/network/udp/tests/linux-loopback"
            executable=udp-loopback
            ;;
        unix)
            body="$repo/library/network/unix-socket/tests/loopback"
            profile="$repo/library/network/unix-socket/tests/linux-loopback"
            executable=unix-socket-loopback
            ;;
        unix-reactor)
            body="$repo/library/network/unix-socket/tests/reactor"
            profile="$repo/library/network/unix-socket/tests/linux-reactor"
            executable=unix-socket-reactor
            ;;
    esac
    for stage in c0 c2; do
        case "$stage" in c0) compiler=$c0 ;; c2) compiler=$c2 ;; esac
        app="$work/$stage-$role"
        mkdir "$app"
        cp "$body/main.truss" "$profile/package.truss" "$profile/package.lock" "$app/"
        TRUSS_LIBRARY_ROOT="$repo" "$c0" fetch --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" build --locked --offline --target "$target" "$app"
        cp -p "$app/build/$target/$executable" "$work/images/$stage/$role"
        env PATH=/nonexistent "$compiler" build --locked --offline --replay-only --target "$target" "$app"
        cmp "$app/build/$target/$executable" "$work/images/$stage/$role"
    done
    "$c0" verify --target "$target" "$work/c0-$role" --image "$work/images/c0/$role"
done
python3 -B "$source/check_images.py" "$work/images"

if [ -z "$image" ]; then exit 0; fi
docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$work/images,target=/fixtures,readonly" "$image" sh -ceu '
        test "$(uname -m)" = x86_64
        ulimit -c 0
        for stage in c0 c2; do
            for role in tcp tcp-reactor udp unix unix-reactor; do
                expected=0
                if [ "$role" = tcp ]; then expected=42; fi
                result=0
                timeout --kill-after=2 15 "/fixtures/$stage/$role" > /tmp/out 2> /tmp/err || result=$?
                test "$result" -eq "$expected"
                test ! -s /tmp/out && test ! -s /tmp/err
                printf "%s %s exited %s\n" "$stage" "$role" "$result"
            done
        done
        result=0
        /fixtures/c2/bad-projection > /tmp/out 2> /tmp/err || result=$?
        test "$result" -eq 132
        test ! -s /tmp/out
        printf "C2 wrong nominal IPv4 extent trapped (exit %s)\n" "$result"
    '

#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP CACHED_AMD64_LINUX_IMAGE' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
image=$2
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
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-exclusive-directory-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)
target=x86_64-unknown-linux-gnu
cp "$source/"*.truss "$source/package.lock" "$work/"
"$bootstrap" check --locked --offline --target "$target" "$work"
"$bootstrap" build --locked --offline --target "$target" "$work"
"$bootstrap" check --locked --offline --replay-only --target "$target" "$work"
"$bootstrap" build --locked --offline --replay-only --target "$target" "$work"
candidate="$work/build/$target/amd64-exclusive-directory"
"$bootstrap" verify --target "$target" "$work" --image "$candidate"
cp -p "$candidate" "$work/candidate"

# The exclusive-open thunk is last in this profile and has no identity trailer.
extent=$(wc -c < "$candidate" | tr -d ' ')
thunk=$((extent - 120))
for at in 77 90; do
    cp "$candidate" "$work/altered"
    printf '\000' | dd of="$work/altered" bs=1 seek="$((thunk + at))" conv=notrunc 2>/dev/null
    if "$bootstrap" verify --target "$target" "$work" --image "$work/altered" > "$work/rejected" 2>&1; then
        printf '%s\n' 'the linked checker accepted an altered exclusive directory thunk' >&2
        exit 1
    fi
    rg -q 'changed amd64 OpenLockedDirectory syscall thunk' "$work/rejected"
done
printf '%s\n' 'linked verifier rejects changes to the interrupted-lock retry and failure close'

docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" \
    timeout --kill-after=2 30 sh -ceu '
        test "$(uname -m)" = x86_64
        work=$(mktemp -d)
        cd "$work"
        mkdir lockdir
        : > regular
        mkfifo gate
        exec 8<lockdir
        exec 9<>gate
        flock -x 8
        /fixture/candidate <gate >out 2>err 8<&- 9<&- &
        child=$!
        trap "kill \"$child\" 2>/dev/null || :" EXIT

        while [ "$(cat err)" != B ]; do kill -0 "$child"; sleep .025; done
        tries=0
        while [ "$tries" -lt 10 ]; do
            test ! -s out
            kill -0 "$child"
            sleep .025
            tries=$((tries + 1))
        done
        flock -u 8

        while [ "$(cat out)" != L ]; do kill -0 "$child"; sleep .025; done
        exec 7<lockdir
        if flock -xn 7; then
            printf "%s\n" "independent contender acquired a directory still locked by Truss" >&2
            exit 1
        fi
        printf g >&9
        status=0
        wait "$child" || status=$?
        trap - EXIT
        test "$status" = 42
        test "$(cat out)" = LU
        test "$(cat err)" = B
        flock -xn 7
        printf "%s\n" "bounded open rejection, contention, live ownership and release pass"
    '

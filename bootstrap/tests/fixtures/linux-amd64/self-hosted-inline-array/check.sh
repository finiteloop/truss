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
fixture="$source/../inline-record-array"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-inline-array-copy.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)
target=x86_64-unknown-linux-gnu
for stage in c0 c2; do
    case "$stage" in c0) tool=$bootstrap ;; c2) tool=$self_hosted ;; esac
    app="$work/$stage"
    mkdir "$app"
    cp "$fixture/"*.truss "$fixture/package.lock" "$app/"
    PATH=/nonexistent "$tool" check --locked --offline --target "$target" "$app"
    PATH=/nonexistent "$tool" build --locked --offline --target "$target" "$app"
    PATH=/nonexistent "$tool" check --locked --offline --replay-only --target "$target" "$app"
    generated="$app/build/$target/amd64-inline-record-array"
    if [ "$stage" = c0 ]; then
        "$bootstrap" verify --target "$target" "$app" --image "$generated"
    else
        # The copy follows an entire frame-word clear and uses the exact
        # six- and 64-byte widths of the independently compiled fixture.
        od -An -v -t x1 "$generated" | tr -d '[:space:]' > "$work/c2-hex"
        grep -Fq fcf348ab4889d7b906000000f3a4 "$work/c2-hex"
        grep -Fq fcf348ab4889d7b940000000f3a4 "$work/c2-hex"
    fi
    cp -p "$generated" "$work/$stage-image"
    printf '%s\n' "$stage inline array copy checked, built, strictly replayed and linked"
done

bad="$work/invalid"
mkdir "$bad"
cp "$fixture/package.truss" "$fixture/package.lock" "$bad/"
sed 's/values: \[fill; 8\]/values: [fill; 7]/' "$fixture/main.truss" > "$bad/main.truss"
if PATH=/nonexistent "$bootstrap" check --locked --offline --target "$target" "$bad" > "$work/rejected" 2>&1; then exit 1; fi
grep -Fq 'expected Array { element: Unsigned(64), len: 8 }, got Array { element: Unsigned(64), len: 7 }' "$work/rejected"
if PATH=/nonexistent "$self_hosted" check --locked --offline --target "$target" "$bad" > "$work/rejected" 2>&1; then exit 1; fi
grep -Fq 'type mismatch' "$work/rejected"
printf '%s\n' 'both stages reject the wrong inline array extent'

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
        for stage in c0 c2; do
            status=0
            "/fixture/$stage-image" > /tmp/stdout 2>/tmp/stderr || status=$?
            test "$status" = 42
            test ! -s /tmp/stdout && test ! -s /tmp/stderr
            printf "%s inline array copy exited 42\n" "$stage"
        done
    '

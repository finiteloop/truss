#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh AMD64_SELF_HOSTED CACHED_LINUX_IMAGE [PREVIOUS_AMD64_SELF_HOSTED]' >&2
    exit 2
fi
compiler=$(command -v "$1")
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
repo=$(CDPATH= cd -- "$source/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-native-tests.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)
mkdir "$work/tools" "$work/suite"
cp -p "$compiler" "$work/tools/truss"
if [ "$#" -eq 3 ]; then
    previous=$(command -v "$3")
    cp -p "$previous" "$work/tools/previous"
fi
cp "$source/package.tests" "$work/suite/"
cp -R "$source/tests" "$work/suite/"
awk -v target=aarch64-unknown-linux-gnu -f "$repo/tools/project-target-lock.awk" \
    "$work/suite/tests/changed/package.lock" > "$work/suite/arm64-only.lock"

docker --context "$context" run --rm --pull never --network none \
    --mount "type=bind,source=$work/tools,target=/tools,readonly" \
    --mount "type=bind,source=$work/suite,target=/suite,readonly" "$image" \
    timeout --kill-after=2 45 sh -ceu '
        # Keep generated proof receipts and test baselines inside the container.
        scratch=$(mktemp -d)
        cp -R /suite/. "$scratch"
        cd "$scratch"
        architecture=$(uname -m)
        printf "Linux engine %s\n" "$architecture"
        amd64=x86_64-unknown-linux-gnu
        arm64=aarch64-unknown-linux-gnu
        target_test() {
            PATH=/nonexistent /tools/truss test . --target "$@"
        }

        printf "%s\n" tests/native tests/native tests/changed tests/rejected > expected-paths
        target_test "$amd64" --list --paths > paths
        cmp expected-paths paths
        if [ -x /tools/previous ]; then
            PATH=/nonexistent /tools/previous test . --target "$amd64" --list --paths > paths
            cmp expected-paths paths
            if PATH=/nonexistent /tools/previous test . --target "$amd64" > out 2> err; then
                printf "%s\n" "previous compiler unexpectedly executed the amd64 suite" >&2
                exit 1
            fi
            grep -Fq "does not yet support test execution or affected selection" err
            printf "%s\n" "previous compiler listed exact paths and reached its native-test gate"
        fi

        target_test "$amd64" 2> err
        for name in native replay changed rejected; do grep -Fxq "test $name" err; done
        baseline="build/$amd64/.test-baseline"
        test -s "$baseline"
        test -s "tests/native/build/$amd64/.proof-cache"
        test ! -e "build/$arm64/.test-baseline"
        cp "$baseline" before
        printf "%s\n" "amd64 run, proof replay, check and expected rejection passed"

        target_test "$amd64" --affected --list > selection 2> err
        printf "native\trun\tunchanged\nreplay\treplay\tunchanged\nchanged\tcheck\tunchanged\nrejected\treject\tunchanged\n" > expected
        cmp expected selection
        grep -Fxq "affected: 0 selected, 4 unchanged, 0 removed" err

        target_test "$amd64" --case native 2> err
        grep -Fxq "test native" err
        if grep -Fxq "test changed" err; then exit 1; fi
        cmp before "$baseline"

        if [ "$architecture" = aarch64 ]; then
            target_test "$arm64" 2> err
            test -s "build/$arm64/.test-baseline"
            cmp before "$baseline"
            if cmp -s "$baseline" "build/$arm64/.test-baseline"; then exit 1; fi
            printf "%s\n" "ARM64 and amd64 baselines are independent under the same compiler"
        fi

        printf "%s\n" "function main() -> UInt8 { if 2 == 2 { 0 } else { 1 } }" > tests/changed/main.truss
        target_test "$amd64" --affected --list > selection 2> err
        printf "native\trun\tunchanged\nreplay\treplay\tunchanged\nchanged\tcheck\tchanged\nrejected\treject\tunchanged\n" > expected
        cmp expected selection
        grep -Fxq "affected: 1 selected, 3 unchanged, 0 removed" err
        target_test "$amd64" --affected 2> err
        grep -Fxq "test changed (changed)" err
        grep -Fxq "affected: 1 selected, 3 unchanged, 0 removed" err
        cmp before "$baseline"
        printf "%s\n" "amd64 affected list and run selected only the edited case"

        lock="tests/changed/package.lock"
        cp "$lock" saved-lock
        cp arm64-only.lock "$lock"
        if target_test "$amd64" --case changed > out 2> err; then exit 1; fi
        grep -Fiq "run truss lock --target $amd64" err
        grep -Fq "missing or stale Linux package lock" err
        mv saved-lock "$lock"
        cmp before "$baseline"
        printf "%s\n" "amd64 ignores the ARM64 graph when its own graph is missing"

        printf "%s\n" "function main() -> UInt8 { 1 }" > tests/native/main.truss
        if target_test "$amd64" --case native > out 2> err; then exit 1; fi
        grep -Fq "test native failed" err
        cmp before "$baseline"
        printf "%s\n" "nonzero amd64 child exit fails the explicit runtime case"
    '

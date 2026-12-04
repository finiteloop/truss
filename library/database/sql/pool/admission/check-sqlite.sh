#!/bin/sh
set -eu

if [ "$#" -ne 4 ]; then
    printf 'usage: sh check-sqlite.sh BOOTSTRAP SELF_HOSTED APPROVED_SQLITE_LIBRARIES LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
assets=$3
image=$4
case "$image" in sha256:*) ;; *) exit 2 ;; esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sql-admission-sqlite.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=aarch64-unknown-linux-gnu
source="$here/tests/concurrent"
profile="$source/linux-sqlite"
app="$work/app"
bundle="$work/bundle"
mkdir "$app" "$bundle"
cp "$source/"*.truss "$profile/package.truss" "$profile/package.lock" "$app/"
cp "$profile/package.linux-native.lock" "$bundle/"
for name in libsqlite3.so.0 libm.so.6 libc.so.6 ld-linux-aarch64.so.1; do
    test -f "$assets/$name" && test ! -L "$assets/$name"
    cp "$assets/$name" "$bundle/$name"
done
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
env PATH=/nonexistent "$bootstrap" build-native --linux-sqlite-shared "$app" "$bundle" c0
env PATH=/nonexistent "$self_hosted" linux-sqlite-shared-candidate "$app" "$bundle/c2"
test ! -x "$bundle/c2"

image_word() {
    od -An -t u4 -j "$2" -N 4 "$1" | tr -d '[:space:]'
}

# C0 retains the provider bodies for supervisor liveness and pending signals.
# C2 selects the fixture's entry closure and omits those two local adapters.
# Compare every retained instruction following the last SQLite import thunk.
c0_end=$(image_word "$bundle/c0" "$((64 + 2 * 56 + 32))")
c2_end=$(image_word "$bundle/c2" "$((64 + 2 * 56 + 32))")
c0_locals=$((c0_end - 118 * 4))
[ "$(image_word "$bundle/c0" "$((c0_locals - 4))")" -eq 3592356352 ]
{
    dd if="$bundle/c0" bs=1 skip="$c0_locals" count="$((32 * 4))" 2>/dev/null
    dd if="$bundle/c0" bs=1 skip="$((c0_locals + 42 * 4))" count="$((73 * 4))" 2>/dev/null
} > "$work/c0-local"
check_candidate_locals() {
    end=$(image_word "$1" "$((64 + 2 * 56 + 32))")
    locals=$((end - 105 * 4))
    [ "$(image_word "$1" "$((locals - 4))")" -eq 3592356352 ] || return 1
    dd if="$1" of="$work/candidate-local" bs=1 skip="$locals" count="$((105 * 4))" 2>/dev/null
    cmp -s "$work/c0-local" "$work/candidate-local"
}
check_candidate_locals "$bundle/c2"
cp "$bundle/c2" "$work/mutated-thunk"
printf '\000' | dd of="$work/mutated-thunk" bs=1 seek="$((c2_end - 32))" conv=notrunc 2>/dev/null
if check_candidate_locals "$work/mutated-thunk"; then
    printf 'accepted a changed worker fork thunk\n' >&2
    exit 1
fi
printf 'Matched 105 retained local thunk instructions and rejected a changed fork thunk\n'

# Both stages must reject a reachable buffered stdout binding in this profile.
sed 's/^function main() -> UInt8 imports P = Pipe, W = ProcessWorkers effects { host_io } {$/function main() -> UInt8 imports P = Pipe, W = ProcessWorkers effects { host_io, write_stdout } {\n    write_byte(0)/' \
    "$source/main.truss" > "$app/main.truss"
grep -Fq 'write_byte(0)' "$app/main.truss"
reject_binding() {
    stage=$1
    diagnostic=$2
    shift 2
    if env PATH=/nonexistent "$@" > "$work/$stage-reject.log" 2>&1; then
        printf '%s accepted an unlisted host binding\n' "$stage" >&2
        exit 1
    fi
    grep -Fq "$diagnostic" "$work/$stage-reject.log" || { cat "$work/$stage-reject.log" >&2; exit 1; }
    test ! -e "$bundle/reject-$stage"
}
reject_binding c0 'unsupported scoped Linux ELF host import _putchar' \
    "$bootstrap" build-native --linux-sqlite-shared "$app" "$bundle" reject-c0
reject_binding c2 'rejected a reachable host operation' \
    "$self_hosted" linux-sqlite-shared-candidate "$app" "$bundle/reject-c2"

docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$bundle,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            readelf --wide --dynamic --use-dynamic --relocs "/fixture/$stage" > /tmp/sqlite-elf
            grep -Fq "\$ORIGIN/libsqlite3.so.0" /tmp/sqlite-elf
            test "$(grep -c "(NEEDED)" /tmp/sqlite-elf)" -eq 1
            test "$(grep -c R_AARCH64_GLOB_DAT /tmp/sqlite-elf)" -eq 18
            timeout 15 env -i /fixture/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture "/fixture/$stage"
            printf "linux-sqlite %s passed concurrent admission and retirement\n" "$stage"
        done
    '

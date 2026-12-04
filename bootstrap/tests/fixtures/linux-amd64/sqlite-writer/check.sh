#!/bin/sh
set -eu

if [ "$#" -ne 5 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED APPROVED_PROBE BUNDLE CACHED_LINUX_IMAGE_ID' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
probe=$(CDPATH= cd -- "$3" && pwd -P)
bundle=$(CDPATH= cd -- "$4" && pwd -P)
image=$5
case "$image" in
    sha256:*) ;;
    *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
endpoint=$(docker context inspect --format '{{(index .Endpoints "docker").Host}}' "$context")
case "$endpoint" in
    unix://*) ;;
    *) printf '%s\n' 'Expected a local Docker Unix socket' >&2; exit 2 ;;
esac
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
repo=$(CDPATH= cd -- "$source/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-sqlite-writer.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)
amd64=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin
mkdir "$work/bundle" "$work/packets" "$work/probe"
for file in ld-linux-x86-64.so.2 libc.so.6 libm.so.6 libsqlite3.so.0; do
    cp -p "$bundle/$file" "$work/bundle/"
done
cp -R "$probe/"*.truss "$probe/packages" "$work/probe/"
projector="$repo/tools/project-target-lock.awk"
awk -v target="$amd64" -f "$projector" "$probe/package.lock" > "$work/probe/package.lock"
awk -v target="$amd64" -f "$projector" "$bundle/package.linux-native.lock" > "$work/bundle/package.linux-native.lock"
probe="$work/probe"
bundle="$work/bundle"
"$bootstrap" build-native --linux-sqlite-probe --target "$amd64" "$probe" "$bundle" reference
"$bootstrap" verify-native --linux-sqlite-probe --target "$amd64" "$probe" "$bundle" reference
python3 -B "$source/packets.py" "$bundle/reference" "$probe" "$bundle" "$work/packets"

for stage in c0 c2; do
    case "$stage" in
        c0) tool=$bootstrap ;;
        c2) tool=$self_hosted ;;
    esac
    app="$work/$stage"
    mkdir "$app"
    cp "$source/emit/"*.truss "$source/emit/package.lock" "$app/"
    for file in amd64_host amd64_daemon_host amd64_network_host amd64_thread_runtime elf elf_amd64 elf_amd64_sqlite elf_dynamic sha256; do
        cp "$repo/compiler/$file.truss" "$app/"
    done
    {
        rg '^const FILE_FAILURE:' "$repo/compiler/filesystem.truss"
        sed -n '/^function filesystem_append(/,/^}/p' "$repo/compiler/filesystem.truss"
        bindings=$(rg --no-filename -o '\bHOST_[A-Z0-9_]+\b' \
            "$repo/compiler/amd64_host.truss" "$repo/compiler/amd64_daemon_host.truss" \
            "$repo/compiler/amd64_network_host.truss" | LC_ALL=C sort -u | paste -sd '|' -)
        rg --no-filename "^const ($bindings):" "$repo/compiler/"*.truss
        sed -n '/^record ElfSqliteDynamicTables {/,/^}/p' "$repo/compiler/elf_sqlite.truss"
        sed -n '/^function elf_sqlite_dynamic_relocation(/,/^}/p' "$repo/compiler/elf_sqlite.truss"
        sed -n '/^function elf_sqlite_tag(/,/^}/p' "$repo/compiler/elf_sqlite.truss"
    } > "$app/compiler_helpers.truss"
    TRUSS_LIBRARY_ROOT="$repo" "$bootstrap" fetch --offline --locked --target "$darwin" "$app"
    "$tool" check --locked --offline --target "$darwin" "$app"
    "$tool" build --locked --offline --target "$darwin" "$app"
    "$tool" check --locked --offline --replay-only --target "$darwin" "$app"

    emitter="$app/build/$darwin/amd64-sqlite-writer"
    for role in reference smoke limit; do
        "$emitter" < "$work/packets/$role" > "$bundle/$stage-$role"
        chmod +x "$bundle/$stage-$role"
    done
    cmp "$bundle/reference" "$bundle/$stage-reference"
    "$bootstrap" verify-native --linux-sqlite-probe --target "$amd64" "$probe" "$bundle" "$stage-reference"
    for role in missing-version unauthorized undeclared-main interior-thunk overlap patched over-limit; do
        result=0
        "$emitter" < "$work/packets/$role" > "$work/rejected" || result=$?
        if [ "$result" -ne 5 ] || [ -s "$work/rejected" ]; then
            printf '%s\n' "$stage did not reject $role with its full output unchanged" >&2
            exit 1
        fi
    done
    printf '%s\n' "$stage source, strict replay, exact linked parity and seven rejection cases pass"
done

cmp "$bundle/c0-smoke" "$bundle/c2-smoke"
cmp "$bundle/c0-limit" "$bundle/c2-limit"
cp "$bundle/c2-reference" "$bundle/changed-relocation"
printf '\000' | dd of="$bundle/changed-relocation" bs=1 seek="$((65536 + 608 + 8))" conv=notrunc 2>/dev/null
if "$bootstrap" verify-native --linux-sqlite-probe --target "$amd64" "$probe" "$bundle" changed-relocation > "$work/rejected" 2>&1; then
    printf '%s\n' 'The independent check accepted a modified relocation type' >&2
    exit 1
fi
grep -Eq 'changed amd64 (SQLite relocation|dynamic ELF import symbol or relocation)' "$work/rejected"
printf '%s\n' 'Independent linked checker rejected modified GLOB_DAT type'

docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$bundle,target=/bundle,readonly" "$image" timeout --kill-after=2 30 sh -ceu '
        test "$(uname -m)" = x86_64
        cmp /lib64/ld-linux-x86-64.so.2 /bundle/ld-linux-x86-64.so.2
        expect_status() {
            expected=$1
            shift
            result=0
            "$@" > /tmp/out 2> /tmp/err || result=$?
            test "$result" -eq "$expected"
            test ! -s /tmp/out && test ! -s /tmp/err
        }
        for stage in c0 c2; do
            path="/bundle/$stage-reference"
            env -i /bundle/ld-linux-x86-64.so.2 --inhibit-cache --list "$path" > /tmp/loaded
            for soname in libsqlite3.so.0 libm.so.6 libc.so.6; do
                grep -Fq "/bundle/$soname" /tmp/loaded
            done
            expect_status 42 env -i "$path" probe
            expect_status 2 env -i /bundle/ld-linux-x86-64.so.2 --inhibit-cache "$path"
            expect_status 4 env -i /bundle/ld-linux-x86-64.so.2 --inhibit-cache "$path" wrong
            expect_status 42 env -i /bundle/ld-linux-x86-64.so.2 --inhibit-cache "/bundle/$stage-smoke"
            expect_status 42 env -i /bundle/ld-linux-x86-64.so.2 --inhibit-cache "/bundle/$stage-limit"
            printf "%s real SQLite, argv, omitted arguments and exact 64 KiB RX boundary pass\n" "$stage"
        done
    '

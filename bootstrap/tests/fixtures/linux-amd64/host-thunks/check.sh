#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_AMD64_LINUX_IMAGE]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
if [ "$#" -eq 3 ]; then
    case "$image" in
        sha256:*) ;;
        *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
    esac
    endpoint=$(docker context inspect --format '{{(index .Endpoints "docker").Host}}' "$context")
    case "$endpoint" in
        unix://*) ;;
        *) printf '%s\n' 'expected a local Docker Unix socket' >&2; exit 2 ;;
    esac
fi
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
repo=$(CDPATH= cd -- "$source/../../../../.." && pwd -P)
fixtures="$repo/bootstrap/tests/fixtures"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-host-thunks-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)

host_slots=$(sed -n 's/^const AMD64_HOST_SLOTS: UnsignedWord = \([0-9][0-9]*\)$/\1/p' "$repo/compiler/amd64_host.truss")
test "$host_slots" -ge 28
amd64=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin
for role in base descriptor files process; do
    case "$role" in
        base)
            fixture="$source/reference"
            name=amd64-host-thunk-reference
            tail_bytes=350
            slots='1 2 3 4 8 22 23 26 27'
            ;;
        descriptor)
            fixture="$fixtures/linux-amd64/descriptor-path"
            name=amd64-descriptor-path
            tail_bytes=373
            slots='5 8 9 18 25'
            ;;
        files)
            fixture="$fixtures/linux-files"
            name=linux-files
            tail_bytes=617
            slots='6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21'
            ;;
        process)
            fixture="$fixtures/linux-process-run"
            name=linux-process-run
            tail_bytes=501
            slots='22 23 24'
            ;;
    esac
    reference="$work/$role-reference"
    mkdir "$reference"
    cp "$fixture/"*.truss "$fixture/package.$amd64.lock" "$reference/"
    TRUSS_LIBRARY_ROOT="$repo" "$bootstrap" fetch --offline --locked --target "$amd64" "$reference"
    "$bootstrap" build --locked --offline --target "$amd64" "$reference"
    "$bootstrap" check --locked --offline --replay-only --target "$amd64" "$reference"
    original="$reference/build/$amd64/$name"
    "$bootstrap" verify --target "$amd64" "$reference" --image "$original"
    cp "$original" "$work/$role-original"
    extent=$(wc -c < "$original" | tr -d ' ')
    prefix=$((extent - tail_bytes))
    test "$prefix" -ge 194
    (
        slot=0
        while [ "$slot" -lt "$host_slots" ]; do
            case " $slots " in
                *" $slot "*) printf '\001' ;;
                *) printf '\000' ;;
            esac
            slot=$((slot + 1))
        done
        dd if="$original" bs=1 count="$prefix" 2>/dev/null
    ) > "$work/$role-input"
done
cp "$fixtures/linux-amd64/descriptor-path/run.sh" "$work/descriptor-check.sh"

for stage in c0 c2; do
    case "$stage" in
        c0) tool=$bootstrap ;;
        c2) tool=$self_hosted ;;
    esac
    app="$work/$stage"
    mkdir "$app"
    cp "$source/replace/"*.truss "$source/replace/package.lock" "$app/"
    for file in amd64_host amd64_daemon_host amd64_network_host amd64_thread_runtime sha256; do
        cp "$repo/compiler/$file.truss" "$app/"
    done
    {
        rg '^const FILE_FAILURE:' "$repo/compiler/filesystem.truss"
        sed -n '/^function filesystem_append(/,/^}/p' "$repo/compiler/filesystem.truss"
        bindings=$(rg --no-filename -o '\bHOST_[A-Z0-9_]+\b' \
            "$repo/compiler/amd64_host.truss" "$repo/compiler/amd64_daemon_host.truss" \
            "$repo/compiler/amd64_network_host.truss" "$source/replace/"*.truss | LC_ALL=C sort -u | paste -sd '|' -)
        rg --no-filename "^const ($bindings):" "$repo/compiler/"*.truss
    } > "$app/compiler_helpers.truss"
    TRUSS_LIBRARY_ROOT="$repo" "$bootstrap" fetch --offline --locked --target "$darwin" "$app"
    "$tool" check --locked --offline --target "$darwin" "$app"
    "$tool" build --locked --offline --target "$darwin" "$app"
    "$tool" check --locked --offline --replay-only --target "$darwin" "$app"

    for role in base descriptor files process; do
        generated="$work/$stage-$role"
        "$app/build/$darwin/amd64-host-thunk-replace" < "$work/$role-input" > "$generated"
        chmod +x "$generated"
        cmp "$work/$role-original" "$generated"
        "$bootstrap" verify --target "$amd64" "$work/$role-reference" --image "$generated"
    done
    printf '%s\n' "$stage source, strict replay and exact byte parity across all 27 thunks pass"
done

extent=$(wc -c < "$work/base-original" | tr -d ' ')
cp "$work/c2-base" "$work/altered"
printf '\000' | dd of="$work/altered" bs=1 seek="$((extent - 350))" conv=notrunc 2>/dev/null
if "$bootstrap" verify --target "$amd64" "$work/base-reference" --image "$work/altered" > "$work/rejected" 2>&1; then
    printf '%s\n' 'the linked checker accepted an altered read thunk' >&2
    exit 1
fi
grep -Fq 'changed amd64 Read syscall thunk' "$work/rejected"

cp "$work/c2-base" "$work/altered"
identity_at=$((extent - 16))
first_byte=$(od -An -tu1 -j"$identity_at" -N1 "$work/base-original" | xargs)
if [ "$first_byte" = 0 ]; then
    printf '\001'
else
    printf '\000'
fi | dd of="$work/altered" bs=1 seek="$identity_at" conv=notrunc 2>/dev/null
if "$bootstrap" verify --target "$amd64" "$work/base-reference" --image "$work/altered" > "$work/rejected" 2>&1; then
    printf '%s\n' 'the linked checker accepted a modified image digest' >&2
    exit 1
fi
grep -Fq 'changed amd64 image identity' "$work/rejected"
# Image identity comes after the exclusive-directory thunk in the base image.
cp "$work/c2-base" "$work/altered"
directory_at=$((identity_at - 40 - 120))
printf '\000' | dd of="$work/altered" bs=1 seek="$((directory_at + 90))" conv=notrunc 2>/dev/null
if "$bootstrap" verify --target "$amd64" "$work/base-reference" --image "$work/altered" > "$work/rejected" 2>&1; then
    printf '%s\n' 'the linked checker accepted an altered exclusive-directory close' >&2
    exit 1
fi
grep -Fq 'changed amd64 OpenLockedDirectory syscall thunk' "$work/rejected"
printf '%s\n' 'linked checker rejects separate stdio, directory-lock and digest mutations'

if [ -z "$image" ]; then exit 0; fi
docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" timeout --kill-after=2 30 sh -ceu '
        test "$(uname -m)" = x86_64
        printf "x\000y" > /tmp/stdio
        cat /tmp/stdio > /tmp/expected-base
        tail -c 16 /fixture/base-original >> /tmp/expected-base
        printf "input\n" > /tmp/process-input
        printf out > /tmp/expected-process-out
        printf err > /tmp/expected-process-err
        for stage in c0 c2; do
            mkdir "/tmp/$stage-base"
            (
                cd "/tmp/$stage-base"
                mkdir lockdir
                mkfifo gate
                exec 8<lockdir
                exec 9<>gate
                flock -x 8
                "/fixture/$stage-base" ab <gate >out 2>err 8<&- 9<&- &
                child=$!
                trap "kill \"$child\" 2>/dev/null || :" EXIT

                while [ "$(cat err)" != B ]; do kill -0 "$child"; sleep .025; done
                tries=0
                while [ "$tries" -lt 10 ]; do
                    test "$(cat err)" = B
                    test ! -s out
                    kill -0 "$child"
                    sleep .025
                    tries=$((tries + 1))
                done
                flock -u 8
                while [ "$(cat err)" != BL ]; do kill -0 "$child"; sleep .025; done

                exec 7<lockdir
                if flock -xn 7; then
                    printf "%s\n" "independent contender acquired a directory still locked by Truss" >&2
                    exit 1
                fi
                cat /tmp/stdio >&9
                status=0
                wait "$child" || status=$?
                trap - EXIT
                test "$status" = 42
                cmp /tmp/expected-base out
                flock -xn 7
            )
            sh /fixture/descriptor-check.sh "/fixture/$stage-descriptor"

            mkdir "/tmp/$stage-files"
            (
                cd "/tmp/$stage-files"
                status=0
                "/fixture/$stage-files" > /tmp/out 2>/tmp/error || status=$?
                test "$status" = 42
                test ! -s /tmp/out && test ! -s /tmp/error
                test "$(cat files-fixture/result)" = sou
                test "$(stat -c %a files-fixture/result)" = 755
                test ! -e files-fixture/stage-000000 && test ! -e files-fixture/stage-000001
            )

            status=0
            TRUSS_LINUX_RUN_TOKEN=inherited "/fixture/$stage-process" \
                < /tmp/process-input > /tmp/out 2>/tmp/error || status=$?
            test "$status" = 42
            cmp /tmp/expected-process-out /tmp/out
            cmp /tmp/expected-process-err /tmp/error
            printf "%s\n" "$stage amd64 stdio, memory, exclusive directory lock, identity, procfs, Files and child process runtime pass"
        done
    '

#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP CACHED_LINUX_IMAGE_ID' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
image=$2
case "$image" in
    sha256:*) ;;
    *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-$(docker context show)}
engine=$(docker --context "$context" info --format '{{.OSType}}/{{.Architecture}}')
case "$engine" in
    linux/aarch64|linux/arm64) engine_platform=linux/arm64 ;;
    linux/x86_64|linux/amd64) engine_platform=linux/amd64 ;;
    *) printf 'Unsupported Docker engine platform: %s\n' "$engine" >&2; exit 1 ;;
esac
platform=$(docker --context "$context" image inspect --format '{{.Os}}/{{.Architecture}}' "$image")
case "$platform" in
    linux/arm64) runner_arch=aarch64 ;;
    linux/amd64) runner_arch=x86_64 ;;
    *) printf 'Unsupported Docker runner platform: %s\n' "$platform" >&2; exit 1 ;;
esac
# A translated container can report x86_64 from uname. Use the engine too.
if [ "$engine_platform" = linux/amd64 ] && [ "$platform" = linux/amd64 ]; then
    region_role=regions
    region_scope='kernel allocation failure'
else
    region_role=regions-overlimit
    region_scope='translation-safe extent rejection'
fi
printf 'Testing amd64 with a %s Docker runner on a %s Docker engine\n' "$platform" "$engine_platform"

source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
for role in exit stdio bytes indirect wide-arguments mutable-loan bitwise compact-records owned-aggregates owned-storage record-storage inline-record-array large-frame typed-sequence signed-integer checked-integer "$region_role" regular file-publication positioned-io files argv process-run descriptor-path image-identity; do
    app="$work/$role"
    fixture="$source/$role"
    executable="amd64-$role"
    case "$role" in
        regions|regions-overlimit)
            fixture="$source/../linux-regions"
            executable=linux-regions
            ;;
        file-publication|positioned-io|files|argv|process-run|image-identity)
            fixture="$source/../linux-$role"
            executable="linux-$role"
            ;;
    esac
    mkdir "$app"
    cp "$fixture/"*.truss "$fixture/package.lock" "$app/"
    if [ "$role" = regions-overlimit ]; then
        # x86 translation can abort while reserving space for the native
        # ENOMEM case. Exercise the checked extent rejection instead.
        sed 's/9223372036854775807/18446744073709551615/' "$fixture/main.truss" > "$app/main.truss"
        if cmp -s "$fixture/main.truss" "$app/main.truss"; then
            printf '%s\n' 'expected the native failed-growth request in the Memory fixture' >&2
            exit 1
        fi
    fi
    case "$role" in
        indirect|mutable-loan|positioned-io) cp -R "$fixture/packages" "$app/" ;;
        exit|stdio|argv|wide-arguments|bitwise|compact-records|owned-storage|record-storage|inline-record-array|large-frame|typed-sequence|signed-integer|checked-integer|descriptor-path|image-identity) ;;
        *) TRUSS_LIBRARY_ROOT="$source/../../../.." "$bootstrap" fetch --offline --locked --target "$target" "$app" ;;
    esac
    "$bootstrap" check --locked --offline --target "$target" "$app"
    "$bootstrap" build --locked --offline --target "$target" "$app"
    "$bootstrap" check --locked --offline --replay-only --target "$target" "$app"
    "$bootstrap" build --locked --offline --replay-only --target "$target" "$app"
    "$bootstrap" verify --target "$target" "$app" --image "$app/build/$target/$executable"
    cp "$app/build/$target/$executable" "$work/amd64-$role"
done

cp "$source/descriptor-path/run.sh" "$work/descriptor-path-run.sh"

docker --context "$context" run --rm --pull never --network none --platform "$platform" \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        runner=$(uname -m)
        printf "runner architecture %s\n" "$runner"
        test "$runner" = "$3"
        result=0
        /fixture/amd64-exit || result=$?
        test "$result" = 42
        printf "amd64 source exit 42\n"

        result=0
        /fixture/amd64-indirect > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 indirect 9-, 13-, and 15-word records, nested calls, and exact byte carrier pass\n"

        result=0
        /fixture/amd64-wide-arguments > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 eight 15-word arguments and nested indirect result pass\n"

        result=0
        /fixture/amd64-mutable-loan > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 mutable wide record loan, bounded field and unaffected owner pass\n"

        result=0
        /fixture/amd64-bitwise > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 unsigned bitwise operations, wrapping left shifts, and zero fill pass\n"

        result=0
        /fixture/amd64-compact-records > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 compact record calls, nested projections, and bounded field writes pass\n"

        result=0
        /fixture/amd64-owned-aggregates > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 compact and indirect owner payload moves and exact releases pass\n"

        result=0
        /fixture/amd64-owned-storage > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 integer storage capacity, initialized prefixes, transfers and release pass\n"

        result=0
        /fixture/amd64-record-storage > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 flat record storage, exact transfer stride, retained payload and release pass\n"

        result=0
        /fixture/amd64-typed-sequence > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 typed sequence loads, stores, counts and subviews pass\n"

        result=0
        /fixture/amd64-inline-record-array > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 inline record arrays, typed initialization and checked loans pass\n"

        result=0
        /fixture/amd64-large-frame > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 large stack frame, page probes and borrowed temporaries pass\n"

        result=0
        /fixture/amd64-signed-integer > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 signed casts, Euclidean division, shifts, and wrapping arithmetic pass\n"

        result=0
        /fixture/amd64-checked-integer > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 checked integer outcomes and error discriminants pass\n"

        printf "A\000BC99" > /tmp/input
        printf "A\000BC" > /tmp/expected
        printf "!" > /tmp/expected-error
        result=0
        /fixture/amd64-stdio < /tmp/input > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        cmp /tmp/expected /tmp/output
        cmp /tmp/expected-error /tmp/error
        printf "amd64 counted four-byte prefix and stderr pass\n"

        printf "xy" > /tmp/input
        result=0
        /fixture/amd64-stdio < /tmp/input > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        cmp /tmp/input /tmp/output
        cmp /tmp/expected-error /tmp/error
        printf "amd64 counted short read pass\n"

        result=0
        /fixture/amd64-stdio < /dev/null > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 EOF pass\n"

        result=0
        /fixture/amd64-stdio 0>/tmp/write-only > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 2
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 write-only stdin error pass\n"

        printf "A\000BC99" > /tmp/input
        result=0
        /fixture/amd64-bytes < /tmp/input > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        cmp /tmp/expected /tmp/output
        cmp /tmp/expected-error /tmp/error
        printf "amd64 inline Bytes copy, matching prefix, and found tag pass\n"

        printf "xy" > /tmp/input
        result=0
        /fixture/amd64-bytes < /tmp/input > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        cmp /tmp/input /tmp/output
        test ! -s /tmp/error
        printf "amd64 inline Bytes short copy and absent tag pass\n"

        result=0
        /fixture/amd64-bytes < /dev/null > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 inline Bytes empty copy pass\n"

        result=0
        /fixture/amd64-bytes 0>/tmp/write-only > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 2
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 inline Bytes write-only stdin error pass\n"

        result=0
        "/fixture/amd64-$1" > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 Linux Memory empty, failed, and successful growth and release pass (%s)\n" "$2"

        mkdir /tmp/regular
        cd /tmp/regular
        printf "\013\026\041\054\067\102" > data.bin
        : > empty
        mkdir dir
        ln -s data.bin link
        result=0
        /fixture/amd64-regular > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 RegularFiles complete, limit, EOF, and path rejection pass\n"

        mkdir /tmp/write
        cd /tmp/write
        result=0
        /fixture/amd64-file-publication > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        test "$(cat publication/result)" = y
        test "$(stat -c %a publication/result)" = 755
        test "$(cat publication/data)" = d
        test "$(stat -c %a publication/data)" = 644
        test "$(cat publication/.truss-tmp-00)" = z
        test "$(stat -c %a publication/.truss-tmp-00)" = 600
        test "$(cat publication/.truss-tmp-01)" = p
        test "$(stat -c %a publication/.truss-tmp-01)" = 600
        test ! -e publication/.truss-tmp-02 && test ! -e publication/_truss-tmp-00
        printf "amd64 FilePublication exclusive create, replacement, exact modes, and cleanup pass\n"

        printf "\013\026\041\054\067\102" > positioned.bin
        result=0
        /fixture/amd64-positioned-io > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "\013\026\041ef" > expected
        cmp expected positioned.bin
        printf "amd64 positioned I/O sparse write, errno, sync, truncation, and exact bytes pass\n"

        mkdir /tmp/files
        cd /tmp/files
        result=0
        /fixture/amd64-files > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output && test ! -s /tmp/error
        test "$(cat files-fixture/result)" = sou
        test "$(stat -c %a files-fixture/result)" = 755
        test ! -e files-fixture/stage-000000 && test ! -e files-fixture/stage-000001
        printf "amd64 Files opaque owner lifecycle, directory records, and exact output pass\n"

        result=0
        /fixture/amd64-argv robot "" > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/output
        printf A > /tmp/expected-error
        cmp /tmp/expected-error /tmp/error
        result=0
        /fixture/amd64-argv robot > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 1
        test ! -s /tmp/output && test ! -s /tmp/error
        printf "amd64 initial argc, argv, truncation, and bounded copy pass\n"

        printf "input\n" > /tmp/input
        result=0
        TRUSS_LINUX_RUN_TOKEN=inherited /fixture/amd64-process-run \
            < /tmp/input > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        printf out > /tmp/expected
        printf err > /tmp/expected-error
        cmp /tmp/expected /tmp/output
        cmp /tmp/expected-error /tmp/error
        printf "amd64 Process launch, inherited streams and environment, and child status pass\n"

        result=0
        /fixture/amd64-image-identity > /tmp/output 2>/tmp/error || result=$?
        test "$result" = 42
        test ! -s /tmp/error
        tail -c 16 /fixture/amd64-image-identity > /tmp/expected
        cmp /tmp/expected /tmp/output
        printf "amd64 image identity and bounded destination pass\n"

        sh /fixture/descriptor-path-run.sh /fixture/amd64-descriptor-path
    ' sh "$region_role" "$region_scope" "$runner_arch"

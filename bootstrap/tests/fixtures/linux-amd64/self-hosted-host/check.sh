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
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
fixtures=$(CDPATH= cd -- "$source/../.." && pwd -P)
checkout=$(CDPATH= cd -- "$fixtures/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-host-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

target=x86_64-unknown-linux-gnu
qualify() (
    stage=$1
    role=$2
    executable=$3
    selected_target=$4
    package=$work/$stage-$role
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    env PATH=/nonexistent "$compiler" check --offline --locked --target "$selected_target" "$package"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$selected_target" "$package"
    output=$package/build/$selected_target/$executable
    cp "$output" "$work/$stage-$role-image"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$selected_target" "$package"
    env PATH=/nonexistent "$compiler" build --offline --locked --replay-only --target "$selected_target" "$package"
    cmp "$output" "$work/$stage-$role-image"
    if [ "$stage" = c0 ]; then
        "$bootstrap" verify --target "$selected_target" "$package" --image "$output"
    fi
    printf '%s %s fresh and replay outputs agree\n' "$stage" "$role"
)
for role in stdio argv map regions regions-overlimit descriptor-path image-identity process-run positioned-io file-publication files; do
    fixture=$fixtures/linux-$role
    executable=linux-$role
    case "$role" in
        stdio|descriptor-path) fixture=$fixtures/linux-amd64/$role; executable=amd64-$role ;;
        map) fixture=$source/map; executable=amd64-map-pair ;;
        regions-overlimit) fixture=$fixtures/linux-regions; executable=linux-regions ;;
    esac
    for stage in c0 c2; do
        package=$work/$stage-$role
        mkdir "$package"
        cp "$fixture/"*.truss "$fixture/package.lock" "$package/"
        case "$role" in
            regions-overlimit)
                # Keep the checked failed-grow case under x86 translation.
                sed 's/9223372036854775807/18446744073709551615/' "$fixture/main.truss" > "$package/main.truss"
                if cmp -s "$package/main.truss" "$fixture/main.truss"; then
                    printf '%s\n' 'expected the native failed-growth request' >&2
                    exit 1
                fi
                ;;
            positioned-io) cp -R "$fixture/packages" "$package/" ;;
        esac
        case "$role" in
            regions|regions-overlimit|process-run|file-publication|files)
                TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$package" ;;
        esac
        qualify "$stage" "$role" "$executable" "$target"
    done
    case "$role" in
        stdio) suffix=41 ;;
        argv) suffix=70 ;;
        map|regions|regions-overlimit) suffix=77 ;;
        process-run) suffix=455 ;;
        *) continue ;;
    esac
    tail -c "$suffix" "$work/c0-$role-image" > "$work/c0-thunks"
    tail -c "$suffix" "$work/c2-$role-image" > "$work/c2-thunks"
    cmp "$work/c0-thunks" "$work/c2-thunks"
    printf '%s selected host bytes match the independent C0 image\n' "$role"
done

frame=$source/multipage-frame
for stage in c0 c2; do
    case "$stage" in
        c0) frame_target=aarch64-unknown-linux-gnu ;;
        c2) frame_target=$target ;;
    esac
    package=$work/$stage-multipage-frame
    mkdir "$package"
    cp "$frame/"*.truss "$frame/package.lock" "$package/"
    qualify "$stage" multipage-frame amd64-multipage-frame "$frame_target"
done

# The identity thunk and the final image digest have different evidence.
for stage in c0 c2; do
    candidate=$work/$stage-image-identity-image
    tail -c 56 "$candidate" | head -c 40 > "$work/$stage-identity-thunk"
    extent=$(wc -c < "$candidate")
    head -c "$((extent - 16))" "$candidate" > "$work/digest-input"
    if command -v sha256sum > /dev/null; then
        expected=$(sha256sum "$work/digest-input" | cut -c 1-32)
    else
        expected=$(shasum -a 256 "$work/digest-input" | cut -c 1-32)
    fi
    actual=$(tail -c 16 "$candidate" | od -An -tx1 | tr -d '[:space:]')
    test "$actual" = "$expected"
done
cmp "$work/c0-identity-thunk" "$work/c2-identity-thunk"

rejected=$work/ambiguous
mkdir "$rejected"
cp "$source/ambiguous-descriptor/"*.truss "$source/ambiguous-descriptor/package.lock" "$rejected/"
for action in check build; do
    status=0
    env PATH=/nonexistent "$self_hosted" "$action" --offline --locked --target "$target" "$rejected" \
        > "$work/rejected-out" 2> "$work/rejected-error" || status=$?
    test "$status" = 5
    test ! -s "$work/rejected-out"
    grep -Fq 'unsupported checked core operation or ABI' "$work/rejected-error"
    test ! -e "$rejected/build"
done
printf '%s\n' 'ambiguous descriptor rejected before publishing an image'

if [ -z "$image" ]; then exit 0; fi
cp "$fixtures/linux-amd64/descriptor-path/run.sh" "$work/descriptor-run.sh"
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
docker --context "$context" run --rm --pull never --network none \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
    runner=$(uname -m)
    printf "runner architecture %s\n" "$runner"
    for stage in c0 c2; do
        exit42() {
            result=0
            "$@" > /tmp/out 2>/tmp/err || result=$?
            test "$result" = 42
        }
        printf "A\000BC99" > /tmp/input
        printf "A\000BC" > /tmp/expected
        printf "!" > /tmp/expected-error
        exit42 "/fixture/$stage-stdio-image" < /tmp/input
        cmp /tmp/out /tmp/expected
        cmp /tmp/err /tmp/expected-error
        exit42 "/fixture/$stage-stdio-image" < /dev/null
        test ! -s /tmp/out && test ! -s /tmp/err
        exit42 "/fixture/$stage-argv-image" robot ""
        printf A > /tmp/expected-error
        test ! -s /tmp/out
        cmp /tmp/err /tmp/expected-error
        printf "%s counted stdio and argv exact bytes\n" "$stage"

        regions=/fixture/$stage-regions-image
        if [ "$runner" != x86_64 ]; then regions=/fixture/$stage-regions-overlimit-image; fi
        for candidate in "/fixture/$stage-map-image" "$regions"; do
            exit42 "$candidate"
            test ! -s /tmp/out && test ! -s /tmp/err
        done
        printf "%s direct and bound Memory lifecycle\n" "$stage"
        if [ "$stage" = c2 ] || [ "$runner" = aarch64 ]; then
            exit42 "/fixture/$stage-multipage-frame-image"
            test ! -s /tmp/out && test ! -s /tmp/err
            printf "%s 3,428,440-byte stack array initialized and indexed\n" "$stage"
        fi
        sh /fixture/descriptor-run.sh "/fixture/$stage-descriptor-path-image"
        identity="/fixture/$stage-image-identity-image"
        exit42 "$identity"
        test ! -s /tmp/err
        tail -c 16 "$identity" > /tmp/expected
        cmp /tmp/out /tmp/expected
        printf "%s image identity matches the linked footer\n" "$stage"

        printf "input\n" > /tmp/input
        TRUSS_LINUX_RUN_TOKEN=inherited exit42 "/fixture/$stage-process-run-image" < /tmp/input
        printf out > /tmp/expected
        printf err > /tmp/expected-error
        cmp /tmp/out /tmp/expected
        cmp /tmp/err /tmp/expected-error
        printf "%s child process inherited streams and environment\n" "$stage"

        directory=/tmp/$stage-files
        mkdir "$directory"
        cd "$directory"
        printf "\013\026\041\054\067\102" > positioned.bin
        exit42 "/fixture/$stage-positioned-io-image"
        test ! -s /tmp/out && test ! -s /tmp/err
        printf "\013\026\041ef" > /tmp/expected
        cmp /tmp/expected positioned.bin
        exit42 "/fixture/$stage-file-publication-image"
        test ! -s /tmp/out && test ! -s /tmp/err
        test "$(cat publication/result)" = y
        test "$(stat -c %a publication/result)" = 755
        test "$(cat publication/data)" = d
        test "$(stat -c %a publication/data)" = 644
        exit42 "/fixture/$stage-files-image"
        test ! -s /tmp/out && test ! -s /tmp/err
        test "$(cat files-fixture/result)" = sou
        test "$(stat -c %a files-fixture/result)" = 755
        printf "%s positioned I/O, file publication, and owned Files lifecycle\n" "$stage"
    done
'

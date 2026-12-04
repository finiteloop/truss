#!/bin/sh
set -eu

if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    printf '%s\n' 'Usage: check.sh C0 C2 darwin' '       check.sh C0 C2 linux LOCAL_ARM64_IMAGE_ID' >&2
    exit 2
fi
c0=$(command -v "$1")
c2=$(command -v "$2")
platform=$3
image=${4:-}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-unix-socket.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/images"

case "$platform" in
    darwin)
        test -z "$image"
        target=aarch64-apple-darwin
        profile=loopback
        xcrun clang -arch arm64 -Wall -Wextra -Werror -fsyntax-only "$here/test-fixtures/abi.c"
        ;;
    linux)
        case "$image" in sha256:*) ;; *) exit 2 ;; esac
        target=aarch64-unknown-linux-gnu
        profile=linux-loopback
        ;;
    *) exit 2 ;;
esac

build_fixture() (
    compiler=$1
    stage=$2
    profile=$3
    body=$4
    role=$5
    app="$work/$stage/$role"
    mkdir -p "$app"
    cp "$here/tests/$body/main.truss" "$here/tests/$profile/package.truss" "$here/tests/$profile/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$c0" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app" -o "$work/images/$stage-$role"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
)

check_listener_move() (
    compiler=$1
    stage=$2
    app="$work/$stage/reject-moved-listener"
    mkdir -p "$app"
    cp "$here/tests/reject-moved-listener/"*.truss "$here/tests/reject-moved-listener/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$c0" fetch --offline --locked --target aarch64-apple-darwin "$app"
    if env PATH=/nonexistent "$compiler" check --offline --locked --diagnostic-format=json "$app" > "$app/result" 2>&1; then
        printf '%s accepted a second use of the moved listener\n' "$stage" >&2
        exit 1
    fi
    case "$stage" in
        c0) grep -F 'local 0 may be uninitialized' "$app/result" ;;
        c2) grep -F 'value or field may be uninitialized after a move' "$app/result" ;;
    esac
)

for stage in c0 c2; do
    case "$stage" in c0) compiler=$c0 ;; c2) compiler=$c2 ;; esac
    build_fixture "$compiler" "$stage" "$profile" loopback loopback
    case "$platform" in
        darwin)
            build_fixture "$compiler" "$stage" reactor reactor reactor
            check_listener_move "$compiler" "$stage"
            ;;
        linux) build_fixture "$compiler" "$stage" linux-reactor reactor reactor ;;
    esac
done

if [ "$platform" = darwin ]; then
    for stage in c0 c2; do
        "$work/images/$stage-loopback"
        "$work/images/$stage-reactor"
        printf '%s Darwin pathname stream and readiness loopback passed\n' "$stage"
    done
    "$c0" verify --host "$work/c2/loopback" --image "$work/images/c2-loopback" > "$work/linked.log"
    grep -F 'assumption darwin.libSystem.bind.unix-path-address.v1' "$work/linked.log"
    grep -F 'assumption darwin.libSystem.connect.unix-path-address.v1' "$work/linked.log"
    grep -E 'site (create_listener|create_connection) __text\+0x[0-9a-f]+ (bind_unix|connect_unix)' "$work/linked.log"

    # The scoped report identifies each BL. Its extent check starts three words earlier.
    text_offset=$(xcrun otool -l "$work/images/c2-loopback" |
        awk '$1=="sectname" && $2=="__text" { text=1 } text && $1=="offset" { print $2; exit }')
    for binding in bind_unix connect_unix; do
        site=$(awk -v binding="$binding" '$1=="site" && $4==binding { sub(/__text\+/, "", $3); print $3 }' "$work/linked.log")
        guard=$((text_offset + site - 12))
        actual=$(od -An -t x4 -j "$guard" -N 4 "$work/images/c2-loopback" | tr -d '[:space:]')
        [ "$actual" = f101a85f ]
    done
    printf '%s\n' 'Checked both 106-byte Darwin sockaddr windows'
    "$c0" verify --host "$work/c2/reactor" --image "$work/images/c2-reactor" > "$work/reactor-linked.log"
    grep -E 'site reactor_wait .* darwin_poll_batch$' "$work/reactor-linked.log"
    grep -F 'assumption darwin.libSystem.darwin_poll_batch.v1' "$work/reactor-linked.log"
else
    "$c0" verify --target "$target" "$work/c0/loopback" --image "$work/images/c0-loopback" > "$work/linked.log"
    grep -F 'checked Unix stream socket link and thunk' "$work/linked.log"
    for stage in c0 c2; do
        tail -c 28 "$work/images/$stage-loopback" > "$work/$stage.thunk"
    done
    cmp "$work/c0.thunk" "$work/c2.thunk"
    printf '%s\n' 'Matched seven AF_UNIX stream-create thunk instructions in C0 and C2'
    size=$(wc -c < "$work/images/c0-loopback")
    cp "$work/images/c0-loopback" "$work/changed"
    printf '\100\000\200\122' | dd of="$work/changed" bs=1 seek="$((size - 28))" conv=notrunc 2>/dev/null
    if "$c0" verify --target "$target" "$work/c0/loopback" --image "$work/changed" > "$work/rejected.log" 2>&1; then
        printf 'an altered Linux socket family unexpectedly verified\n' >&2
        exit 1
    fi
    grep -F 'ELF Unix stream socket thunk changed' "$work/rejected.log"
    "$c0" verify --target "$target" "$work/c0/reactor" --image "$work/images/c0-reactor" > "$work/reactor-linked.log"
    grep -F 'checked bounded poll batch link and thunk' "$work/reactor-linked.log"

    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work/images,target=/fixture,readonly" \
        --mount "type=bind,source=$here/test-fixtures/abi.c,target=/abi.c,readonly" "$image" sh -ceu '
            test "$(uname -m)" = aarch64
            cc -std=c11 -Wall -Wextra -Werror -fsyntax-only /abi.c
            for stage in c0 c2; do
                timeout 12 "/fixture/$stage-loopback"
                timeout 12 "/fixture/$stage-reactor"
                printf "%s Linux pathname stream and readiness loopback passed\n" "$stage"
            done
        '
fi

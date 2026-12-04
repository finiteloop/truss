#!/bin/sh
set -eu

if [ "$#" -ne 2 ] && [ "$#" -ne 4 ]; then
    printf '%s\n' 'usage: sh check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [APPROVED_SQLITE_LIBRARIES LOCAL_ARM64_IMAGE_ID]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
assets=${3:-}
image=${4:-}
case "$image" in ''|sha256:*) ;; *) exit 2 ;; esac

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sqlite-csv.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

stage_sources() {
    cp "$here/main.truss" "$here/csv_input.truss" "$here/csv_output.truss" \
        "$checkout/library/database/sql/tests/driver/expect.truss" "$1/"
}

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/darwin-$stage"
    result="$work/run-$stage"
    mkdir "$app" "$result"
    stage_sources "$app"
    cp "$here/package.truss" "$here/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only "$app"
    (
        cd "$result"
        "$app/build/aarch64-apple-darwin/sqlite-csv-roundtrip"
        test -s csv-records.sqlite
    )
    printf '%s ARM64 Darwin passed CSV import, rollback, reopen, and export\n' "$stage"
done

if [ -n "$image" ]; then
    target=aarch64-unknown-linux-gnu
    app="$work/linux"
    bundle="$work/bundle"
    mkdir "$app" "$bundle"
    stage_sources "$app"
    cp "$here/package.truss" "$here/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    cp "$here/linux/package.linux-native.lock" "$bundle/"
    for name in libsqlite3.so.0 libm.so.6 libc.so.6 ld-linux-aarch64.so.1; do
        test -f "$assets/$name" && test ! -L "$assets/$name"
        cp "$assets/$name" "$bundle/"
    done
    env PATH=/nonexistent "$bootstrap" build-native --linux-sqlite-shared "$app" "$bundle" c0-roundtrip
    env PATH=/nonexistent "$self_hosted" linux-sqlite-shared-candidate "$app" "$work/c2-candidate"
    test ! -x "$work/c2-candidate"
    cp "$work/c2-candidate" "$bundle/c2-roundtrip"
    chmod 755 "$bundle/c2-roundtrip"
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --network none --pull never --platform linux/arm64 \
        --mount "type=bind,source=$bundle,target=/fixture,readonly" "$image" sh -ceu '
            test "$(uname -m)" = aarch64
            for stage in c0 c2; do
                mkdir "/tmp/run-$stage"
                cd "/tmp/run-$stage"
                timeout 20 env -i /fixture/ld-linux-aarch64.so.1 --inhibit-cache --library-path /fixture "/fixture/$stage-roundtrip"
                test -s csv-records.sqlite
                printf "%s ARM64 Linux passed CSV import, rollback, reopen, and export\n" "$stage"
            done
        '
fi

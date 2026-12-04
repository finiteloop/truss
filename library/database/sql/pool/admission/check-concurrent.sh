#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-concurrent.sh BOOTSTRAP SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=$3
case "$image" in sha256:*) ;; *) exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sql-admission.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
source="$here/tests/concurrent"

build_profile() {
    profile=$1
    target=$2
    profile_source="$source/$profile"
    if [ "$profile" = darwin-script ]; then profile_source="$source"; fi
    for stage in c0 c2; do
        case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
        app="$work/$profile-$stage"
        mkdir "$app"
        cp "$source/"*.truss "$profile_source/package.truss" "$profile_source/package.lock" "$app/"
        TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
        env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
        cp "$app/build/$target/sql-admission-concurrent" "$work/$profile-$stage-image"
    done
}

for profile in darwin-script darwin-sqlite; do
    build_profile "$profile" aarch64-apple-darwin
    env PATH=/nonexistent "$bootstrap" verify --host "$work/$profile-c2" \
        --image "$work/$profile-c2-image" > "$work/$profile-audit"
    grep -Fq 'assumption darwin.libSystem.pipe.owned-descriptor-pair.v1' "$work/$profile-audit"
    grep -Fq 'assumption darwin.libSystem.waitpid.v1' "$work/$profile-audit"
    if [ "$profile" = darwin-sqlite ]; then
        grep -Fq 'assumption darwin.libsqlite3.sqlite3_open_v2.memory-database.v1' "$work/$profile-audit"
    fi
    for stage in c0 c2; do
        env -i "$work/$profile-$stage-image"
        printf '%s %s passed concurrent admission and retirement\n' "$profile" "$stage"
    done
done

build_profile linux-script aarch64-unknown-linux-gnu
env PATH=/nonexistent "$bootstrap" verify "$work/linux-script-c0" --target aarch64-unknown-linux-gnu     --image "$work/linux-script-c0-image" > "$work/linux-audit"
grep -Fq 'checked nonblocking pipe link and thunks' "$work/linux-audit"
grep -Fq 'checked process worker links and thunks' "$work/linux-audit"
docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
        test "$(uname -m)" = aarch64
        for stage in c0 c2; do
            timeout 15 env -i "/fixture/linux-script-$stage-image"
            printf "linux-script %s passed concurrent admission and retirement\n" "$stage"
        done
    '

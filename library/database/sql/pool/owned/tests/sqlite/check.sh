#!/bin/sh
set -eu

if [ "$#" -ne 2 ] && [ "$#" -ne 4 ]; then
    printf 'usage: sh check.sh BOOTSTRAP SELF_HOSTED [APPROVED_SQLITE_LIBRARIES LOCAL_ARM64_IMAGE_ID]\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
assets=${3:-}
image=${4:-}
case "$image" in ''|sha256:*) ;; *) exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
pool=$(CDPATH= cd -- "$here/../.." && pwd -P)
checkout=$(CDPATH= cd -- "$pool/../../../../.." && pwd -P)
work=$(mktemp -d "/tmp/truss-opaque-sqlite-pool.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

release="$pool/sqlite"
cmp "$release/macos/inline_owned_pool.truss" "$release/linux/inline_owned_pool.truss"

stage_consumer() {
    source="$here/$1"
    app=$2
    mkdir "$app"
    cp "$source/darwin/main.truss" "$source/$platform/package.truss" "$source/$platform/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
}

stage_case() {
    platform=$1
    provider="$work/provider-$platform"
    caller="$work/caller-$platform"
    dispatch="$work/dispatch-$platform"
    parameters="$work/parameters-$platform"
    rows="$work/rows-$platform"
    case "$platform" in
        darwin) target=aarch64-apple-darwin; variant=macos ;;
        linux) target=aarch64-unknown-linux-gnu; variant=linux ;;
    esac
    published="$release/$variant"
    implementation="$provider/$variant"
    mkdir -p "$implementation"
    cp "$release/package.truss" "$release/package.lock" "$provider/"
    cp "$published/inline_owned_pool.truss" "$published/package.truss" "$published/package.proof" "$implementation/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$provider"
    stage_consumer caller "$caller"
    stage_consumer dispatch "$dispatch"
    stage_consumer parameters "$parameters"
    stage_consumer rows "$rows"

    for compiler in "$bootstrap" "$self_hosted"; do
        env PATH=/nonexistent "$compiler" proof check "$provider" --target "$target"
        rm "$implementation/package.proof"
        env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target"
        cmp "$published/package.proof" "$implementation/package.proof"
    done
}

reject_provider() {
    if env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target" > "$work/reject.log" 2>&1; then
        printf '%s accepted %s\n' "$stage" "$1" >&2
        exit 1
    fi
    grep -Eq 'could not prove an affine source obligation|package.proof does not support these declarations yet' \
        "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
    cmp "$published/package.proof" "$implementation/package.proof"
}

stage_case darwin
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    for suite in caller dispatch parameters rows; do
        env PATH=/nonexistent "$compiler" build --offline --locked --replay-only "$work/$suite-darwin" \
            -o "$work/$stage-darwin-$suite"
        "$work/$stage-darwin-$suite"
    done

    sed 's/D.transaction_active(owner)/D.autocommit(owner)/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    reject_provider 'the false autocommit claim'
    sed -e 's/SqlStepRow(owner) => {/SqlStepDone(owner) => {/' \
        -e 's/SqlStepDone(owner) => DispatchProgress/SqlStepRow(owner) => DispatchProgress/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    reject_provider 'a column read on a completed statement'
    sed '/    function bind_bytes(/,/    function retire_statement(/s/D.binding(owner)/D.row_ready(owner)/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    reject_provider 'a row-ready claim after parameter binding'
    sed 's/SqlStepNeedParameter(owner) => { D.close(owner); PoolRowsFailed }/SqlStepNeedParameter(owner) => PoolRowReady(Row { owner: owner })/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    reject_provider 'a row-ready claim from an unbound statement'
    sed 's/Sql.row_ready(row.owner)/Sql.complete(row.owner)/' \
        "$published/inline_owned_pool.truss" > "$implementation/inline_owned_pool.truss"
    reject_provider 'a delegated row projection with the wrong model'
    cp "$published/inline_owned_pool.truss" "$implementation/"

    cp "$here/rows/reject-stale-row.truss.in" "$rows/main.truss"
    env PATH=/nonexistent "$compiler" lock --offline "$rows"
    if env PATH=/nonexistent "$compiler" check --offline --locked "$rows" > "$work/reject.log" 2>&1; then
        printf '%s accepted a projection after resuming the row\n' "$stage" >&2
        exit 1
    fi
    grep -Fq 'may be uninitialized' "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
    cp "$here/rows/darwin/main.truss" "$here/rows/darwin/package.lock" "$rows/"

    sed 's/P.rollback(dirty)/P.give_back(dirty)/' "$here/caller/darwin/main.truss" > "$caller/main.truss"
    env PATH=/nonexistent "$compiler" lock --offline "$caller"
    if env PATH=/nonexistent "$compiler" check --offline --locked "$caller" > "$work/reject.log" 2>&1; then
        printf '%s accepted a dirty return\n' "$stage" >&2
        exit 1
    fi
    grep -Eq 'type mismatch|type does not match|expected Aggregate.*got Aggregate|requires Lease' \
        "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
    cp "$here/caller/darwin/main.truss" "$here/caller/darwin/package.lock" "$caller/"

    sed 's/P.execute(text_bound)/P.execute(statement)/' "$here/parameters/darwin/main.truss" > "$parameters/main.truss"
    env PATH=/nonexistent "$compiler" lock --offline "$parameters"
    if env PATH=/nonexistent "$compiler" check --offline --locked "$parameters" > "$work/reject.log" 2>&1; then
        printf '%s accepted reuse of a moved statement\n' "$stage" >&2
        exit 1
    fi
    grep -Fq 'may be uninitialized' "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
    cp "$here/parameters/darwin/main.truss" "$here/parameters/darwin/package.lock" "$parameters/"
    printf '%s Darwin opaque pool passed replay, rollback and reuse, two-slot dispatch, parameters, typed rows, and rejections\n' "$stage"
done

stage_case linux
if [ -n "$image" ]; then
    for suite in caller dispatch parameters rows; do
        bundle="$work/bundles/$suite"
        mkdir -p "$bundle"
        cp "$here/$suite/linux/package.linux-native.lock" "$bundle/"
        for artifact in libsqlite3.so.0 libm.so.6 libc.so.6 ld-linux-aarch64.so.1; do
            test -f "$assets/$artifact" && test ! -L "$assets/$artifact"
            cp "$assets/$artifact" "$bundle/"
        done
        app="$work/$suite-linux"
        env PATH=/nonexistent "$bootstrap" build-native --linux-sqlite-shared "$app" "$bundle" c0
        env PATH=/nonexistent "$self_hosted" linux-sqlite-shared-candidate "$app" "$work/$suite-c2"
        test ! -x "$work/$suite-c2"
        cp "$work/$suite-c2" "$bundle/c2"
        chmod 755 "$bundle/c2"
    done
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work/bundles,target=/fixture,readonly" "$image" sh -ceu '
            test "$(uname -m)" = aarch64
            for stage in c0 c2; do
                for suite in caller dispatch parameters rows; do
                    bundle="/fixture/$suite"
                    timeout 20 env -i "$bundle/ld-linux-aarch64.so.1" --inhibit-cache --library-path "$bundle" "$bundle/$stage"
                done
                printf "%s Linux opaque pool passed rollback and reuse, two-slot dispatch, parameters, and typed rows\n" "$stage"
            done
        '
fi

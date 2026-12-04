#!/bin/sh
set -eu

usage() {
    printf '%s\n' 'Usage: sh check.sh [--stage DIRECTORY] LINUX_TARGET BOOTSTRAP SELF_HOSTED' >&2
    exit 2
}

staged=
if [ "${1:-}" = --stage ]; then
    [ "$#" -ge 2 ] || usage
    staged=$2
    shift 2
fi
[ "$#" -eq 3 ] || usage
target=$1
case "$target" in
    aarch64-unknown-linux-gnu|x86_64-unknown-linux-gnu) ;;
    *) usage ;;
esac
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
fixtures=$(dirname -- "$here")
checkout=$(CDPATH= cd -- "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-linux-concurrency.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
images=${staged:-$work/images}
mkdir -p "$images"
export TRUSS_LIBRARY_ROOT=$checkout

for role in task parallel mutex reclaim pipeline; do
    app="$work/$role"
    mkdir "$app"
    name=$role
    case "$role" in
        task) cp "$fixtures/linux-task/main.truss" "$app/" ;;
        parallel) cp "$fixtures/parallel-join.truss" "$app/main.truss" ;;
        mutex) cp "$fixtures/mutex-transactions.truss" "$app/main.truss" ;;
        reclaim)
            cp "$fixtures/channel-ring/reclaim.truss" "$app/main.truss"
            sed -n '/^function drain_closed(/,/^}/p' "$fixtures/channel-ring/fifo-batch.truss" > "$app/drain.truss"
            ;;
        pipeline)
            name=parallel-pipeline
            pipeline="$checkout/programs/parallel-pipeline"
            cp "$pipeline/"*.truss "$pipeline/package.lock" "$app/"
            ;;
    esac
    if [ "$role" != pipeline ]; then
        printf 'package "%s" {}\n' "$name" > "$app/package.truss"
        "$bootstrap" lock --offline --target "$target" "$app"
    fi
    "$bootstrap" fetch --offline --locked --target "$target" "$app"
    image="$app/build/$target/$name"
    for stage in c0 c2; do
        compiler=$bootstrap
        if [ "$stage" = c2 ]; then compiler=$self_hosted; fi
        "$compiler" build --offline --locked --target "$target" "$app"
        cp -p "$image" "$images/$stage-$role"
        "$compiler" build --offline --locked --replay-only --target "$target" "$app"
        cmp "$image" "$images/$stage-$role"
        if [ "$stage" = c0 ]; then
            "$bootstrap" verify --target "$target" "$app" --image "$image"
        else
            "$bootstrap" verify --compiler "$compiler" --replay-only --target "$target" "$app" --image "$image"
        fi
    done
done
if [ -z "$staged" ]; then
    sh "$here/run.sh" "$images"
fi

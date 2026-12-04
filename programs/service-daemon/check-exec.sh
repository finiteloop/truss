#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check-exec.sh darwin TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED\n' >&2
    printf '       sh check-exec.sh linux TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID\n' >&2
    exit 2
}
[ "$#" -ge 3 ] || usage
platform=$1
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
case "$platform" in
    darwin)
        [ "$#" -eq 3 ] || usage
        target=aarch64-apple-darwin
        ;;
    linux)
        [ "$#" -eq 4 ] || usage
        target=aarch64-unknown-linux-gnu
        image=$4
        case "$image" in sha256:*) ;; *) usage ;; esac
        ;;
    *) usage ;;
esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-daemon-exec-$platform.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage-app"
    mkdir "$app"
    cp "$here/main.truss" "$here/replacement.truss" "$here/worker.truss" "$app/"
    cp -R "$here/exec" "$app/"
    cp "$here/package.truss" "$here/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    cp "$app/build/$target/service-daemon" "$work/$stage"
done

if [ "$platform" = darwin ]; then
    "$bootstrap" verify "$work/c2-app" --host --image "$work/c2" > "$work/linked.log"
    grep -Fq 'scope bounded explicit child argv/envp, private file actions and selected stdin/stdout destinations' "$work/linked.log"
    grep -Fq 'scope capacity, alignment and timeout projection for bounded Darwin poll batches' "$work/linked.log"
    mkdir "$work/cases"
    cd "$work/cases"
    sh "$here/linux/exec-native-cases.sh" "$work/c0" "$work/c2"
else
    "$bootstrap" verify "$work/c0-app" --target "$target" --image "$work/c0" > "$work/linked.log"
    grep -Fq 'checked exec stdio, bounded argv/envp tables, close-on-exec launch report and selected-child routes' "$work/linked.log"
    grep -Fq 'checked bounded poll batch link and thunk' "$work/linked.log"
    cp "$here/linux/exec-native-cases.sh" "$work/"
    docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work,target=/fixture,readonly" "$image" sh -ceu '
            test "$(uname -m)" = aarch64
            mkdir /work
            cd /work
            timeout 25 sh /fixture/exec-native-cases.sh /fixture/c0 /fixture/c2
        '
fi

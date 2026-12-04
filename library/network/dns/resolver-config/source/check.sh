#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check.sh darwin|linux|linux-amd64 BOOTSTRAP SELF_HOSTED [LOCAL_LINUX_IMAGE_ID]\n' >&2
    exit 2
}

[ "$#" -ge 3 ] || usage
platform=$1
case "$platform" in
    darwin)
        [ "$#" -eq 3 ] || usage
        target=aarch64-apple-darwin
        ;;
    linux|linux-amd64)
        [ "$#" -eq 4 ] || usage
        case "$4" in sha256:*) image=$4 ;; *) usage ;; esac
        if [ "$platform" = linux-amd64 ]; then
            target=x86_64-unknown-linux-gnu
        else
            target=aarch64-unknown-linux-gnu
        fi
        platform=linux
        ;;
    *) usage ;;
esac
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-resolver-config-source.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/fixture" "$work/fixture/input"

# The loaders share the snapshot policy. The kernel error conventions differ.
for source_platform in macos linux; do
    sed -E '/^    (external function host_errno|private function open_error_code)/,/^    private function select/ {
        /^    private function select/!d
    }' "$here/system/$source_platform/native_resolver_config_source.truss" > "$work/$source_platform-source"
done
cmp "$work/macos-source" "$work/linux-source"
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    suite="$work/$stage"
    for case_name in load reject-span; do
        source="$here/tests/$case_name"
        manifest="$source"
        if [ "$platform" = linux ]; then manifest="$source/linux"; fi
        app="$suite/tests/$case_name"
        mkdir -p "$app"
        cp "$source/main.truss" "$manifest/package.truss" "$manifest/package.lock" "$app/"
        TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
    done
    cp "$here/package.tests" "$suite/"
    app="$suite/tests/load"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    case "$stage" in
        c0)
            env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
            rejected="$suite/reject-span.log"
            if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
                --diagnostic-format=json "$suite/tests/reject-span" > "$rejected" 2>&1; then
                printf 'expected the forged result span to fail verification\n' >&2
                exit 1
            fi
            case $(cat "$rejected") in
                *'"code":"proof.assertion"'*) ;;
                *) cat "$rejected" >&2; exit 1 ;;
            esac
            ;;
        c2) env PATH=/nonexistent "$compiler" test --target "$target" "$suite" ;;
    esac
    cp "$app/build/$target/resolver-config-source-load" "$work/fixture/$stage"
done
case "$platform" in
    darwin) "$bootstrap" verify "$work/c2/tests/load" --host --image "$work/fixture/c2" ;;
    linux) "$bootstrap" verify --target "$target" "$work/c0/tests/load" --image "$work/fixture/c0" ;;
esac

input="$work/fixture/input"
printf '# resolver snapshot\r\nnameserver fe80::1%%7 # scoped\r\nnameserver 192.0.2.1\nsearch example.test\noptions ndots:3 edns0 trust-ad\n' > "$input/good.conf"
printf 'nameserver 192.0.2.1\nnameserver bad\n' > "$input/invalid-tail.conf"
printf 'nameserver 192.0.2.1\noptions timeout:0\n' > "$input/invalid-options.conf"
printf 'nameserver 192.0.2.1' > "$input/exact.conf"
printf '%257s' ' ' > "$input/overflow.conf"
touch "$input/empty.conf"
ln -s good.conf "$input/linked.conf"

if [ "$platform" = linux ]; then input=/fixture/input; fi
set -- "$input/good.conf" "$input/invalid-tail.conf" "$input/invalid-options.conf" "$input/overflow.conf" \
    "$input/missing.conf" "$input" "$input/linked.conf" "$input/empty.conf" "$input/exact.conf"
if [ "$platform" = darwin ]; then
    for stage in c0 c2; do
        "$work/fixture/$stage" "$@"
        printf '%s Darwin resolver configuration passed\n' "$stage"
    done
else
    context=${TRUSS_DOCKER_CONTEXT:-$(docker context show)}
    docker --context "$context" run --rm --pull never --network none \
        --mount "type=bind,source=$work/fixture,target=/fixture,readonly" "$image" \
        sh -ec 'for stage in c0 c2; do timeout 12 "/fixture/$stage" "$@"; printf "%s Linux resolver configuration passed\n" "$stage"; done' sh "$@"
fi

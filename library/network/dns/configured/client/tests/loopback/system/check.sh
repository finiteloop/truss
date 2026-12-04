#!/bin/sh
set -eu

usage() {
    printf 'usage: sh check.sh TARGET BOOTSTRAP SELF_HOSTED [LOCAL_LINUX_IMAGE_ID]\n' >&2
    exit 2
}

[ "$#" -ge 3 ] || usage
target=$1
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
variant=
case "$target" in
    aarch64-apple-darwin) [ "$#" -eq 3 ] || usage; platform=darwin ;;
    aarch64-unknown-linux-gnu|x86_64-unknown-linux-gnu)
        [ "$#" -eq 4 ] || usage
        case "$4" in sha256:*) image=$4 ;; *) usage ;; esac
        platform=linux
        variant=linux/
        ;;
    *) usage ;;
esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-dns-discovery.XXXXXX")
redirect=
cleanup() {
    [ -z "$redirect" ] || rm -rf "$redirect"
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

copy_app() {
    app=$1
    mkdir "$app"
    cp "$here/main.truss" "$here/network.truss" "$here/../support.truss" "$here/${variant}package.truss" "$here/${variant}package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
}

build_app() {
    app=$1
    compiler=$2
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$app"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$app"
}

redirect_app() {
    app=$1
    compiler=$2
    store="$app/packages/truss/network/dns"
    source_release="$store/resolver-config/source/system/1.0.0"
    client_release="$store/configured/client/system/1.0.0"
    source="$source_release/macos"

    # The deterministic fixture changes only the fixed resolver file literal.
    # The new receipts and dependency identities stay in this temporary store.
    for file in "$source/native_resolver_config_source.truss" "$app/main.truss"; do
        [ "$(grep -F -c '/etc/resolv.conf' "$file")" -eq 1 ]
        sed "s|/etc/resolv.conf|$redirect/resolv.conf|" "$file" > "$file.new"
        mv "$file.new" "$file"
    done
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$source_release"
    env PATH=/nonexistent "$compiler" proof update "$source_release"
    rm -r "$source_release/packages"

    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$client_release"
    selected="$client_release/packages/truss/network/dns/resolver-config/source/system/1.0.0/macos"
    cp "$source/native_resolver_config_source.truss" "$source/package.proof" "$selected/"
    "$compiler" lock --offline "$client_release"
    env PATH=/nonexistent "$compiler" proof update "$client_release"
    rm -r "$client_release/packages"
    "$compiler" lock --offline "$app"
}

if [ "$platform" = darwin ]; then redirect=$(mktemp -d /private/tmp/trussdns.XXXXXX); fi
mkdir "$work/images"
for stage in c0 c2; do
    case "$stage" in c0) compiler=$bootstrap ;; c2) compiler=$self_hosted ;; esac
    app="$work/$stage"
    copy_app "$app"
    build_app "$app" "$compiler"
    cp "$app/build/$target/dns-configured-system" "$work/images/$stage"

    reject="$work/$stage-reject"
    mkdir "$reject"
    cp "$here/reject-snapshot.truss.fixture" "$reject/main.truss"
    cp "$app/package.truss" "$app/package.lock" "$reject/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$reject"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" \
        --diagnostic-format=json "$reject" > "$reject/diagnostic" 2>&1; then
        printf 'expected forged snapshot extent to be rejected\n' >&2
        exit 1
    fi
    grep -q '"code":"proof.assertion"' "$reject/diagnostic"

    if [ "$platform" = darwin ]; then
        test_app="$work/$stage-redirected"
        copy_app "$test_app"
        redirect_app "$test_app" "$compiler"
        build_app "$test_app" "$compiler"
        cp "$test_app/build/$target/dns-configured-system" "$work/images/$stage-redirected"
    fi
    printf '%s resolver discovery passed source replay and rejection\n' "$stage"
done

if [ "$platform" = darwin ]; then
    "$bootstrap" verify --host "$work/c2" --image "$work/images/c2"
    printf 'nameserver 127.0.0.1\nsearch local.test\noptions ndots:1 timeout:1 attempts:1\n' > "$redirect/stub.conf"
    mkdir "$redirect/directory"
    mkfifo "$redirect/fifo"
    touch "$redirect/empty"
    printf '%4097s' x > "$redirect/oversized"
    printf 'nameserver 127.0.0.1\noptions timeout:0\n' > "$redirect/malformed"
    for stage in c0 c2; do
        if [ -f /etc/resolv.conf ]; then
            env -i "$work/images/$stage" s
            printf '%s Darwin actual resolver snapshot and expired request passed\n' "$stage"
        fi
        for binding in g:stub.conf m:absent d:directory f:fifo e:empty o:oversized b:malformed; do
            mode=${binding%:*}
            file=${binding#*:}
            ln -snf "$file" "$redirect/resolv.conf"
            env -i "$work/images/$stage-redirected" "$mode"
            printf '%s Darwin controlled resolver source %s passed\n' "$stage" "$file"
        done
    done
else
    "$bootstrap" verify --target "$target" "$work/c0" --image "$work/images/c0"
    context=${TRUSS_DOCKER_CONTEXT:-$(docker context show)}
    docker --context "$context" run --rm --pull never \
        --network none --user 0:0 \
        --mount "type=bind,source=$work/images,target=/fixture,readonly" "$image" sh -ceu '
            jail=/tmp/truss-discovery
            mkdir -p "$jail/etc" "$jail/run/systemd/resolve" "$jail/bin"
            sources="$jail/run/systemd/resolve"
            printf "nameserver 127.0.0.1\nsearch local.test\noptions ndots:1 timeout:1 attempts:1\n" > "$sources/stub-resolv.conf"
            mkdir "$sources/directory"
            mkfifo "$sources/fifo"
            touch "$sources/empty"
            printf "%4097s" x > "$sources/oversized"
            printf "nameserver 127.0.0.1\noptions timeout:0\n" > "$sources/malformed"
            for stage in c0 c2; do
                cp "/fixture/$stage" "$jail/bin/$stage"
                for binding in g:stub-resolv.conf m:absent d:directory f:fifo e:empty o:oversized b:malformed; do
                    mode=${binding%:*}
                    file=${binding#*:}
                    ln -snf "../run/systemd/resolve/$file" "$jail/etc/resolv.conf"
                    timeout 12 chroot "$jail" "/bin/$stage" "$mode"
                    printf "%s Linux system resolver source %s passed\n" "$stage" "$file"
                done
            done
        '
fi

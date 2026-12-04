#!/bin/sh
set -eu

if [ "$#" -ne 4 ]; then
    printf 'usage: sh %s BOOTSTRAP TARGET PACKAGE BUNDLE\n' "$0" >&2
    exit 2
fi
bootstrap=$1
target=$2
package=$3
bundle=$4
tests=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$tests/../../../../../.." && pwd -P)
prebuilt=${TRUSS_RUSTLS_NATIVE_DIR:-}
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-tls-fixture-native.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

digest() {
    shasum -a 256 "$1" | cut -d ' ' -f 1
}

awk -v target="$target" -f "$checkout/tools/project-target-lock.awk" "$package/package.lock" > "$work/package.lock"
package_lock_digest=$(digest "$work/package.lock")

case "$target" in
    aarch64-apple-darwin)
        if [ -z "$prebuilt" ]; then
            cargo rustc --offline --locked --release --target "$target" --target-dir "$work/cargo" \
                --manifest-path "$tests/../rustls/native/Cargo.toml" -- \
                -C link-arg=-Wl,-install_name,@loader_path/libtruss-tls-engine.dylib \
                -C link-arg=-Wl,-current_version,1.0.0 -C link-arg=-Wl,-compatibility_version,1.0.0 \
                -C link-arg=-Wl,-dead_strip_dylibs -C link-arg=-Wl,-fixup_chains
            source="$work/cargo/$target/release/libtruss_tls_engine.dylib"
        else
            source="$prebuilt/libtruss-tls-engine.dylib"
        fi
        name=libtruss-tls-engine.dylib
        mkdir "$work/prebuilt"
        cp "$source" "$work/prebuilt/$name"
        printf 'truss-native-tls-engine-lock-v1\ntarget %s\nbackend rustls\npackage-lock %s\n%s %s\n' \
            "$target" "$package_lock_digest" "$name" "$(digest "$work/prebuilt/$name")" \
            > "$work/prebuilt/package.native.lock"
        "$bootstrap" stage-native --rustls "$package" "$work/prebuilt" "$bundle"
        ;;
    aarch64-unknown-linux-gnu | x86_64-unknown-linux-gnu)
        if [ -z "$prebuilt" ]; then
            printf 'Set TRUSS_RUSTLS_NATIVE_DIR to the prepared %s engine and loader files.\n' "$target" >&2
            exit 2
        fi
        case "$target" in
            aarch64-unknown-linux-gnu) loader=ld-linux-aarch64.so.1 ;;
            x86_64-unknown-linux-gnu) loader=ld-linux-x86-64.so.2 ;;
        esac
        lock=package.linux-native.lock
        set -- libtruss_tls_engine.so.1 libgcc_s.so.1 libc.so.6 "$loader"
        for name do
            cp "$prebuilt/$name" "$work/$name"
        done
        {
            printf 'truss-linux-rustls-engine-lock-v1\ntarget %s\npackage-lock %s\n' \
                "$target" "$package_lock_digest"
            for name do
                printf 'artifact %s %s\n' "$name" "$(digest "$work/$name")"
            done
        } > "$work/$lock"
        mkdir "$bundle"
        for name do
            cp "$work/$name" "$bundle/$name"
        done
        cp "$work/$lock" "$bundle/$lock"
        ;;
    *)
        printf 'unsupported TLS fixture target %s\n' "$target" >&2
        exit 2
        ;;
esac

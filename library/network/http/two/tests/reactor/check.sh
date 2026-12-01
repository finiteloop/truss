#!/bin/sh
set -eu

usage() {
    printf '%s\n' 'Usage: check.sh BOOTSTRAP SELF_HOSTED darwin' \
        '       check.sh BOOTSTRAP SELF_HOSTED linux LOCAL_ARM64_BUILD_IMAGE_ID' >&2
    exit 2
}
[ "$#" -ge 3 ] && [ "$#" -le 4 ] || usage
c0=$(command -v "$1")
c2=$(command -v "$2")
target=$3
runner=${4:-}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../.." && pwd -P)
fixture="$checkout/library/network/tls-stream/tests/openssl"
stage_native="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-h2-reactor.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

app="$work/app"
bundle="$work/bundle"
mkdir "$app" "$work/go-peer"
cp "$here/"*.truss "$app/"
cp "$here/reactor-peer.py" "$here/test_h2.py" "$work/"
python=${TRUSS_TLS_TEST_PYTHON:-python3}
go=${TRUSS_H2_TEST_GO:-go}
case "$target" in
    darwin)
        [ "$#" -eq 3 ] || usage
        triple=aarch64-apple-darwin
        ;;
    linux)
        case "$runner" in sha256:*) ;; *) usage ;; esac
        triple=aarch64-unknown-linux-gnu
        ;;
    *) usage ;;
esac
if [ "$target" = darwin ] && ! "$python" -B -c 'import ssl, sys; sys.exit(not ssl.HAS_TLSv1_3)'; then
    printf '%s\n' 'Set TRUSS_TLS_TEST_PYTHON to a Python interpreter with TLS 1.3 support.' >&2
    exit 2
fi
env GOOS="$target" GOARCH=arm64 GOCACHE="${GOCACHE:-$work/go-cache}" \
    "$python" -B - "$work" "$go" <<'PEER'
from pathlib import Path
import sys

directory = Path(sys.argv[1])
sys.path.insert(0, str(directory))
from test_h2 import build_go_peer

build_go_peer(sys.argv[2], directory / "go-peer")
PEER
if [ "$target" = darwin ]; then
    cp "$here/package.truss" "$here/package.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$c0" fetch --offline --locked --target "$triple" "$app"
    env PATH=/nonexistent "$c0" check --offline --locked "$app"
    env PATH=/nonexistent "$c2" check --offline --locked "$app"
    sh "$stage_native" "$c0" "$triple" "$app" "$bundle"
    env PATH=/nonexistent "$c0" build-native "$app" "$bundle" c0
    env PATH=/nonexistent "$c0" build-native --compiler "$c2" "$app" "$bundle" c2
    mkdir "$work/certs"
    . "$fixture/fixture-certs.sh"
    create_fixture_certificates "${TRUSS_TLS_TEST_OPENSSL:-/opt/homebrew/opt/openssl@3/bin/openssl}" "$work/certs"
    for stage in c0 c2; do
        env PATH=/nonexistent "$c0" verify-native --bound --package "$app" "$bundle" "$stage"
        xcrun dyld_info -fixups "$bundle/$stage" > "$work/fixups"
        for symbol in open call close; do
            grep -F "libtruss-tls-engine/_truss_tls_engine_$symbol" "$work/fixups"
        done
        "$python" -B "$work/reactor-peer.py" "$work/certs" "$work/go-peer/h2-peer" "$bundle/$stage"
    done
    env PATH=/nonexistent "$c0" verify "$app" --host --image "$bundle/c2" > "$work/linked"
    for symbol in open call close; do
        grep -F "assumption darwin.libtruss-tls-engine.truss_tls_engine_$symbol.v1" "$work/linked"
    done

    reject_transition() {
        file=$1
        change=$2
        expected=$3
        sed "$change" "$here/$file" > "$app/$file"
        for compiler in "$c0" "$c2"; do
            if env PATH=/nonexistent "$compiler" check --offline --locked --diagnostic-format=json \
                "$app" > "$work/reject.log" 2>&1; then
                printf 'accepted an invalid HTTP/2 response transition in %s\n' "$file" >&2
                exit 1
            fi
            grep -F "\"code\":\"$expected\"" "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
        done
        cp "$here/$file" "$app/$file"
    }
    reject_transition response_turn.truss 's/peer\.send_credit = remaining/peer.send_credit = peer.send_credit/' \
        proof.postcondition
    reject_transition transport.truss 's/if peer\.sent == peer\.queued {/if peer.sent > 0 {/' \
        proof.call-precondition
    reject_transition response_turn.truss \
        's/A\.refill(committed, grant, extent, peer.sent, peer.queued, peer.closing)/A.refill(committed, grant, extent, 0, 0, peer.closing)/' \
        proof.assertion
    reject_transition response_turn.truss \
        's/if slot.reply >= REPLY_TAG_BASE { return ContinuePeer }/if slot.reply == 0 { return ContinuePeer }/' \
        proof.call-precondition
else
    cp "$here/linux/package.truss" "$here/linux/package.aarch64-unknown-linux-gnu.lock" "$app/"
    TRUSS_LIBRARY_ROOT="$checkout" "$c0" fetch --offline --locked --target "$triple" "$app"
    sh "$stage_native" "$c0" "$triple" "$app" "$bundle"
    env PATH=/nonexistent "$c0" build-native --linux-tls-engine --target "$triple" "$app" "$bundle" c0
    env PATH=/nonexistent "$c0" build-native --compiler "$c2" --linux-tls-engine --target "$triple" "$app" "$bundle" c2
    env PATH=/nonexistent "$c0" verify-native --linux-tls-engine --target "$triple" "$app" "$bundle" c0
    env PATH=/nonexistent "$c0" verify-native --compiler "$c2" \
        --linux-tls-engine --target "$triple" --replay-only "$app" "$bundle" c2
    context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
    docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$fixture,target=/source,readonly" \
        --mount "type=bind,source=$work,target=/work" "$runner" sh -ceu '
            mkdir /work/certs
            . /source/fixture-certs.sh
            create_fixture_certificates /usr/bin/openssl /work/certs
        '
    docker --context "$context" run --rm --pull never --network none --platform linux/arm64 \
        --mount "type=bind,source=$work,target=/work,readonly" "$runner" sh -ceu '
            bundle=/work/bundle
            for stage in c0 c2; do
                readelf --use-dynamic --relocs --dynamic --wide "$bundle/$stage" > /tmp/h2-elf
                grep -F "Shared library: [\$ORIGIN/libtruss_tls_engine.so.1]" /tmp/h2-elf
                for symbol in open call close; do
                    grep -E "R_AARCH64_GLOB_DAT.*truss_tls_engine_$symbol" /tmp/h2-elf
                done
                python3 -B /work/reactor-peer.py /work/certs /work/go-peer/h2-peer "$bundle/ld-linux-aarch64.so.1" --inhibit-cache \
                    --library-path "$bundle" "$bundle/$stage"
            done
        '
fi

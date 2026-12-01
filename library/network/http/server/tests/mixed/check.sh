#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: sh %s BOOTSTRAP SELF_HOSTED\n' "$0" >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../../.." && pwd -P)
fixture="$checkout/library/network/tls-stream/tests/openssl"
stage_native="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-http-mixed.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

app="$work/app"
bundle="$work/bundle"
mkdir "$app" "$work/certs"
cp "$here/"*.truss "$here/package.lock" "$app/"
export TRUSS_LIBRARY_ROOT="$checkout"
target=aarch64-apple-darwin
"$bootstrap" fetch --offline --locked --target "$target" "$app"
env PATH=/nonexistent "$bootstrap" check --offline --locked "$app"
env PATH=/nonexistent "$self_hosted" check --offline --locked "$app"
sh "$stage_native" "$bootstrap" "$target" "$app" "$bundle"
env PATH=/nonexistent "$bootstrap" build-native "$app" "$bundle" c0
env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" "$app" "$bundle" c2

go=${TRUSS_H2_TEST_GO:-go}
env GOTOOLCHAIN=local GO111MODULE=off GOCACHE="${GOCACHE:-$work/go-cache}" \
    "$go" build -o "$work/mixed-peer" "$here/peer.go"
. "$fixture/fixture-certs.sh"
create_fixture_certificates "${TRUSS_TLS_TEST_OPENSSL:-/opt/homebrew/opt/openssl@3/bin/openssl}" "$work/certs"
for stage in c0 c2; do
    "$bootstrap" verify-native --bound --package "$app" "$bundle" "$stage"
    "$work/mixed-peer" "$bundle/$stage" "$work/certs/server.pem" "$work/certs/server.key" "$work/certs/trusted.pem"
done

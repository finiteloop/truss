#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED" >&2
    exit 2
fi

bootstrap=$1
self_hosted=$2
package=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ -z "${TRUSS_LIBRARY_ROOT:-}" ]; then
    TRUSS_LIBRARY_ROOT=$(CDPATH= cd -- "$package/../../.." && pwd)
    export TRUSS_LIBRARY_ROOT
fi

scratch=$(mktemp -d "${TMPDIR:-/tmp}/truss-crc32-proof.XXXXXX")
trap 'rm -rf -- "$scratch"' 0
trap 'exit 1' 1 2 15
mkdir "$scratch/bootstrap"
fixture="$scratch/bootstrap"
cp "$package/tests/partition/"*.truss "$package/tests/partition/package.lock" "$fixture/"
"$bootstrap" fetch --locked --offline "$fixture"

cp -R "$fixture" "$scratch/self-hosted"
"$bootstrap" build --locked --offline "$fixture"
"$fixture/build/aarch64-apple-darwin/crc32-partition-tests"
"$bootstrap" check --locked --offline --replay-only "$fixture"
"$self_hosted" build --locked --offline "$scratch/self-hosted"
"$scratch/self-hosted/build/aarch64-apple-darwin/crc32-partition-tests"
"$self_hosted" check --locked --offline --replay-only "$scratch/self-hosted"

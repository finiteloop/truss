#!/bin/sh
set -eu

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    printf '%s\n' "Usage: check.sh HTTP_CLIENT [BUFFERED_CLIENT_FIXTURE]" >&2
    exit 2
fi

client=$1
shift
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-http-client-go.XXXXXX")
trap 'rm -rf "$work"' EXIT
python=${TRUSS_TLS_TEST_PYTHON:-python3}
go=${TRUSS_H2_TEST_GO:-go}

"$python" -B - "$checkout/library/network/tls/tests/check.py" "$work" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
run_path(sys.argv[1])["certificates"](Path(sys.argv[2]))
PY
env GOPROXY=off GOTOOLCHAIN=local GO111MODULE=off GOCACHE="${GOCACHE:-$work/go-cache}" \
    "$go" run "$here/peer.go" "$client" "$work" "$@"

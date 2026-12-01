"""Reject changes to the published provider's framing charge and storage writes."""

import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[4]
OFFLINE = {**os.environ, "PATH": "/nonexistent"}


def run(compiler, action, package, *options, check=True):
    return subprocess.run([compiler, action, package, *options], check=check,
                          timeout=90, capture_output=not check, env=OFFLINE)


def reject_provider_mutations(compiler, package):
    provider = package / "packages/truss/network/http/client/http-one/http-one-client/1.0.0/http_one_client.truss"
    source = provider.read_text()
    charge = "cursor.framing_left = cursor.framing_left - scanned.consumed"
    copy = "B.copy(&mutable storage[at..end], 0, input, 0, count);"
    mutations = (
        (charge, "cursor.framing_left = cursor.framing_left"),
        (copy, copy + "\n        if at > 0 { storage[at - 1] = 0 }"),
        (copy, copy + "\n        if end < storage.len { storage[end] = 0 }"),
    )
    for original, changed in mutations:
        assert source.count(original) == 1
        provider.write_text(source.replace(original, changed))
        run(compiler, "lock", package)
        result = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert result.returncode != 0 and b"budget" not in result.stderr, result.stderr
        assert any(code in result.stderr for code in (b'"code":"proof.postcondition"',
                                                      b'"code":"proof.unestablished"')), result.stderr


def check(compiler, bootstrap):
    with tempfile.TemporaryDirectory(prefix="truss-http-client-controls-") as scratch:
        root = Path(scratch)
        for filename in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / filename, root / filename)
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", root],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
        )
        lock = root / "package.lock"
        expected_lock = lock.read_bytes()
        run(compiler, "lock", root)
        assert lock.read_bytes() == expected_lock
        run(compiler, "build", root)
        run(compiler, "check", root, "--replay-only")
        reject_provider_mutations(compiler, root)
    print("HTTP client provider rejects omitted framing charges and writes outside the admitted slice")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    args = parser.parse_args()
    bootstrap = (args.bootstrap or args.compiler).resolve(strict=True)
    check(args.compiler.resolve(strict=True), bootstrap)

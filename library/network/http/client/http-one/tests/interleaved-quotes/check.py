#!/usr/bin/env python3
"""Check the bytewise quoted-value grammar in the shipping chunk parser."""

import argparse
from contextlib import nullcontext
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[5]
HELPERS = run_path(str(LIBRARY / "network/http/tests/resume/check.py"))
run = HELPERS["run"]
fetch_packages = HELPERS["fetch_packages"]
replace_once = HELPERS["replace_once"]
check_provider_mutation = HELPERS["check_provider_mutation"]
IMAGE = Path("build/aarch64-apple-darwin/http-interleaved-quote-proof")
PROVIDER = Path("packages/truss/network/http/http-one/1.0.0/http_one.truss")


def reject_one_byte_escape(compiler, package, bootstrap):
    provider = package / PROVIDER
    escape = "if end - at < 2 { return 0 }\n                at = at + 2"
    replacement = replace_once(provider.read_text(), escape, escape.replace("at + 2", "at + 1"))
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 4)


def reject_wrong_witness_advance(compiler, package):
    source = package / "main.truss"
    approved = source.read_text()
    try:
        source.write_text(replace_once(approved, "at = at + 2", "at = at + 1"))
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert rejected.returncode != 0 and b'"code":"proof.assertion"' in rejected.stderr, rejected
    finally:
        source.write_text(approved)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-chunk-interleaved-quotes-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        fetch_packages(bootstrap, package)
        lock = package / "package.lock"
        approved_lock = lock.read_bytes()
        for compiler in (bootstrap, self_hosted):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved_lock
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            reject_wrong_witness_advance(compiler, package)
            reject_one_byte_escape(compiler, package, bootstrap)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP interleaved quoted escapes retained the exact unread suffix across every tested cut")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

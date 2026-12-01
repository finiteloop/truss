#!/usr/bin/env python3
"""Check the exact post-payload CR and LF boundary of the published HTTP client."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-chunk-separator-proof")
PROVIDER = Path("packages/truss/network/http/client/http-one/http-one-client/1.0.0/http_one_client.truss")


def reject_bad_delimiter(compiler, package, bootstrap, proof_error):
    provider = package / PROVIDER
    replacement = replace_once(
        provider.read_text(),
        "if action == METADATA_PROGRESS {\n            cursor.framing_left = cursor.framing_left - 1",
        "if action == METADATA_PROGRESS or (action == METADATA_MALFORMED and byte == '!') {\n"
        "            cursor.framing_left = cursor.framing_left - 1",
    )
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, None, proof_error=proof_error)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-chunk-separator-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        fetch_packages(bootstrap, package)
        lock = package / "package.lock"
        approved_lock = lock.read_bytes()
        for compiler, proof_error in (
            (bootstrap, b"take_chunk_separator: could not prove an affine source obligation"),
            (self_hosted, b"could not derive a required package.proof witness\n  take_chunk_separator"),
        ):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved_lock
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            reject_bad_delimiter(compiler, package, bootstrap, proof_error)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP chunk separator preserved the first invalid byte and the remaining input")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

#!/usr/bin/env python3
"""Check chunk-size outcomes after the shipping data separator."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-chunk-size-proof")
MUTATIONS = (
    (
        "packages/truss/network/http/http-one/1.0.0/http_one.truss", "letter - 'a' + 10", "letter - 'a' + 9",
        2,
    ),
    (
        "packages/truss/network/http/client/http-one/http-one-client/1.0.0/http_one_client.truss",
        "phase: BODY_TRAILERS, length: 0, action: METADATA_PROGRESS",
        "phase: BODY_CHUNK, length: 0, action: METADATA_PROGRESS", 7,
    ),
)


def reject_mutation(compiler, package, bootstrap, mutation):
    filename, original, changed, exit_code = mutation
    provider = package / filename
    replacement = replace_once(provider.read_text(), original, changed)
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, exit_code)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-chunk-size-dispatch-"))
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
            for mutation in MUTATIONS:
                reject_mutation(compiler, package, bootstrap, mutation)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP chunk size dispatch accepted the expected lengths and preserved the unread suffix across every cut")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

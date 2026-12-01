#!/usr/bin/env python3
"""Check bare, unquoted and quoted routes in the published chunk extension parser."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-extension-routing-proof")
PROVIDER = Path("packages/truss/network/http/http-one/1.0.0/http_one.truss")


def reject_provider_routes(compiler, package, bootstrap):
    provider = package / PROVIDER
    approved = provider.read_text()
    changes = (
        ("return if required_value { 0 } else { name_end }", "return 0", 7),
        ("if value == value_end { 0 } else { value_end }", "if value == value_end { 0 } else { 0 }", 7),
        ("if input[value] == '\"' { return quoted_end(input, value, end) }",
         "if input[value] == ';' { return quoted_end(input, value, end) }", 8),
    )
    for before, after, exit_code in changes:
        replacement = replace_once(approved, before, after)
        check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, exit_code)


def reject_wrong_bare_witness(compiler, package):
    source = package / "main.truss"
    approved = source.read_text()
    try:
        source.write_text(replace_once(approved, "bare_parameter(true, name_end)",
                                      "bare_parameter(false, name_end)"))
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert rejected.returncode != 0 and b'"code":"proof.assertion"' in rejected.stderr, rejected
    finally:
        source.write_text(approved)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-chunk-extension-routing-"))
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
            reject_wrong_bare_witness(compiler, package)
            reject_provider_routes(compiler, package, bootstrap)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP chunk name and value routes retained the exact unread suffix across every tested cut")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

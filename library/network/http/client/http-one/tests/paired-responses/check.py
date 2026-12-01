#!/usr/bin/env python3
"""Check an admitted pair and run two responses through one native receive window."""

import argparse
from contextlib import nullcontext
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[5]
WIRE = LIBRARY.parent / "programs/http-client/wire.truss"
METADATA = TESTS.parent / "metadata-line"
HELPERS = run_path(str(LIBRARY / "network/http/tests/resume/check.py"))
run = HELPERS["run"]
fetch_packages = HELPERS["fetch_packages"]
replace_once = HELPERS["replace_once"]
IMAGE = Path("build/aarch64-apple-darwin/http-paired-responses-proof")


def shipping_function(source, name):
    header = f"\nfunction {name}("
    assert source.count(header) == 1, name
    start = source.index(header) + 1
    end = source.index("\n}\n", start) + 2
    return source[start:end]


def prepare(package):
    for name in ("composition.truss", "trailers.truss", "trailer_outcomes.truss", "terminal_pair.truss"):
        shutil.copyfile(METADATA / name, package / name)
    main = replace_once(
        (METADATA / "main.truss").read_text(),
        "    check_actual_terminal_pairs()\n}",
        "    let terminal = check_actual_terminal_pairs()\n"
        "    if terminal != 0 { return terminal }\n"
        "    let pair = check_paired_responses()\n"
        "    if pair != 0 { return pair }\n"
        "    check_continuous_responses()\n}",
    )
    (package / "main.truss").write_text(main)
    shipping = WIRE.read_text()
    window_functions = shipping_function(shipping, "publish_receive")
    source = (TESTS / "paired_responses.truss.in").read_text()
    (package / "paired_responses.truss").write_text(source + "\n" + window_functions + "\n")
    for name in ("package.truss", "package.lock"):
        shutil.copyfile(TESTS / name, package / name)


def reject_controls(compiler, package):
    source = package / "paired_responses.truss"
    approved = source.read_text()
    try:
        for before, after in (
            ("wire, first.one_end, left, right", "wire, first.start, left, right"),
            ("X.copy(&mutable buffer[0..count], 0, input, origin, count)",
             "X.copy(&mutable buffer[0..count], 0, input, 0, count)"),
        ):
            source.write_text(replace_once(approved, before, after))
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            obligation_codes = (b'"code":"proof.postcondition"', b'"code":"proof.unestablished"')
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in obligation_codes), rejected

        source.write_text(replace_once(approved, "    if scripted_response(&mutable body[2..5]",
                                      "    window = B.filled(0)\n    if scripted_response(&mutable body[2..5]"))
        run(compiler, "build", package)
        run(compiler, "check", package, "--replay-only")
        native = subprocess.run([package / IMAGE], capture_output=True, timeout=10)
        assert native.returncode == 65 and not native.stdout and not native.stderr, native
    finally:
        source.write_text(approved)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-paired-responses-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        prepare(package)
        fetch_packages(bootstrap, package)
        lock = package / "package.lock"
        approved = lock.read_bytes()
        for compiler in (bootstrap, self_hosted):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            reject_controls(compiler, package)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP paired responses preserved both unread boundaries and the exact concatenated payload")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

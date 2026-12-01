#!/usr/bin/env python3
"""Check the exact unread window through repeated shipping response-head steps."""

import argparse
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[5]
WIRE = LIBRARY.parent / "programs/http-client/wire.truss"
HELPERS = run_path(str(TESTS.parent / "paired-responses/check.py"))
run = HELPERS["run"]
fetch_packages = HELPERS["fetch_packages"]
replace_once = HELPERS["replace_once"]
shipping_function = HELPERS["shipping_function"]
IMAGE = Path("build/aarch64-apple-darwin/http-head-window-proof")


def prepare(package, bootstrap):
    for name in ("main.truss", "package.truss", "package.lock"):
        shutil.copyfile(TESTS / name, package / name)
    shipping = WIRE.read_text()
    names = ("publish_receive", "append_response_head")
    generated = "\n\n".join(shipping_function(shipping, name) for name in names)
    (package / "shipping.truss").write_text(generated + "\n")
    fetch_packages(bootstrap, package)


def check_proof_mutations(compiler, package):
    source = package / "main.truss"
    approved = source.read_text()
    variants = (
        ("        origin = origin + step.consumed",
         "        origin = if step.consumed > 0 { origin + step.consumed - 1 } else { origin }",
         (b'"code":"proof.postcondition"', b'"code":"proof.loop-invariant-back"')),
        ("X.copy(&mutable buffer[0..count], 0, input, origin, count)",
         "X.copy(&mutable buffer[0..count], 0, input, 0, count)",
         (b'"code":"proof.postcondition"', b'"code":"proof.unestablished"')),
    )
    try:
        for before, after, expected in variants:
            source.write_text(replace_once(approved, before, after))
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in expected), rejected
    finally:
        source.write_text(approved)


def check(bootstrap, self_hosted):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-window-") as workspace:
        package = Path(workspace)
        prepare(package, bootstrap)
        lock = package / "package.lock"
        approved_lock = lock.read_bytes()
        for compiler in (bootstrap, self_hosted):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved_lock
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            check_proof_mutations(compiler, package)

        caller = package / "caller.proof"
        pin = (TESTS / "caller.sha256").read_text().strip()
        run(bootstrap, "prove-caller", package, "-o", caller)
        assert sha256(caller.read_bytes()).hexdigest() == pin
        replay = run(bootstrap, "check-caller", package, "--caller-evidence", caller, "--caller-pin", pin)
        assert b"replayed caller evidence with checked source providers" in replay.stdout
    print("HTTP head receive-window rank, native checks, and strict proof replay passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True))

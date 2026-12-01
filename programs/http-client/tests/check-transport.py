#!/usr/bin/env python3
"""Check Truss rejection of invalid HTTP receive, refill, and terminal transitions."""

import argparse
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


HELPERS = run_path(str(Path(__file__).resolve().with_name("check-head-assembly.py")))
run = HELPERS["run"]
replace_once = HELPERS["replace_once"]
OFFLINE = HELPERS["OFFLINE"]
COMPILER_TIMEOUT = HELPERS["COMPILER_TIMEOUT"]


def reject_scanner_mutations(compilers, package):
    store = package / "packages" / "truss"
    provider = store / "network/http/client/http-one/http-one-client/1.0.0"
    controls = (
        (b"scan_first_head", "if input[end - 4] == '\\r' and",
         "if end > 4 and input[end - 4] == '\\r' and"),
        (b"scan_first_chunk_line", "if input[end - 2] == '\\r' {",
         "if end > 2 and input[end - 2] == '\\r' {"),
    )
    with tempfile.TemporaryDirectory(prefix="truss-http-client-scanner-proof-") as directory:
        variant = Path(directory)
        for source in (*provider.glob("*.truss"), provider / "package.lock"):
            shutil.copyfile(source, variant / source.name)
        shutil.copytree(store, variant / "packages" / "truss")
        scanner = variant / "http_one_client.truss"
        approved = scanner.read_text()
        for function, before, after in controls:
            scanner.write_text(replace_once(approved, before, after))
            for compiler in compilers:
                invalid = subprocess.run(
                    [compiler, "proof", "update", variant],
                    capture_output=True, env=OFFLINE, timeout=COMPILER_TIMEOUT,
                )
                assert invalid.returncode != 0 and function in invalid.stderr, invalid
                assert any(message in invalid.stderr for message in (
                    b"could not prove an affine source obligation",
                    b"could not derive a required package.proof witness",
                )), invalid
                assert not (variant / "package.proof").exists()


def check(bootstrap, self_hosted, package):
    chunk = package / "chunk.truss"
    approved_chunk = chunk.read_text()
    try:
        chunk.write_text(replace_once(approved_chunk,
                                      "capture_bytes(history, byte_window(input, window.first, published))",
                                      "capture_bytes(history, arbitrary_bytes(published))"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and b"proof.loop-invariant-entry" in invalid.stderr, invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        chunk.write_text(approved_chunk)

    try:
        original = "assert same_sequence(byte_window(captured_bytes(history), committed + consumed - 2, 2),"
        wrong = "assert same_sequence(byte_window(captured_bytes(history), line_start, 2),"
        chunk.write_text(replace_once(approved_chunk, original, wrong))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and b"proof.assertion" in invalid.stderr, invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        chunk.write_text(approved_chunk)

    reject_scanner_mutations((bootstrap, self_hosted), package)

    wire = package / "wire.truss"
    approved = wire.read_text()
    tail = ("assert capture_bytes(history, byte_concat(byte_window(head, 0, used),\n"
            "            byte_window(input, window.first, window.last - window.first)))")
    try:
        wire.write_text(replace_once(approved, tail, tail.replace("input, window.first,", "input, 0,")))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and any(code in invalid.stderr for code in (
                b"proof.postcondition", b"proof.unestablished",
            )), invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        wire.write_text(approved)

    try:
        wire.write_text(replace_once(approved, "    window.last = count\n", "    window.last = capacity\n"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and b"proof.budget" not in invalid.stderr, invalid
            assert any(code in invalid.stderr for code in (b"proof.postcondition", b"proof.unestablished")), invalid
    finally:
        wire.write_text(approved)

    ended = "WireEnded => { return Refilled { connection: stream, state: WireEnded, count: 0 } },"
    try:
        wire.write_text(replace_once(approved, ended, ended.replace("state: WireEnded", "state: WireProgress")))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and any(code in invalid.stderr for code in (
                b"proof.postcondition", b"proof.unestablished",
            )), invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        wire.write_text(approved)
    fixed = package / "fixed.truss"
    approved = fixed.read_text()
    try:
        fixed.write_text(replace_once(approved, "remaining = commit_fixed_offer(window, count, remaining)",
                                      "commit_fixed_offer(window, count, remaining);"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and b"proof.loop-invariant-back" in invalid.stderr, invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        fixed.write_text(approved)
    try:
        fixed.write_text(replace_once(approved, "        if remaining == 0 {\n",
                                      "        if remaining <= 1 {\n"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and any(code in invalid.stderr for code in (
                b"proof.postcondition", b"proof.unestablished",
            )), invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        fixed.write_text(approved)
    chunk = package / "chunk.truss"
    approved = chunk.read_text()
    try:
        chunk.write_text(replace_once(approved, "let mutable published = initial",
                                      "let mutable published: UnsignedWord = 0"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and any(code in invalid.stderr for code in (
                b"proof.loop-invariant-entry", b"proof.unestablished",
            )), invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        chunk.write_text(approved)
    no_body = package / "no-body.truss"
    approved = no_body.read_text()
    try:
        no_body.write_text(replace_once(approved, "    if print_head {\n        let written",
                                        "    if print_head or status == 204 {\n        let written"))
        for compiler in (bootstrap, self_hosted):
            invalid = run(compiler, package, "check", "--diagnostic-format=json", check=False)
            assert invalid.returncode != 0 and any(code in invalid.stderr for code in (
                b"proof.postcondition", b"proof.unestablished",
            )), invalid
            assert run(compiler, package, "check", "--replay-only", check=False).returncode != 0
    finally:
        no_body.write_text(approved)
    run(self_hosted, package, "check", "--replay-only")
    print("Truss rejected invalid HTTP receive, refill, and terminal transitions and replayed the approved source")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("package", type=Path, help="staged HTTP client with its retained self-hosted proof cache")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True), args.package.resolve(strict=True))

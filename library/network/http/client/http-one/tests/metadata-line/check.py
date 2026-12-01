#!/usr/bin/env python3
"""Check the first metadata-line CRLF across repeated offers to the published decoder."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-chunk-metadata-line-proof")
PROVIDER = Path("packages/truss/network/http/http-one/1.0.0/http_one.truss")
CLIENT_PROVIDER = Path("packages/truss/network/http/client/http-one/http-one-client/1.0.0/http_one_client.truss")


def reject_reset_provider(compiler, package, bootstrap):
    provider = package / PROVIDER
    replacement = replace_once(
        provider.read_text(),
        "let start = if prefix < 2 { prefix } else { 0 }",
        "let start: UInt8 = 0",
    )
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 1)


def reject_reset_witness(compiler, package):
    source = package / "main.truss"
    approved = source.read_text()
    try:
        source.write_text(replace_once(approved, "return prove_resumed_lf(&input[lf..end], carry, 2)",
                                      "return prove_resumed_lf(&input[lf..end], 0, 2)"))
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert rejected.returncode != 0 and b'"code":"proof.call-precondition"' in rejected.stderr, rejected
    finally:
        source.write_text(approved)


def reject_composition_controls(compiler, package):
    source = package / "composition.truss"
    approved = source.read_text()
    controls = (
        (
            "B.copy(&mutable output[first..last], 0, input, origin + used, count);",
            "B.copy(&mutable output[first..last], 0, input, origin, count);",
            (b'"code":"proof.assertion"',),
        ),
        (
            "    if trailer != TrailersDone { return 0 }\n    end\n}",
            "    if trailer != TrailersDone { return 0 }\n    end - 1\n}",
            (b'"code":"proof.postcondition"', b'"code":"proof.unestablished"'),
        ),
    )
    try:
        for before, after, codes in controls:
            source.write_text(replace_once(approved, before, after))
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in codes), rejected
    finally:
        source.write_text(approved)


def reject_trailer_controls(compiler, package, bootstrap):
    source = package / "trailers.truss"
    approved = source.read_text()
    try:
        source.write_text(replace_once(approved, "        at = end\n", "        at = at\n"))
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        message = b'"code":"proof.loop-measure-not-decreasing"'
        assert rejected.returncode != 0 and message in rejected.stderr, rejected
    finally:
        source.write_text(approved)

    provider = package / PROVIDER
    # The trailer sequence proof uses the parser's reported classification.
    accept = "if permitted_trailer(line, field.name_start, field.name_end) { TrailerField }"
    replacement = replace_once(provider.read_text(), accept, accept.replace("TrailerField", "TrailersDone"))
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 20)


def reject_outcome_controls(compiler, package, bootstrap):
    source = package / "trailer_outcomes.truss"
    approved = source.read_text()
    controls = (
        (
            "let reason: UInt8 = if eof { TRUNCATED_TRAILER } else { NEEDS_TRAILER_INPUT }",
            "let reason: UInt8 = NEEDS_TRAILER_INPUT",
        ),
        (
            "    cursor.phase = BODY_INVALID_PHASE\n    ClientBodyMalformed",
            "    cursor.phase = BODY_INVALID_PHASE\n    ClientBodyWaiting",
        ),
    )
    try:
        for before, after in controls:
            source.write_text(replace_once(approved, before, after))
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            codes = (b'"code":"proof.postcondition"', b'"code":"proof.unestablished"')
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in codes), rejected
    finally:
        source.write_text(approved)

    provider = package / CLIENT_PROVIDER
    replacement = malformed_metadata_waits(provider.read_text(), "BODY_TRAILERS")
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 22)


def reject_terminal_pair_controls(compiler, package, bootstrap):
    source = package / "terminal_pair.truss"
    approved = source.read_text()
    try:
        for before, after in (
            ("one: one_end, other: other_end, reason: next.reason",
             "one: one_end, other: 0, reason: next.reason"),
            ("one_status: terminal.reason, other_status: terminal.reason",
             "one_status: terminal.reason, other_status: TERMINAL_WAITING"),
        ):
            source.write_text(replace_once(approved, before, after))
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            codes = (b'"code":"proof.postcondition"', b'"code":"proof.unestablished"')
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in codes), rejected
    finally:
        source.write_text(approved)

    provider = package / CLIENT_PROVIDER
    replacement = malformed_metadata_waits(provider.read_text(), "BODY_SIZE")
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 50)


def malformed_metadata_waits(source, phase):
    transition = "        chunk_metadata_status(apply_chunk_metadata(cursor, decision))"
    wait = (f"        if cursor.phase == {phase} and decision.action == METADATA_MALFORMED {{\n"
            "            return ClientBodyWaiting\n"
            "        }\n")
    return replace_once(source, transition, wait + transition)


def check(bootstrap, self_hosted, output_directory):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-chunk-metadata-line-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        for name in ("main.truss", "composition.truss", "trailers.truss", "trailer_outcomes.truss",
                     "terminal_pair.truss", "package.truss", "package.lock"):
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
            reject_reset_witness(compiler, package)
            reject_reset_provider(compiler, package, bootstrap)
            reject_composition_controls(compiler, package)
            reject_trailer_controls(compiler, package, bootstrap)
            reject_outcome_controls(compiler, package, bootstrap)
            reject_terminal_pair_controls(compiler, package, bootstrap)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP chunk offers preserved payload and suffix and agreed on selected terminal outcomes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

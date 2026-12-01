#!/usr/bin/env python3
"""Check terminal receive policy and exact bytes through the actual head appender."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
from runpy import run_path
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
ASSEMBLY = run_path(str(TESTS / "check-assembly.py"))
WINDOW = ASSEMBLY["WINDOW"]
prepare = WINDOW["prepare"]
replace_once = WINDOW["replace_once"]
shipping_function = WINDOW["shipping_function"]
run = WINDOW["run"]
IMAGE = WINDOW["IMAGE"]
SEAL_HEAD = "with_erased(seal_head_read(outcome, &input, &window, &head, delimiter, used, "
REJECT_PROGRESS = (
    "if step.count == 0 or step.count > input.len {\n"
    "        return Refilled { connection: stream, state: WireFailed, count: 0 }"
)


def unique_match(source, pattern):
    matches = re.findall(pattern, source)
    assert len(matches) == 1, (pattern, matches)
    return matches[0]


def terminal_source(source, shipping):
    head = shipping_function(shipping, "read_head")
    assert head.count("with_erased(continue_head_read(") == 2
    read = shipping_function(shipping, "continue_head_read")
    seal = shipping_function(shipping, "seal_head_read")
    assert unique_match(seal, r"outcome\.result = (\w+)") == "status"
    assert unique_match(seal, r"outcome\.length = (\w+)") == "extent"
    refill = shipping_function(shipping, "refill")
    fetch = shipping_function(shipping, "fetch_response")
    sealed = re.escape(SEAL_HEAD)
    stopped = sealed + r"0, (\w+)\), erased_out\(history\)\); return stream \}"
    states = ("WireEnded", "WireTimeout", "WireFailed")
    refill_result = r"return Refilled \{ connection: stream, state: (\w+), count: 0 \}"
    receive = {
        state: unique_match(read, fr"{state} => \{{ " + stopped)
        for state in states
    }
    forwarded = {
        state: unique_match(refill, fr"{state} => \{{ " + refill_result + r" \}")
        for state in states
    }
    rejected = unique_match(
        refill, r"if step\.count == 0 or step\.count > input\.len \{\s+"
        + refill_result + r"\s+\}"
    )
    assert (refill.index("WireProgress => {},") < refill.index("step.count == 0")
            < refill.index("publish_receive(window, input.len, step.count)"))
    limit = unique_match(read, r"if used == head\.len \{ " + stopped)
    ready = unique_match(
        read, r"if step\.complete \{\s+proof \{[^{}]*\}\s+" + sealed
        + r"used, (\w+)\),\s+erased_out\(history\)\)\s+return stream"
    )
    stalled = unique_match(read, r"if step\.consumed == 0 \{ " + stopped)
    assert unique_match(head, sealed + r"used, (\w+)\),\s+erased_out\(history\)\)") == ready
    assert unique_match(head, sealed + r"0, (\w+)\),\s+erased_out\(history\)\)") == limit
    parse, malformed = unique_match(
        fetch, r"if (response\.kind == Client\w+ or response\.kind == Client\w+) "
        r"\{ outcome\.status = (\w+); return stream \}"
    )
    assert read.index("if step.complete") < read.index("if used == head.len") < read.index("if step.consumed == 0")
    terminal = (TESTS / "terminal.truss.in").read_text()
    choices = dict(
        read_eof=receive[forwarded["WireEnded"]], read_timeout=receive[forwarded["WireTimeout"]],
        read_error=receive[forwarded["WireFailed"]],
        bad_progress=receive[rejected], head_limit=limit, head_ready=ready, head_stalled=stalled,
        parse_rejected=parse, bad_parse=malformed,
    )
    for name, value in choices.items():
        marker = f"@{name}@"
        assert marker in terminal, marker
        terminal = terminal.replace(marker, value)
    assert "@" not in terminal
    composed = ASSEMBLY["assemble"](source, shipping)
    composed = replace_once(composed, "    if stalled_case() == false { return 3 }\n    0",
                            "    if stalled_case() == false { return 3 }\n    check_terminal_cases()")
    return composed + terminal


def check(bootstrap, self_hosted):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-terminal-") as workspace:
        package = Path(workspace)
        prepare(package, bootstrap)
        main = package / "main.truss"
        base = main.read_text()
        shipping = WINDOW["WIRE"].read_text()
        approved = terminal_source(base, shipping)
        mutations = (
            ("WireEnded => { " + SEAL_HEAD + "0, TruncatedResponse)",
             "WireEnded => { " + SEAL_HEAD + "0, NetworkFailure)"),
            (REJECT_PROGRESS, REJECT_PROGRESS.replace("WireFailed", "WireEnded")),
        )
        for compiler in (bootstrap, self_hosted):
            main.write_text(approved)
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)

            for before, after in mutations:
                main.write_text(terminal_source(base, replace_once(shipping, before, after)))
                failed = run(compiler, "check", package, "--diagnostic-format=json", check=False)
                assert failed.returncode != 0 and any(code in failed.stderr for code in (
                    b'"code":"proof.postcondition"', b'"code":"proof.unestablished"',
                )), failed

        main.write_text(approved)
        evidence = package / "caller.proof"
        pin = (TESTS / "terminal.sha256").read_text().strip()
        run(bootstrap, "prove-caller", package, "-o", evidence)
        assert sha256(evidence.read_bytes()).hexdigest() == pin
        replay = run(bootstrap, "check-caller", package, "--caller-evidence", evidence, "--caller-pin", pin)
        assert b"replayed caller evidence with checked source providers" in replay.stdout
    print("HTTP terminal receive outcomes and exact head windows passed native checks and strict proof replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True))

#!/usr/bin/env python3
"""Check repeated informational heads and the next no-body response boundary."""

import argparse
from hashlib import sha256
from pathlib import Path
from re import escape
from runpy import run_path
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
TERMINAL = run_path(str(TESTS / "check-terminal.py"))
WINDOW = TERMINAL["WINDOW"]
prepare = WINDOW["prepare"]
replace_once = WINDOW["replace_once"]
shipping_function = WINDOW["shipping_function"]
run = WINDOW["run"]
IMAGE = WINDOW["IMAGE"]


def repeated_source(source, shipping):
    fetch = shipping_function(shipping, "fetch_response")
    read = (
        r'with_erased(read_head(stream, &mutable input, &mutable window, &mutable head, &"\r\n\r\n", '
        "deadline, &mutable read), erased_out(head_wire))"
    )
    rejected, malformed, continuation, limit_status = TERMINAL["unique_match"](
        fetch,
        r"while informational <= MAX_INFORMATIONAL invariant window\.first <= window\.last"
        r" and window\.last <= READ_BYTES \{\s+"
        rf"stream = {escape(read)}\s+"
        r"if read\.result != FetchComplete \{ outcome\.status = read\.result; return stream \}\s+"
        r"let response = if method == ClientGet \{\s+"
        r"H\.decoded_get_head\(H\.parse_get_response\(&head\[0\.\.read\.length\]\)\)\s+"
        r"\} else \{ H\.parse_response\(&head\[0\.\.read\.length\], method\) \}\s+"
        r"if (response\.kind == Client\w+ or response\.kind == Client\w+) "
        r"\{ outcome\.status = (\w+); return stream \}\s+"
        r"if response\.kind == (Client\w+) \{\s+"
        r"if informational == MAX_INFORMATIONAL \{ outcome\.status = (\w+); return stream \}\s+"
        r"informational = informational \+ 1\s+\} else",
    )
    limit = TERMINAL["unique_match"](shipping, r"\nconst MAX_INFORMATIONAL: UnsignedWord = (\d+)\n")
    assert int(limit) > 0
    terminal = TERMINAL["terminal_source"](source, shipping)
    collect = shipping_function(terminal, "collect_head_reason")
    position = "        and to_natural(result.origin) + to_natural(window.last)"
    completed = replace_once(collect, position,
                             "        and script.next <= wire.len and script.part <= widths.len\n" + position)
    terminal = replace_once(terminal, collect, completed)
    terminal = replace_once(terminal, "    check_terminal_cases()\n}",
                            "    let terminal = check_terminal_cases()\n"
                            "    if terminal != 0 { return terminal }\n"
                            "    check_informational_cases()\n}")
    repeated = (TESTS / "informational.truss.in").read_text()
    for name, value in (
        ("informational_limit", limit), ("parse_admission", continuation), ("informational_error", limit_status),
        ("parse_rejected", rejected), ("bad_parse", malformed),
    ):
        repeated = replace_once(repeated, f"@{name}@", value)
    return terminal + repeated


def check(bootstrap, self_hosted):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-informational-") as workspace:
        package = Path(workspace)
        prepare(package, bootstrap)
        lock = package / "package.lock"
        approved_lock = lock.read_bytes()
        main = package / "main.truss"
        approved = repeated_source(main.read_text(), WINDOW["WIRE"].read_text())
        resumed = "collect_final_head(wire, widths, buffer, window, script, head, first.origin, report)"
        mutations = (
            (resumed, resumed.replace("first.origin", "script.next"),
             (b'"code":"proof.call-precondition"', b'"code":"proof.unestablished"')),
            ("        origin = stop.origin\n", "        origin = script.next\n",
             (b'"code":"proof.loop-invariant-back"', b'"code":"proof.unestablished"')),
        )
        for compiler in (bootstrap, self_hosted):
            main.write_text(approved)
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved_lock
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)

            for before, after, expected in mutations:
                main.write_text(replace_once(approved, before, after))
                failed = run(compiler, "check", package, "--diagnostic-format=json", check=False)
                assert failed.returncode != 0 and any(code in failed.stderr for code in expected), failed

        main.write_text(approved)
        evidence = package / "caller.proof"
        pin = (TESTS / "informational.sha256").read_text().strip()
        run(bootstrap, "prove-caller", package, "-o", evidence)
        assert sha256(evidence.read_bytes()).hexdigest() == pin
        replay = run(bootstrap, "check-caller", package, "--caller-evidence", evidence, "--caller-pin", pin)
        assert b"replayed caller evidence with checked source providers" in replay.stdout
    print("HTTP repeated informational and adjacent no-body heads passed strict replay and boundary controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True))

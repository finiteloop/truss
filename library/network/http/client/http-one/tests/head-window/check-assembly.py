#!/usr/bin/env python3
"""Replay the accumulated head prefix and unread window across positive receives."""

import argparse
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
WINDOW = run_path(str(TESTS / "check.py"))
prepare = WINDOW["prepare"]
replace_once = WINDOW["replace_once"]
shipping_function = WINDOW["shipping_function"]
run = WINDOW["run"]
IMAGE = WINDOW["IMAGE"]


def assemble(source, shipping):
    template = "\n" + (TESTS / "assembly.truss.in").read_text()
    old_collect = shipping_function("\n" + source, "collect_head_window")
    collect = shipping_function(template, "collect_head_window")
    append = shipping_function(template, "append_wire_head_frame")
    body = shipping_function(shipping, "append_response_head").split("\n{\n", 1)[1].removesuffix("\n}")
    before, separator, after = body.partition("\n    B.discard(")
    assert separator and "\n    B.discard(" not in after
    before = replace_once(before, "H.append_head", "C.append_head")
    before = replace_once(before, "&input[", "&buffer[")
    append = replace_once(append, "@shipping_append@", before)
    append = replace_once(append, "@shipping_discard@", separator[1:] + after)
    return replace_once(source, old_collect, collect) + append + "\n"


def overwrite_prefix(source, call):
    changed = ("    let used = cursor.used\n"
               f"    let step = {call}\n"
               "    if used > 0 and head.len > 0 { head[0] = 0 };")
    if call.startswith("append_response_head"):
        changed += "\n    step"
        return replace_once(source, f"    {call}", changed)
    return replace_once(source, f"    let step = {call}", changed)


def check(bootstrap, self_hosted):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-assembly-") as workspace:
        package = Path(workspace)
        prepare(package, bootstrap)
        main = package / "main.truss"
        base = main.read_text()
        strong = assemble(base, WINDOW["WIRE"].read_text())
        strong_mutation = overwrite_prefix(strong, "C.append_head(head, cursor, &buffer[first..window.last])")
        window_mutation = overwrite_prefix(base, "append_response_head(head, cursor, buffer, window)")
        for compiler in (bootstrap, self_hosted):
            main.write_text(strong)
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)

            main.write_text(strong_mutation)
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            rejection = (b'"code":"proof.assertion"',)
            if compiler == self_hosted:
                # The missing prefix frame can exhaust search with the full provider summary.
                rejection += (b'"code":"proof.budget"',)
            assert rejected.returncode != 0 and any(code in rejected.stderr for code in rejection), rejected
            main.write_text(window_mutation)
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            native = subprocess.run([package / IMAGE], capture_output=True, timeout=10)
            assert native.returncode == 1 and not native.stdout and not native.stderr, native

        main.write_text(strong)
        evidence = package / "caller.proof"
        pin = (TESTS / "assembly.sha256").read_text().strip()
        run(bootstrap, "prove-caller", package, "-o", evidence)
        assert sha256(evidence.read_bytes()).hexdigest() == pin
        replay = run(bootstrap, "check-caller", package, "--caller-evidence", evidence, "--caller-pin", pin)
        assert b"replayed caller evidence with checked source providers" in replay.stdout
    print("HTTP accumulated response head and exact unread window passed native checks and strict proof replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True))

#!/usr/bin/env python3
"""Check two-offer proofs and run both published head scanners."""

import argparse
from contextlib import nullcontext
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[3]
TOOL_ENV = {**os.environ, "PATH": "/nonexistent"}
IMAGE = Path("build/aarch64-apple-darwin/http-resume-proof")
HTTP_PROVIDER = Path("truss/network/http/http-one/1.0.0")
HTTP_CLIENT_PROVIDER = Path("truss/network/http/client/http-one/http-one-client/1.0.0")


def run(compiler, action, package, *options, check=True):
    result = subprocess.run([compiler, action, package, *options],
                            capture_output=True, env=TOOL_ENV, timeout=90)
    if check:
        assert result.returncode == 0, (compiler, action, result.stderr)
    return result


def fetch_packages(bootstrap, *roots):
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", *roots],
        check=True,
        env={**TOOL_ENV, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)},
        timeout=180,
    )


def replace_once(source, before, after):
    assert source.count(before) == 1, before
    return source.replace(before, after)


def check_provider_mutation(compiler, package, bootstrap, provider, replacement, image, exit_code, *, proof_error=None):
    """Author fresh evidence for the changed provider and any enclosing client."""
    store = package / "packages"
    coordinate = provider.parent.relative_to(store)
    coordinates = [coordinate]
    if coordinate == HTTP_PROVIDER and (store / HTTP_CLIENT_PROVIDER).is_dir():
        coordinates.append(HTTP_CLIENT_PROVIDER)
    lock = package / "package.lock"
    saved = {lock: lock.read_bytes(), provider: provider.read_bytes()}
    with tempfile.TemporaryDirectory(prefix="truss-http-provider-mutation-") as work:
        work = Path(work)
        try:
            for index, current in enumerate(coordinates):
                active = store / current
                variant = work / str(index)
                variant.mkdir()
                for source in (*active.glob("*.truss"), active / "package.lock"):
                    shutil.copyfile(source, variant / source.name)
                fetch_packages(bootstrap, variant)
                if current == coordinate:
                    (variant / provider.name).write_text(replacement)
                else:
                    updated = variant / "packages" / coordinate
                    for source in (*provider.parent.glob("*.truss"), provider.parent / "package.proof"):
                        shutil.copyfile(source, updated / source.name)
                    run(compiler, "lock", variant, "--offline")
                if proof_error is not None:
                    rejected = run(compiler, "proof", "update", variant, check=False)
                    assert rejected.returncode != 0 and proof_error in rejected.stderr, rejected
                    return
                run(compiler, "proof", "update", variant)
                for name in ("package.proof", "package.lock"):
                    path = active / name
                    saved[path] = path.read_bytes()
                    shutil.copyfile(variant / name, path)
                if current == coordinate:
                    provider.write_text(replacement)
            run(compiler, "lock", package, "--offline")
            run(compiler, "build", package, "--offline")
            run(compiler, "check", package, "--offline", "--replay-only")
            native = subprocess.run([package / image], capture_output=True, timeout=10)
            assert native.returncode == exit_code and not native.stdout and not native.stderr, native
        finally:
            for path, content in saved.items():
                path.write_bytes(content)


def weakened_cut(source):
    source = replace_once(source, "result.whole_at_cut == result.split_at_cut", "result.split_at_cut <= 4")
    return replace_once(source, "whole_at_cut < 4 and whole_at_cut == split_at_cut",
                        "whole_at_cut < 4 and split_at_cut < 4")


def weakened_window(source):
    start = source.index("        and to_natural(result.consumed) == to_natural(result.first)")
    end = source.index("\n    terminates", start)
    return source[:start] + source[end:]


def reject_proof(compiler, package):
    main = package / "main.truss"
    approved = main.read_text()
    replacements = (
        ("            split_at_cut = state.split", "            split_at_cut = 0", weakened_cut,
         (b"proof.loop-invariant-back",)),
        ("        consumed: cut + second.consumed,",
         "        consumed: if second.consumed > 0 { cut + second.consumed - 1 } else { cut },",
         weakened_window, (b"proof.postcondition", b"proof.unestablished")),
    )
    try:
        for old, new, weaker, codes in replacements:
            mutation = replace_once(approved, old, new)
            main.write_text(mutation)
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            assert rejected.returncode != 0 and b"budget" not in rejected.stderr, rejected.stderr
            assert any(code in rejected.stderr for code in codes), rejected.stderr
            main.write_text(weaker(mutation))
            run(compiler, "check", package)
    finally:
        main.write_text(approved)


def reject_wrong_boundary(compiler, package, bootstrap):
    main = package / "main.truss"
    approved = main.read_text()
    lock = package / "package.lock"
    approved_lock = lock.read_bytes()
    try:
        main.write_text(replace_once(
            approved, "scan_offer(&input[cut..input.len], first.matched)", "scan_offer(&input[cut..input.len], 0)",
        ))
        run(compiler, "lock", package, "--offline")
        run(compiler, "build", package, "--offline")
        run(compiler, "check", package, "--offline", "--replay-only")
        native = subprocess.run([package / IMAGE], capture_output=True, timeout=10)
        assert native.returncode == 2 and not native.stdout and not native.stderr, native
    finally:
        main.write_text(approved)
        lock.write_bytes(approved_lock)

    provider = package / "packages" / HTTP_PROVIDER / "http_one.truss"
    header = "    function framing_head_end(input: &Slice<UInt8>) -> UnsignedWord {\n"
    replacement = replace_once(provider.read_text(), header, header + "        if input.len > 32 { return 0 }\n")
    check_provider_mutation(compiler, package, bootstrap, provider, replacement, IMAGE, 2)


def check(bootstrap, self_hosted, output_directory=None):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-head-resume-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        fetch_packages(bootstrap, package)
        lock = package / "package.lock"
        approved = lock.read_bytes()
        for compiler in (bootstrap, self_hosted):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            reject_proof(compiler, package)
            reject_wrong_boundary(compiler, package, bootstrap)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP two-offer proofs, native scans, strict replay, and mutation checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)

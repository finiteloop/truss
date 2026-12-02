"""Replay installed library proofs or compare fresh installations of the release source."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from assurance_contracts import library_releases, source_files, target_variants
from assurance_identity import DARWIN_TARGET, checkout, installation, payload_entries, sha256_file


def fetch_published_locks(install, packages, target, environment):
    subprocess.run(
        [install / "bin/truss-bootstrap", "fetch", "--offline", "--locked", "--target", target, *packages],
        env=environment,
        check=True,
    )


def replay_library(candidate, work, jobs):
    releases = library_releases(candidate / "share/truss/library")
    if not releases:
        raise ValueError("the installed library has no package releases")
    stages = (("bootstrap", "bin/truss-bootstrap"), ("self-hosted", "share/truss/truss-compiler"))
    environment = {**os.environ, "PATH": "/nonexistent"}
    with tempfile.TemporaryDirectory(prefix="library-proofs-", dir=work) as directory:
        scratch = Path(directory)
        packages_by_target = defaultdict(list)
        for (package_id, version), release in releases:
            package = scratch / f"{package_id}@{version}"
            package.mkdir(parents=True)
            shutil.copyfile(release / "package.truss", package / "package.truss")
            variants = target_variants(release) or [(DARWIN_TARGET, "")]
            for directory in {directory for _, directory in variants}:
                selected = release / directory
                destination = package / directory
                destination.mkdir(parents=True, exist_ok=True)
                if not (selected / "package.proof").is_file():
                    raise ValueError(f"missing published package evidence in {selected}")
                for name in ("package.truss", "package.proof"):
                    shutil.copyfile(selected / name, destination / name)
                for relative, content in source_files(selected):
                    path = destination / relative
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(content)
            for target, _ in variants:
                lock = "package.lock" if target == DARWIN_TARGET else f"package.{target}.lock"
                shutil.copyfile(release / lock, package / lock)
                packages_by_target[target].append(package)
        for target, packages in sorted(packages_by_target.items()):
            fetch_published_locks(candidate, packages, target, environment)

        def check(task):
            stage, executable, target, package = task
            label = package.relative_to(scratch).as_posix()
            process = subprocess.run(
                [candidate / executable, "proof", "check", package, "--target", target],
                env=environment, capture_output=True, text=True, timeout=120,
            )
            if process.returncode:
                raise ValueError(f"{executable} could not replay {label} for {target}\n{process.stderr}")
            return f"replayed {stage} {target} {label}\n"

        tasks = ((stage, executable, target, package) for stage, executable in stages
                 for target, packages in sorted(packages_by_target.items()) for package in packages)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            report = scratch / "library-proofs.txt"
            report.write_text("".join(pool.map(check, tasks)))
        report.replace(work / report.name)


def payload_difference(candidate, rebuilt):
    actual = {path: (mode, content) for path, mode, content in payload_entries(rebuilt)}
    for path, mode, content in payload_entries(candidate):
        entry = actual.pop(path, None)
        if entry is None:
            return f"missing payload entry {str(path)!r}"
        if entry[0] != mode:
            return f"payload entry {str(path)!r} has mode {entry[0]:#o}, expected {mode:#o}"
        if entry[1] != content:
            return f"payload entry {str(path)!r} has different contents"
    if actual:
        return f"unexpected payload entry {str(next(iter(actual)))!r}"
    return "payload changed during comparison"


def check_distribution(repo, candidate, work, *, include_archive=False):
    revision = checkout(repo)
    if revision["state"] != "clean":
        raise ValueError("the source distribution requires a clean candidate checkout")
    expected = installation(candidate)
    with tempfile.TemporaryDirectory(prefix="source-distribution-", dir=work) as directory:
        scratch = Path(directory)

        def compare(source, label):
            rebuilt = scratch / f"install-{label}"
            subprocess.run(["sh", source / "tools/install-truss.sh", rebuilt], check=True)
            actual = installation(rebuilt)
            if actual != expected:
                detail = ""
                if actual["payload_sha256"] != expected["payload_sha256"]:
                    difference = payload_difference(candidate / "share/truss", rebuilt / "share/truss")
                    detail = f" ({difference})"
                raise ValueError(f"{label} installation differs from candidate{detail}: {actual} != {expected}")

        source = scratch / "truss"
        subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout", "--", repo, source], check=True)
        subprocess.run(["git", "-C", source, "checkout", "--quiet", "--detach", revision["revision"]], check=True)
        if checkout(source) != revision:
            raise ValueError("fresh checkout does not match the candidate commit")
        compare(source, "checkout")

        result = {"revision": revision["revision"], "installation": expected}
        if include_archive:
            archive = scratch / "truss-source.tar"
            subprocess.run(
                ["git", "-C", repo, "-c", "tar.umask=0002", "archive", "--format=tar",
                 "--prefix=truss/", "-o", archive, revision["revision"]],
                check=True,
            )
            exported = scratch / "exported"
            exported.mkdir()
            subprocess.run(["tar", "-xf", archive, "-C", exported], check=True)
            compare(exported / "truss", "archive")
            result["archive_sha256"] = sha256_file(archive)
        if checkout(repo) != revision or installation(candidate) != expected:
            raise ValueError("candidate changed during source distribution checks")
        report = scratch / "source-distribution.json"
        report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        if include_archive:
            archive.replace(work / archive.name)
        report.replace(work / report.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("workspace", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay-library", action="store_true")
    mode.add_argument("--archive", action="store_true", help="also compare a Git-less source archive")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    candidate = args.candidate.resolve()
    workspace = args.workspace.resolve()
    if args.replay_library:
        replay_library(candidate, workspace, args.jobs)
    else:
        check_distribution(Path(__file__).resolve().parents[1], candidate, workspace, include_archive=args.archive)

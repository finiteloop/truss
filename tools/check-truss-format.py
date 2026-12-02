"""Check or format the maintained Truss sources in this checkout."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

from assurance_contracts import library_releases, source_paths, target_variants


ROOT = Path(__file__).resolve().parents[1]
ARCHIVED_SOURCES = {
    Path("bootstrap/tests/fixtures/legacy-affine-traversal/main.truss"),
    Path("bootstrap/tests/fixtures/radix-fold/legacy-client.truss"),
    Path("bootstrap/tests/fixtures/radix-fold/legacy-contract.truss"),
    Path("bootstrap/tests/fixtures/radix-fold/legacy-provider.truss"),
    Path("bootstrap/tests/fixtures/radix-fold/steps.truss"),
}
ARCHIVED_COMPATIBILITY = Path("bootstrap/tests/fixtures/compatibility/rc1")
BATCH_SIZE = 128


def format_source(path, published):
    return (path not in ARCHIVED_SOURCES and ARCHIVED_COMPATIBILITY not in path.parents
            and path not in published)


def fail_walk(error):
    raise error


def extracted_sources(root):
    # Source archives have no Git index. Match the installer's exclusions for
    # generated build products and local copies of dependency stores.
    for directory, children, files in os.walk(root, onerror=fail_walk):
        parent = Path(directory).relative_to(root)
        children[:] = [name for name in children if not name.startswith(".")
                       and name not in {"build", "target"}
                       and (parent.name, name) != ("packages", "truss")]
        yield from (parent / name for name in files if name.endswith(".truss"))


def checkout_sources(root):
    published = set()
    if (root / "truss.workspace").exists():
        for _, release in library_releases(root / "library"):
            relative = release.relative_to(root)
            published.add(relative / "package.truss")
            for directory in {directory for _, directory in target_variants(release)} or {""}:
                selected = release / directory
                relative = selected.relative_to(root)
                published.add(relative / "package.truss")
                published.update(relative / path for path in source_paths(selected))
    if (root / ".git").exists():
        names = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.truss"],
            cwd=root,
        )
        paths = (Path(os.fsdecode(name)) for name in names.split(b"\0") if name)
        return sorted({path for path in paths if format_source(path, published)
                       and ((root / path).exists() or (root / path).is_symlink())})
    return sorted(path for path in extracted_sources(root) if format_source(path, published))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", help="Truss compiler executable")
    parser.add_argument("--write", action="store_true", help="rewrite files in place")
    args = parser.parse_args()
    compiler = args.compiler
    if Path(compiler).is_file() or os.path.dirname(compiler):
        compiler = Path(compiler).absolute()
    command = [compiler, "format"]
    if not args.write:
        command.append("--check")
    command.append("--")
    try:
        sources = checkout_sources(ROOT)
        if not sources:
            raise ValueError("no maintained Truss sources found")
        status = 0
        for start in range(0, len(sources), BATCH_SIZE):
            result = subprocess.run([*command, *sources[start:start + BATCH_SIZE]], cwd=ROOT)
            if result.returncode:
                status = 1
        if status == 0:
            print(f"{'Formatted' if args.write else 'Checked formatting of'} {len(sources)} Truss files")
        return status
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"{parser.prog}: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

"""Read published package locations and compiler-visible sources."""

import os
import re


VERSION = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+(?:[-+][A-Za-z0-9._+-]+)?\Z")
COORDINATE = re.compile(r"truss(?:/[A-Za-z0-9][A-Za-z0-9._-]*){2,}\Z")
VARIANT = re.compile(r'^\s*variant "([^"]+)" path "([A-Za-z0-9][A-Za-z0-9._-]*)"\s*;?\s*$', re.MULTILINE)


def target_variants(release):
    """List the target and relative directory of each published variant."""
    return VARIANT.findall((release / "package.truss").read_text())


def source_paths(root):
    """Find sources using the package resolver's root and nested-package rules."""
    pending = [root]
    paths = []
    while pending:
        directory = pending.pop()
        for path in directory.iterdir():
            if path.name.startswith(".") or path.name == "package.truss":
                continue
            if directory == root and path.name in ("build", "packages"):
                continue
            if not path.is_symlink() and path.is_dir():
                if not os.path.lexists(path / "package.truss"):
                    pending.append(path)
            elif path.suffix == ".truss":
                if path.is_symlink() or not path.is_file():
                    raise ValueError(f"{path}: expected a regular file")
                paths.append(path.relative_to(root).as_posix())
    if not paths:
        raise ValueError(f"{root} contains no package sources")
    return sorted(paths)


def source_files(root):
    """Read the source bytes used by the package replay."""
    return [(path, (root / path).read_bytes()) for path in source_paths(root)]


def library_releases(library):
    root = library.parent
    workspace = root / "truss.workspace"
    releases = {}
    for number, line in enumerate(workspace.read_text().splitlines(), 1):
        fields = line.split()
        if not fields or fields[0].startswith("#"):
            continue
        if len(fields) not in (3, 4) or fields[0] != "package":
            raise ValueError(f"{workspace}:{number}: expected a workspace package mapping")
        if len(fields) == 4:
            continue
        _, package, version = fields
        if not COORDINATE.fullmatch(package):
            raise ValueError(f"{workspace}:{number}: expected a hierarchical first-party package ID")
        path = f"library/{package.removeprefix('truss/')}"
        coordinate = package, version
        if not VERSION.fullmatch(version) or coordinate in releases:
            raise ValueError(f"{workspace}:{number}: invalid or duplicate library release {package}@{version}")
        if not (root / path / "package.truss").is_file():
            raise ValueError(f"{workspace}:{number}: no package manifest at {path}")
        releases[coordinate] = root / path
    return sorted(releases.items())

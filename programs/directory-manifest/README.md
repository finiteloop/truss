# Directory manifest

Scan a directory to record each regular file’s relative path and SHA-256 digest. Compare two saved manifests to list added, removed, and changed files in path order.

From the repository root on Apple Silicon macOS, build with the installed Truss toolchain. Save both manifests outside the scanned tree.

```sh
package=programs/directory-manifest
truss build --offline "$package"
manifest="$package/build/aarch64-apple-darwin/workspace/directory-manifest"

work=$(mktemp -d)
mkdir "$work/tree"
printf 'before\n' > "$work/tree/notes.txt"
"$manifest" scan "$work/tree" > "$work/before.manifest"
printf 'after\n' > "$work/tree/notes.txt"
"$manifest" scan "$work/tree" > "$work/after.manifest"
"$manifest" diff "$work/before.manifest" "$work/after.manifest"
```

A manifest begins with `truss-directory-manifest-v1` and a newline. Every row contains lowercase hex path bytes, a tab, and 64 lowercase hex digest digits followed by a newline. Paths are relative to the scanned root and sorted by raw bytes. Hex retains spaces, tabs, newlines, and any other path bytes the filesystem admits. Diff prints `added`, `removed`, or `changed`, followed by a tab and the same encoded path. An empty diff exits successfully.

Scan streams regular files into SHA-256 in 64 KiB reads. Typed rows and path storage grow as the tree is traversed. Diff validates both input files before writing changes and holds the saved manifest bytes in memory.

Scan assumes file contents, names, entry types, and directory identities stay stable during the traversal. It checks file lengths before and after reading. Directory opens reject a symlink in the final path component, and traversal skips entries reported as symlinks or other non-regular types. Parent-component resolution and file opens rely on a stable tree. Use the exit status to distinguish a complete manifest from an I/O or allocation failure.

The native `manifest-format` case checks the shipping parser with canonical rows, a raw-byte path, and malformed input such as duplicate or unsorted rows, invalid path components, and invalid digest characters. [Test driver](tests/manifest-format/main.truss)

```sh
truss test programs/directory-manifest --case manifest-format
```

Run the live filesystem and proof replay checks with the Rust bootstrap. The maintainer harness builds the Truss compiler, then compares both compilers’ executables against a Python reference.

```sh
python3 programs/directory-manifest/tests/check.py ./bootstrap/target/release/truss
```

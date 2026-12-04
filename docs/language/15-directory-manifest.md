# 15. Project — Build a directory manifest

A directory manifest records the relative path and SHA-256 digest of every regular file in a tree. Save one before editing the tree and another afterward. A comparison reports added, removed, and changed paths in a stable order. This project combines the [streaming operations](14-bytes-text-streams.md) and [owned collections](11-generics-storage-collections.md) from earlier chapters. [Project source](../../programs/directory-manifest/README.md)

## Scan a tree and compare two manifests

From the repository root on Apple Silicon macOS, build the checked-in package with the installed toolchain. The build saves the executable and proof receipt under the package’s `build/aarch64-apple-darwin/workspace/` directory. Create a tree with a nested directory and an awkward file name, and keep the manifest output outside the tree being scanned.

```sh
package=programs/directory-manifest
truss build --offline "$package"
manifest="$package/build/aarch64-apple-darwin/workspace/directory-manifest"

work=$(mktemp -d)
tree="$work/tree"
mkdir -p "$tree/sub"
printf 'first\n' > "$tree/alpha.txt"
odd=$(printf 'tab\tand\nline')
printf 'old\n' > "$tree/$odd"
"$manifest" scan "$tree" > "$work/before.manifest"

printf 'other\n' > "$tree/alpha.txt"
rm "$tree/$odd"
printf 'new\n' > "$tree/sub/beta.bin"
"$manifest" scan "$tree" > "$work/after.manifest"

"$manifest" diff "$work/before.manifest" "$work/after.manifest"
```

The output shows the changed file even though the edit kept its byte length. Each status is followed by a tab and a hex-encoded path.

```text
changed	616c7068612e747874
added	7375622f626574612e62696e
removed	74616209616e640a6c696e65
```

The paths decode to `alpha.txt`, `sub/beta.bin`, and the name with the tab and newline. A manifest starts with the line `truss-directory-manifest-v1`. Each subsequent row contains lowercase hex path bytes, a tab, a 64-digit lowercase hex digest, and a newline. Because each path byte becomes two hex digits, the encoding preserves bytewise sort order and gives the parser unambiguous row boundaries.

## Hash a file without loading it

`hash_path` opens the file, checks the result, delegates to `hash_reader`, and closes the file even if the read failed. Here is the wrapper from the project. [File hashing and traversal](../../programs/directory-manifest/scan.truss)

```truss
function hash_path(file_path: &Slice<UInt8>, digest: &mutable Slice<UInt8>) -> Bool
    imports F = Files effects { host_io, read(file_path), write(digest) }
{
    let file = F.open_read(file_path)
    let hashed = F.open_error(&file) == 0 and hash_reader(&file, digest)
    let closed = F.close(file)
    hashed and closed
}
```

`hash_reader` records the file length and allocates a 64 KiB buffer. It initializes a SHA-256 workspace with `Sha256.begin`, calls `update` on each returned prefix, and calls `finish` at EOF to produce 32 digest bytes. The buffer and the hash workspace are independent of the file size. Before finalizing, it checks that the accumulated byte count and a fresh length query agree with the initial length. It releases the buffer on success and failure. [SHA-256 contract](../../library/crypto/sha256/sha256.truss)

## Collect paths and take ownership of the result

The traversal reads batches of directory entries, joins each entry name with its parent path, and recurses into directories. It hashes regular files and skips entries reported as symlinks or other nonregular types. Directory opens reject a symlink in the final path component. The program relies on a stable tree for resolution of parent components and for agreement between the directory entries and the files it opens. A same-length modification during a read can pass the length checks, so scan a tree whose names, types, contents, and directory identities are stable.

The scan owns a byte region for paths and typed storage for rows. Each row stores a path offset and length plus four words containing its digest. The collections grow as the scan finds files, so total memory depends on the number and length of the paths. If typed storage growth fails, the error returns the original storage for cleanup.

In this excerpt, `collect_manifest` transfers both owners to `scan` on success. The writer borrows them, and the deferred calls release them whether writing succeeds or fails. [Scan entry point](../../programs/directory-manifest/main.truss)

```truss
function scan(path: &Slice<UInt8>) -> Result<(), ManifestError>
    imports M = Memory effects { host_io, read(path) }
{
    let state = try collect_manifest(path)
    let rows = state.rows
    let paths = state.paths
    defer release_storage(rows)
    defer M.release(paths)
    if write_manifest(&rows, &paths) { Success(()) } else { Error(IoFailure) }
}
```

## Compare two sorted inputs

The writer sorts rows by relative path. The reader loads both manifests into memory and validates them before comparing. It checks the header, lowercase hex encoding, and strict path order, which rules out duplicate paths. It also rejects decoded paths with an empty component, `.`, `..`, or a zero byte. During the merge, advance the left cursor for a removal, the right cursor for an addition, or both when the paths match. Matching paths produce a row only when their digests differ. An empty diff exits successfully. [Manifest writer](../../programs/directory-manifest/wire.truss) · [Manifest reader and comparison](../../programs/directory-manifest/diff.truss)

Try adding an invalid row to a saved manifest. The comparison should report failure with exit status 2 and produce no diff rows.

```sh
cp "$work/after.manifest" "$work/bad.manifest"
printf 'broken row\n' >> "$work/bad.manifest"
if "$manifest" diff "$work/before.manifest" "$work/bad.manifest" > "$work/bad.diff"; then
    printf 'unexpected success\n'
else
    printf 'diff exit status %s\n' "$?"
fi
test ! -s "$work/bad.diff"
```

Use the scan exit status before trusting saved output. An I/O or allocation failure can leave no manifest or a partial one. For instance, write to a temporary file and rename it after success when another program consumes the result.

## Replay the source proofs

```sh
truss check programs/directory-manifest --replay-only
```

The source checker verifies the declared bounds and buffer guarantees. For example, `Sort.compare_byte_keys` proves that the prefix it reports is equal in both paths and that ordering uses the first differing byte when there is one. The checker also tracks consumption or transfer of owners along each path. The scan and comparison commands above exercise behavior on a stable tree. [Sort contract](../../library/collections/sort/sort.truss)

---

← [Bytes, text, and streams](14-bytes-text-streams.md) · [Contents](README.md) · [Concurrent programs](16-concurrency.md) →

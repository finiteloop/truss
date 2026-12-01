# Static file request paths

Resolve an HTTP path beneath a trusted directory. The path parser treats literal slashes as structure and decodes escapes within each component. The provider rejects traversal names and decoded separators. The application retains its root descriptor and chooses how to handle directory indexes. [Rooted filesystem](../../../../io/rooted-files/README.md) · [Response planning](response/README.md)

## Contract guarantees

Path selection stops at the first literal query separator, and a directory step advances past the first literal slash. Every returned name has a bounded length and differs from `.` and `..`. Success preserves the destination after the name, and rejection preserves the entire destination.

The provider checks individual decoded octets. The full ordered decoding relation and a character policy over the entire output prefix remain open as public guarantees. [Contract](static_path.truss)

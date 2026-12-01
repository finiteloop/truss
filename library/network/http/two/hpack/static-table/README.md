# HPACK static header table

Resolve references to the 61 fixed entries shared by all HPACK connections. These entries can represent a complete field or supply a name for a literal value. [HPACK static table](https://www.rfc-editor.org/rfc/rfc7541.html#appendix-A)

## Contract guarantees

A successful lookup has a valid index and returns a nonempty name followed by a bounded value. An invalid index or insufficient space leaves the destination unchanged. [Contract](hpack_static_table.truss)

The native cases compare all entries against an independent table. Exact byte correspondence with the static table remains an open proof obligation. [Package cases](package.tests)

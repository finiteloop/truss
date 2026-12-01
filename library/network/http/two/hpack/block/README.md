# HPACK block decoding

Header compression depends on the preceding blocks in one direction of the connection. Decode blocks in wire order with a shared dynamic table, then pass the resulting fields to HTTP validation. [Field-block assembly](../../server/field-block/README.md)

## Contract guarantees

A decoded field occupies a bounded extent and carries the wire's never-indexed marker. A retained insertion puts the exact decoded field at the newest table entry. Failed instructions preserve the table and decoder state. They can leave a partial field in the output. A table size update is accepted only before any fields, and at most twice per block.

The source-aware decoder proves that reported raw literal ranges match the decoded bytes and that a reported fully indexed dynamic range matches the complete field. Byte provenance for static references, indexed literal names, and Huffman strings remains open. [Contract](hpack_block.truss) · [Package cases](package.tests)

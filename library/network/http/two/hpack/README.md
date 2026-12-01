# HPACK integers and strings

Read the wire encodings for header lengths and indexes. HPACK string lengths count encoded bytes. The resulting field length depends on whether the string is compressed. [Huffman decoding](huffman/README.md) · [Field encoding](encode/README.md) · [HPACK primitive representations](https://www.rfc-editor.org/rfc/rfc7541.html#section-5)

## Contract guarantees

A successful multi-byte integer ends at the first terminating continuation byte within the wire and encoding bounds. A successful string read identifies a bounded encoded span and reports the Huffman flag from the wire.

The short length reader gives the exact width and value of a seven-bit string length encoded in up to three octets, covering every prefix emitted by the field encoder. It identifies empty, incomplete, and longer prefixes for the general reader. Exact integer values beyond those short prefixes remain an open proof obligation. [Contract](hpack.truss) · [String cases](tests/string/main.truss)

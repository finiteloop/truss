# HPACK header-block instructions

Interpret the structure of a compressed block before resolving indexes or decoding strings. Each instruction references a field, changes the table size, or carries a literal with an indexing policy. [Block decoder](../block/README.md) · [HPACK binary format](https://www.rfc-editor.org/rfc/rfc7541.html#section-6)

## Contract guarantees

Successful instructions are tied to their wire tags and stay within the input. An indexed field has a nonzero index. For literals the contract distinguishes an inline name from a name reference and bounds the encoded strings. It ties each reported Huffman flag to the string's length prefix. [Contract](hpack_representation.truss)

The provider proves exact length arithmetic through three prefix octets and uses the general integer reader for longer prefixes. [Provider](inline/inline_hpack_representation.truss) · [Width cases](tests/representations/main.truss)

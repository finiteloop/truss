# HTTP/2 server field blocks

Assemble the compressed fields of a request before decoding them. While a block is open, its CONTINUATION frames must arrive in order and without interruption. A priority stream error is deferred until the decoder can update the connection's HPACK state. [HPACK block decoding](../../hpack/block/README.md)

## Contract guarantees

Only CONTINUATION on the same stream advances a pending block. The contract proves exact placement of each appended fragment, preservation of the previous bytes and unused suffix, and retention of the opening frame's END_STREAM flag and any recorded priority error. Unrelated and rejected frames preserve storage. [Contract](server_field_block.truss) · [Live fixture](../../tests/reactor/README.md)

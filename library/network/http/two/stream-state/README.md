# HTTP/2 stream lifecycle and header order

Track each side of a stream independently. At the connection level, a split header block also constrains which frame may arrive next. The session supplies validated frames and applies transitions in wire order. When a discard leaves the connection open, the session still processes HPACK in order and accounts for discarded DATA. [Receive flow](../receive-flow/README.md)

## Contract guarantees

END_STREAM closes the sending side and reset closes both sides. The lifecycle distinguishes misuse, an already closed sending side, and disallowed local actions. While a header block is pending, the connection-wide guard accepts only CONTINUATION on that stream until END_HEADERS, even if the opening HEADERS ended its sending side. [Contract](stream_state.truss)

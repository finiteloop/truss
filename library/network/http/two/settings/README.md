# HTTP/2 peer settings

Maintain the connection policy advertised by the peer. In a valid frame, entries take effect in wire order and a repeated setting takes its last value. Unknown settings are ignored. The session tracks acknowledgements and applies initial window changes to active streams. [Outbound flow control](../flow-control/README.md) · [HTTP/2 SETTINGS](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5)

## Contract guarantees

An accepted SETTINGS frame is on stream zero and contains whole six-byte entries. An acknowledgement has an empty payload and preserves the peer state. A bad frame or entry leaves the entire prior state intact, even after earlier valid entries. Entry application limits the initial window and maximum frame size and preserves settings unrelated to that entry. [Contract](settings.truss)

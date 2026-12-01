# HTTP/2 receive flow control

Track flow credit from receipt through application consumption to advertisement. DATA uses both connection and stream credit, including the wire bytes that carry padding. Only the content is delivered to the application. [HTTP/2 flow control](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2)

## Contract guarantees

Receipt charges the exact payload length and accounts for content held by the application separately from releasable padding. Connection credit violations take precedence. If only the stream exceeds its credit, the discarded bytes are still charged to the connection. Credit is advertised only for bytes already released.

The caller supplies the current ledgers with stream-held bytes covered by the connection's buffered count. It installs restored credit when the corresponding WINDOW_UPDATE is committed. [Contract](receive_flow.truss) · [Server receive policy](../server/receive/README.md)

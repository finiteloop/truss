# HTTP

Use the client for a complete GET or HEAD exchange and the server to run one handler over HTTP/1.x and HTTP/2. Both select the HTTPS protocol during the TLS handshake. [HTTP client](client/README.md) · [HTTPS server](server/README.md)

The root contract is the HTTP/1.x framing layer. It preserves message boundaries across short reads and persistent connections. The HTTP/2 packages handle frames, streams, flow control, and header compression. Message accounting and routing have their own contracts. [HTTP/2](two/README.md) · [Message accounting](message/README.md) · [Routing](router/README.md)

Current package IDs start with `truss/network/http`. Existing versioned IDs remain available through their original Git tags. [Package compatibility](../../../docs/language/compatibility.md)

## Contract guarantees

A head can end in the middle of a receive buffer, and its final empty line can span two reads. The retained-head operation proves that completion occurs at the first `CRLF CRLF`. It copies exactly the bytes through that boundary and preserves the earlier head and the unused destination. An incomplete scan carries the exact partial delimiter into the next offer. The same first-boundary and copy guarantees apply to retained chunk-size and trailer lines under their stated buffer premises.

Request framing, routing, and chunk and trailer metadata expose deterministic projections. Parsing equal byte views with equal offsets gives equal results, and spans for targets and headers stay inside the original input. A fixed payload step consumes exactly the smaller of the available bytes and the declared remainder. A rejected response write leaves the destination untouched.

The HTTP/1 provider accepts origin-form, plain HTTP absolute-form, and the OPTIONS asterisk form. It rejects ambiguous body framing, including duplicate lengths and a length combined with transfer coding. [Contract](http.truss) · [Provider proof](http-one/package.proof) · [Split-input checks](tests/many/check.py)

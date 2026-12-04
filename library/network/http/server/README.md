# HTTPS server

Serve one application over HTTP/1.x and HTTP/2 on a shared TLS 1.3 listener. ALPN selects the protocol for each authenticated connection. Peers that omit ALPN use HTTP/1.x.

Handlers receive complete, decoded requests and return final buffered responses. The reactor keeps a request ready if delivery needs more space. A handler can leave an exchange pending while the reactor serves another peer. HTTP/1.x preserves response order for pipelined requests, and HTTP/2 uses stream and connection flow control to advance concurrent exchanges. A delivered exchange can be cancelled if its peer or stream closes. Draining stops admission and lets active exchanges finish. The reactor supports two peers, up to two active HTTP/2 exchanges per peer, and bodies up to 32 KiB.

## Contract guarantees

A ready request identifies a valid peer slot and carries nonzero generation and exchange numbers. Its message spans are ordered and within the delivered extent, and the destination suffix stays unchanged. The provider proves that publication copies the exact staged method, target, authority, field, and body bytes into those consecutive spans. A short destination reports a required extent within the service limit and preserves the entire destination. The publication step leaves the staged request and the rest of the workspace intact on this result. Cancellation reports a valid identifier. Field iteration decodes the wire lengths in the request's field section, and a rejected reply preserves the service workspace byte for byte.

Workspace initialization opens admissions. `drain` sets the admission bit for both peers and preserves every other bit of the workspace, including the peer generations and exchange state. The provider checks this flag before acquiring a new peer, and `ServiceDrained` implies the flag is set. The application owns the listener and closes it when finished. Peer authentication, readiness, and counted transport progress rely on the selected TLS provider.

An accepted reply moves a delivered exchange on the supplied peer to the staged phase. The public contract ties that slot to the exact generation and request number in the entry workspace and proves the peer's retirement bit was clear. The provider writes the encoded header and transmitted body to the selected response windows and preserves all workspace bytes outside the selected response storage, phase, flags, and response lengths.

Open proof obligations include transport-byte provenance, whole-message equivalence across receive schedules, and a lifecycle theorem linking response staging to later cancellation, retirement, and reuse. The local publication proof holds before subsequent peer progress or cancellation. General scheduler progress remains open. [Service contract](http_service.truss) · [TLS reactor](../../tls-stream/reactor/README.md)

## Interoperability

The mixed-protocol fixture serves one application on one listener. It checks absent-ALPN fallback, HTTP/1.1 pipelining, overlapping requests on both protocols, binary bodies, HEAD, stream cancellation, and graceful shutdown. It also checks that HTTP/2 sends `100 Continue` before waiting for a request body and rejects unsupported expectations with `417 Expectation Failed`. The Truss handler checks duplicate and cancelled exchange identifiers against the live provider. The checkout runner uses the pinned macOS dependencies and Go 1.24 or later. [Truss handler](tests/mixed/main.truss) · [Go peer](tests/mixed/peer.go)

```sh
sh library/network/http/server/tests/mixed/check.sh truss-bootstrap /path/to/truss-compiler
```

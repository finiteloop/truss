# HTTP client framing

Parse HTTP/1.x responses independently of the connection that carries them. The framer finds message boundaries across reads, handles informational responses, and supports fixed-length, chunked, and close-delimited bodies. It rejects ambiguous lengths and transfer coding. Applications own transport, deadlines, and content decoding. [Negotiated HTTPS client](../README.md)

## Contract guarantees

The retained-head parser selects the first complete head across reads. It copies exactly the consumed bytes and preserves the existing head prefix and unused storage. For GET and HEAD, equal head views yield equal status and framing for the same method.

Body steps charge consumed payload and framing bytes to separate budgets. The checked chunk step selects the first complete metadata line across reads and leaves a malformed or over-budget payload separator unread. Failed request writes leave their destination unchanged.

Proof fixtures establish equal payload and unread bytes across independent receive schedules for selected response profiles. The corresponding theorem for all live receive histories remains open. [Contract](http_client.truss) · [Provider proof](http-one-client/package.proof) · [Partition checks](tests/metadata-line/check.py) · [Client program](../../../../../programs/http-client/README.md)

```sh
truss test library/network/http/client/http-one --case storage-frames --case response-protocol --case request-writer
```

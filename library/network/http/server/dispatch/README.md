# HTTP/1.x request dispatch

Dispatch buffered HTTP/1.x requests with a complete Content-Length body or no body. Use the streaming request planner for chunked bodies or an interim 100 Continue response. The reply writer supports HEAD using the representation the corresponding GET would send, so the reported length remains meaningful when the body is omitted.

## Contract guarantees

A ready request identifies head, path, and body extents within the available bytes and configured limits. A pending body has a positive deficit and can still fit within the body limit. A rejection identifies an HTTP error. A failed reply write leaves the destination unchanged. [Contract](http_dispatch.truss) · [Reactor example](../request-plan/tests/reactor/README.md)

# HTTP request admission

Apply HTTP/1.x admission policy before routing or reading the request body. The planner interprets a complete head and determines body framing, expectations, and connection reuse. Applications own routing, transport, and body delivery. [Negotiated HTTP server](../README.md)

## Contract guarantees

Admission proves that the target and path lie within the request head and the body budget stays within the configured limit. Chunked requests begin with the full body budget. An oversized head yields 431. Every rejection bars connection reuse and body consumption. [Contract](http_server.truss) · [HTTP framing](../../README.md) · [Body accounting](../../message/README.md) · [Reactor example](tests/reactor/README.md)

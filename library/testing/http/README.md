# Scripted HTTP/1.x exchanges

Exercise an HTTP/1.x handler without a socket. The scripted driver uses the same framing and admission rules as the socket-facing handler. It handles fixed-length bodies and identifies chunked requests for a streaming handler. [HTTP framing](../../network/http/README.md) · [Request planner](../../network/http/server/request-plan/README.md)

## Contract guarantees

A ready request identifies the path and body within the supplied bytes and request limits. Its body end identifies the start of any following request. Pending input requires an open stream, and truncation requires EOF.

A successful write publishes the exact staged head followed by the exact body when permitted. HEAD, 204, and 304 responses publish only the head. Success preserves the unused suffix, and failure preserves the entire destination.

[Contract](http_test.truss) · [Handler example](tests/handler/main.truss)

```sh
truss test library/testing/http
```

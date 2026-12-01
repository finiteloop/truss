# HTTP/2 server request receive state

Admit incoming streams and track whether their requests can complete. The receive policy combines body-length enforcement with credit released when an application consumes DATA in the same turn. Use the underlying receive ledger when the application needs to hold data across turns. [Receive flow](../../receive-flow/README.md) · [Request body lengths](../request-body/README.md)

## Contract guarantees

Admitting a new stream advances the highest accepted stream ID. Initial headers and trailers can close a declared body only after its required extent is satisfied. Accepted DATA exposes a bounded content span and bounded credit increments. An accepted END_STREAM moves the body to a completed state and awards no stream increment. [Contract](server_receive.truss) · [Live fixture](../../tests/reactor/README.md)

## Verification

```sh
truss test library/network/http/two/server/receive
sh library/network/http/two/server/receive/check-linux.sh C0 C2 LOCAL_ARM64_BUILD_IMAGE_ID
```

# Authenticated TLS client streams

Open an authenticated byte stream to a named peer. The ARM64 macOS provider uses TLS 1.2 or 1.3 and offers HTTP/1.1. It verifies the DNS name or numeric IP address passed as the peer identity, using macOS trust or an explicitly supplied PEM CA bundle.

HTTP callers use `connect_http` to offer HTTP/2 and HTTP/1.1. Query `application_protocol` on the established stream for the result, including peers that omit ALPN. Certificate, trust, and deadline handling follow the same provider policy.

## Contract guarantees

A connect attempt always returns a stream owner for the caller to close. Each transfer reports a count bounded by the offered buffer. The provider distinguishes an authenticated peer close from an unannounced transport EOF and retires the stream after a failed send.

Connection attempts use the original deadline, including DNS fallback. System name resolution and trust evaluation are synchronous host operations. The provider checks its deadline again when they return. Rustls and the selected trust policy perform certificate and identity verification. [Contract](tls.truss) · [Native adapter qualification](../tls-stream/engine/backend/README.md#build-the-macos-adapter) · [HTTP client example](../../../programs/http-client/README.md)

```sh
truss test library/network/tls --case loopback-client
python3 -B library/network/tls/tests/check.py --compiler "$truss" --bootstrap "$bootstrap" --adapter "$adapter"
```

# HTTP/2 TLS reactor fixture

Exercise concurrent HTTP/2 requests over two TLS 1.3 connections. Independent peers verify that a blocked stream leaves room for other streams and connections to progress, that CONTINUATION and HPACK order survive fragmentation and refusal, and that credit and body counts follow the actual DATA frames. The file source cases include an unknown-length response that can finish at EOF even with no credit.

The checks rely on the approved TLS engine, serialized ownership, local certificate trust, kernel readiness, and a file that stays stable during the request. General reactor fairness and cross-task wake remain open. [Receive state](../../server/receive/README.md) · [Counted response sources](../../server/response/source/README.md)

## Run the fixture

```sh
sh library/network/http/two/tests/reactor/check.sh C0 C2 darwin
sh library/network/http/two/tests/reactor/check.sh C0 C2 linux LOCAL_ARM64_BUILD_IMAGE_ID
```

To run the fixture executable directly, supply a PEM certificate and private key, `127.0.0.1` or `::1`, and the absolute directory containing a regular file named `body`. An optional decimal byte count sets the response length. Without a count the fixture streams until EOF. The executable prints its ephemeral port and uses a shared 30-second deadline.

The runner builds the independent peer with local Go. Set `TRUSS_H2_TEST_GO` to select the executable. Set `TRUSS_RUSTLS_NATIVE_DIR` to the prepared engine and loader directory on Linux. Darwin builds the engine from locked Cargo inputs unless that variable names a prebuilt directory. Use `TRUSS_TLS_TEST_PYTHON` when the default Darwin Python lacks TLS 1.3, and `TRUSS_TLS_TEST_OPENSSL` if the certificate generator needs a different OpenSSL path. [Native fixture staging](../../../../tls-stream/engine/backend/tests/stage-native-fixture.sh)

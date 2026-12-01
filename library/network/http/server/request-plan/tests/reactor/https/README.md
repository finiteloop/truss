# HTTPS HTTP/1.1 reactor fixture

Exercise the HTTP/1.1 reactor over two TLS 1.3 connections. An independent peer checks fragmented fixed and chunked requests, exact pipelined responses, and authenticated close. It also replaces the pathname of the static file after startup and checks that the held descriptor still serves the original bytes while another peer proceeds.

The executable takes a PEM certificate path, a PEM private-key path, `127.0.0.1` or `::1`, and an absolute directory containing `asset.bin`. It prints its ephemeral port and runs until cancellation or the 30-second deadline. The runner prepares the expected file and exercises the fixture-only cancellation route while another peer has a partial request. The live checks rely on the approved Rustls engine, local readiness, and a stable file behind the held descriptor. General cross-task wake and production cancellation policy remain open. [Shared request planner](../head.truss)

## Run the fixture

```sh
sh library/network/http/server/request-plan/tests/reactor/https/check.sh C0 C2 darwin
sh library/network/http/server/request-plan/tests/reactor/https/check.sh C0 C2 linux LOCAL_ARM64_BUILD_IMAGE_ID
```

Set `TRUSS_RUSTLS_NATIVE_DIR` to the prepared engine and loader directory on Linux. Darwin builds the engine from locked Cargo inputs unless the variable names a prebuilt directory. Set `TRUSS_TLS_TEST_PYTHON` if the default Darwin Python lacks TLS 1.3. Set `TRUSS_TLS_TEST_OPENSSL` if the certificate generator needs a different OpenSSL path. [Native fixture staging](../../../../../../tls-stream/engine/backend/tests/stage-native-fixture.sh)

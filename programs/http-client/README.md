# Truss HTTP client

Fetch a single HTTP response on Apple Silicon macOS. `get` streams the decoded body to stdout. `head` prints the final response head. The peer identifies the connection and, for HTTPS, the certificate identity. The separate HTTP authority selects the virtual host.

Plain HTTP uses HTTP/1.1. HTTPS offers HTTP/2 and HTTP/1.1 during the TLS handshake and follows ALPN, with HTTP/1.x as the fallback when the peer omits ALPN. An HTTP/2 HEAD result prints the status and decoded fields in order. [HTTP client exchange](../../library/network/http/client/README.md)

## Contract guarantees

The cleartext driver selects the first complete response head across reads and retains the exact bytes that follow it. It refills only after consuming the current window. A successful body write commits exactly the corresponding consumed wire bytes. A short write records the accepted payload prefix and leaves the current wire offer uncommitted. Body delivery relies on returning reads and writes honoring their exact-prefix contracts. [Head and window proofs](wire.truss) · [Fixed and close-delimited body proofs](fixed.truss) · [Chunked body proofs](chunk.truss) · [Files contract](../../library/io/files/files.truss)

The HTTPS path uses the HTTP client exchange package. Its contract bounds status and output progress. The cleartext driver's transcript proofs apply to that driver and to the fixtures that run it over TCP or TLS. [HTTP client exchange guarantees](../../library/network/http/client/README.md#contract-guarantees)

## Build and run

Use the approved Rustls engine 1.1.0 adapter with automatic ALPN selection and the negotiated-protocol query. Run the offline engine fixture to qualify a prebuilt adapter before staging the client. [Adapter qualification](../../library/network/tls-stream/engine/backend/README.md#qualify-a-prebuilt-macos-adapter)

```sh
cargo build --locked --offline --release --manifest-path bootstrap/Cargo.toml
bootstrap="$PWD/bootstrap/target/release/truss"
work=$(mktemp -d)
TRUSS_LIBRARY_ROOT="$PWD" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin compiler
truss="$work/truss-compiler"
"$bootstrap" build compiler -o "$truss"
adapter=/path/to/approved/rustls-1.1.0/libtruss-tls-engine.dylib
mkdir "$work/app" "$work/prebuilt"
cp programs/http-client/*.truss programs/http-client/package.lock "$work/app/"
TRUSS_LIBRARY_ROOT="$PWD" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$work/app"
cp "$adapter" "$work/prebuilt/libtruss-tls-engine.dylib"
package_hash=$(shasum -a 256 "$work/app/package.lock" | cut -d ' ' -f 1)
adapter_hash=$(shasum -a 256 "$adapter" | cut -d ' ' -f 1)
printf 'truss-native-tls-engine-lock-v1\ntarget aarch64-apple-darwin\nbackend rustls\npackage-lock %s\nlibtruss-tls-engine.dylib %s\n' \
    "$package_hash" "$adapter_hash" > "$work/prebuilt/package.native.lock"
"$bootstrap" stage-native --rustls "$work/app" "$work/prebuilt" "$work/bundle"
"$bootstrap" build-native --compiler "$truss" "$work/app" "$work/bundle" http-client
"$bootstrap" verify-native --bound --package "$work/app" "$work/bundle" http-client
client="$work/bundle/http-client"
"$client" get 127.0.0.1 8080 /health 127.0.0.1:8080
"$client" head 127.0.0.1 8080 /health 127.0.0.1:8080 2000
"$client" get ::1 8080 /health '[::1]:8080'
"$client" get localhost 8080 /health localhost:8080
"$client" --tls --ca-file ./local-root.pem get localhost 8443 /health service.example
```

The final positional argument sets the timeout in milliseconds and defaults to 10,000. The application starts its request and response deadline before connecting. The TLS provider applies the same duration to its connection cutoff. The stdout destination can apply its own backpressure. Plain HTTP is the default. The target is an encoded origin path and optional query. Plain HTTP accepts a bare IPv6 peer address with an optional numeric scope such as `fe80::1%4`. In the separate HTTP Host argument, enclose an IPv6 literal in brackets, followed by the optional port. The HTTP/1.x request includes `Connection: close`. HTTP/2 maps the same authority and target to the request pseudo-fields and ends stream 1 with its request head. [Numeric IP addresses](../../library/network/ip-address/README.md) · [Request serialization](../../library/network/http/client/README.md)

For plain HTTP, hostname resolution precedes the exchange deadline and follows Darwin resolver policy. The client asks for the first address in each family, tries IPv4 first, and falls back to IPv6 when IPv4 is unavailable or its connection fails before any request bytes are sent. A connection timeout ends the exchange. Names can contain up to 253 ASCII letters, digits, dots, and hyphens. Invalid dotted numeric addresses are rejected as arguments. [Darwin DNS](../../library/network/dns/README.md)

`--tls` uses the public exchange provider over the Truss TCP and TLS connector and isolated Rustls engine. Pass `--ca-file PATH` after `--tls` to select a PEM CA bundle of up to 64 KiB. The macOS trust policy applies when the flag is absent. The peer argument supplies the certificate reference identity, while the Host argument supplies the HTTP authority. The client classifies the original peer as a DNS name, an IPv4 address, or a bare unscoped IPv6 address before connecting. TLS hostname resolution and the handshake share a deadline, which the Truss provider checks after each synchronous resolver call. [Reference identity cases](tests/reference-identity/main.truss) · [HTTPS connector](../../library/network/http/client/https/https.truss) · [Native adapter qualification](../../library/network/tls-stream/engine/backend/README.md#build-the-macos-adapter)

The HTTP/1.x path streams bodies through a reusable 4 KiB read buffer. It limits one response head to 16 KiB, one chunk metadata line to 1 KiB and total chunk metadata to 1 MiB. The HTTP/2 path reads one frame payload of up to 16 KiB at a time, caps each encoded field block and decoded header list at 16 KiB, and returns flow credit for DATA after publishing the decoded payload. Both paths cap decoded body bytes at 64 MiB and informational responses at eight. [HTTP/1.x framing](../../library/network/http/client/http-one/README.md) · [HTTP/2 field handling](../../library/network/http/client/README.md)

## Exit status

| Exit | Meaning |
| --- | --- |
| 0 | Complete response with a status below 400 |
| 2 | Invalid arguments |
| 3 | Name resolution, connection, transfer, or clock failure |
| 4 | Exchange deadline expired |
| 5 | Malformed or unsupported response |
| 6 | Response limit exceeded |
| 7 | Peer closed before the response was complete |
| 8 | The host returned an error writing stdout |
| 9 | Complete response with a status of 400 or higher |
| 10 | TLS certificate chain or peer identity verification failed |

Diagnostics go to stderr. If a response fails after a body prefix has been written, that prefix remains in stdout. With default signal handling, writing to a closed stdout pipe terminates the process with `SIGPIPE`. Check the process status before using the output.

## Proof coverage

Head assembly proves exact prefix copying and unread suffix retention across arbitrary adjacent offers, including a split delimiter. The paired head fixtures compare GET and HEAD classification and run through the next message; live qualification covers coalesced or fragmented reads over IPv4, IPv6, and TLS. [Head assembly](tests/head-assembly/main.truss) · [Paired classification](tests/fixed-response/live-admitted-pair.truss) · [Live two-response fixture](tests/fixed-response/live-two-responses.truss)

For fixed-length and close-delimited bodies, independent schedules admitted against the same immutable wire with full writes and common clean EOF agree on terminal result, output, and first unread offset. Separate cases check short acknowledgments, transport termination, budget edges, and retention of a following response. The no-body path preserves the unread window, and the paired fixture places another response after each representative HEAD, 204, and 304 head. [Contiguous composition](tests/fixed-response/contiguous-composition.truss) · [Fixed-body split proof](tests/fixed-response/main.truss) · [Short writes](tests/fixed-response/delivery.truss) · [No-body handoff](tests/fixed-response/no-body-response.truss)

For chunked bodies, the shipping driver relates decoded metadata and the exact unread bytes to its captured wire history. Paired fixtures check two schedules under ordered exact-prefix reads, a common terminal event and a common writable prefix. The logical first unacknowledged payload byte agrees after a short write even if the physical unread windows differ. Live fixtures admit actual read and write results against the modeled wire and output prefix, including failure and truncation cases. The remaining obligation is to derive agreement of the whole shipping chunk loop with the model on terminal status, acknowledged output, and committed offset under exact-prefix receives, common EOF, and full writes. [Shipping chunk proof](chunk.truss) · [Paired chunk proof](tests/fixed-response/paired-chunk-body.truss) · [Complete scripted receives](tests/fixed-response/chunk-live-transport.truss) · [Live transport admission](tests/fixed-response/live-admitted-wire.truss) · [Receipt composition](tests/fixed-response/composition.truss)

Handoff fixtures prove that bytes following the committed body boundary supply the exact prefix of the next head. Cases include prefetched bytes, two chunked responses, a short second-body write, and a truncated second head. Rejection cases check stale input origins, altered wire bytes, and changed output limits. [Body handoff](tests/body-handoff/main.truss) · [Scripted next head](tests/fixed-response/chunk-next-head.truss) · [Captured handoff](tests/fixed-response/chunk-history-handoff.truss) · [Continuous paired receives](tests/fixed-response/chunk-follow-receives.truss) · [Two-message fixture](tests/two-messages/main.truss)

The managed replay exercises the published TLS provider proof, Truss fixtures, and live checks. Managed native builds check the caller proofs when building the executable. The temporary candidate build supplies no retained caller receipt for standalone replay. [Transport proof check](tests/check-transport.py) · [Test suite](package.tests) · [Head and output checks](tests/check-head-assembly.py)

## Test

```sh
truss test programs/http-client --case head-assembly
truss test programs/http-client --case fixed-response --case fixed-response-replay
python3 -B programs/http-client/tests/check.py --compiler "$truss" --bootstrap "$bootstrap" --adapter "$adapter" --replay
```

The loopback suite checks exact request bytes, streamed binary bodies, informational responses, early EOF, rejection, and deadlines. It exercises IPv4, IPv6, and hostname connections. The TLS cases use a controlled CA root and a mismatched certificate for the requested Host authority to check that the peer identity remains independently verified. The independent verifier checks the linked Darwin TCP, DNS, and TLS adapters under their reported ABI and host assumptions.

The independent Go fixture checks dual and single-protocol ALPN offers, absent ALPN, repeated HEAD fields, flow control across the receive window, and the client's wait for the peer to grant its first stream. Use Go and Python with TLS 1.3 support. Pass the buffered fixture as a second argument to also check short head and body destinations and HTTP error responses. Build it with the managed native steps above. [Buffered fixture](../../library/network/http/client/exchange/tests/buffered/)

```sh
sh programs/http-client/tests/http-two/check.sh "$client" "$buffered_client"
```

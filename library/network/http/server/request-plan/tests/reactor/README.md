# HTTP/1.1 reactor fixture

Run a live two-peer server to check that one HTTP/1.1 connection can continue while another has a partial request, a blocked upload, or an undrained response. The peer compares complete response bytes for pipelined requests, fixed and chunked binary bodies, HEAD, and conditional and ranged file responses. A counted pipe sink checks backpressure and exact uploads before the application publishes a reply.

The fixture creates and removes its local file and uses the held file descriptor for later reads. The source checks cover request and body accounting, publication bounds, and generation-checked readiness. The live checks assume local kernel readiness, counted host reads, and a stable backing file. [Chunked request bodies](../../../chunked/README.md) · [Wakeup API](../../../../../tcp/reactor/README.md) · [HTTPS fixture](https/README.md)

## Run the fixture

Use a writable `/private/tmp` on Darwin or `/tmp` on Linux. Pass a cached ARM64 Debian image ID to run the Linux binaries with networking disabled. Omitting the image runs source replay and linked verification only.

```sh
sh library/network/http/server/request-plan/tests/reactor/check.sh aarch64-apple-darwin C0 C2
sh library/network/http/server/request-plan/tests/reactor/check.sh aarch64-unknown-linux-gnu C0 C2 "$local_arm64_image_id"
```

[Contributor guide](../../../../../../../CONTRIBUTING.md)

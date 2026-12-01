# TLS engine boundary

Run TLS over ciphertext and plaintext supplied by the caller. The adapter owns the TLS session. A transport owns the socket, readiness, deadlines, and partial transfers. The Rustls implementation supports explicit PEM trust, and its macOS HTTP client profile can use system trust.

## Contract guarantees

The transfer operations bound accepted or produced counts by the supplied view. A successful ciphertext feed accepts the entire offer. Each returned session has an owner to close, including sessions from rejected configurations.

Authentication, cryptographic operations, randomness, and queue contents rely on the selected engine. The linked check binds the approved native image and its three foreign operations. System trust evaluation may call OS certificate services, so its latency is a premise of the transport's deadline policy. [Contract](tls_backend.truss)

Package locks that select `truss/network/tls-stream/engine/backend/rustls@1.1.0` require an adapter built or requalified for that release. The adapter must support automatic HTTP negotiation through ALPN configuration value 5 and report the selected protocol through operation 14. Use the matching adapter and package lock when staging an image.

## Configuration

`open` takes a 12-byte header followed by exactly two counted fields. The header contains a role byte, an ALPN byte, two zero bytes, and two big-endian `UInt32` field lengths. The first field is nonempty. The whole configuration may contain at most 262,144 bytes.

The [Truss configuration provider](../configuration/configuration.truss) translates typed profiles and protocols into this format. Its proof bounds the written extent, preserves the suffix, and preserves the entire destination when configuration is rejected. A replacement engine can bind the same `TlsBackend` contract without changing this codec or the transport.

| Role | First field | Second field |
| --- | --- | --- |
| 1, TLS 1.3 client | DNS or numeric IP reference identity | Explicit PEM roots |
| 2, TLS 1.3 server | PEM certificate chain | One PEM private key |
| 3, compatible HTTP client | DNS or numeric IP reference identity | Explicit PEM roots or an empty field for macOS system trust |

ALPN values 0, 1, 2, and 3 mean none, `http/1.1`, `h2`, and `postgresql`. The selected protocol must match. Role 3 uses value 4 for `http/1.1` with an optional selection. Value 5 enables automatic HTTP negotiation for all three roles. It offers `h2` first, then `http/1.1`, and permits an absent selection. Role 3 enables TLS 1.2 and 1.3 and requires a verified identity and root chain. Servers request no client certificate. Resumption and early data are disabled for these profiles.

Use `start_server` to prepare an independent session for an accepted stream from the listener's parsed server credentials. A rejected template yields an inert session. Each returned session remains valid after the template closes. Use `abort` to release the engine immediately through a mutable loan. The owner becomes inert and still requires `close`.

The server session set holds the parsed credentials and two independent peers. A reactor selects the peer by slot and manages its own sockets, readiness, and generation checks. Aborting one engine slot leaves the other peer usable, and the empty slot can accept a fresh handshake.

## Operations

Every call returns a status and a value. Operations with nonempty views require up to 16,384 initialized bytes. Output operations write only their reported prefix. Feed takes complete custody of the offered ciphertext on success. A loopback driver can consume output directly. A socket driver previews the engine's queue and acknowledges only the prefix accepted by the socket. The unacknowledged suffix remains available on the next preview.

| Operation | Successful value |
| --- | --- |
| 1, feed ciphertext | Full input view length |
| 2, emit ciphertext | Ciphertext bytes written |
| 3, offer plaintext | Plaintext bytes accepted |
| 4, read plaintext | Plaintext bytes written |
| 5, query state with an empty view | State bits |
| 6, mark transport EOF with an empty view | Zero |
| 7, queue `close_notify` with an empty view | Zero |
| 8, preview ciphertext | Ciphertext bytes copied |
| 9, acknowledge prefix using view length | Zero |
| 10, remember a plaintext offer up to 4,096 bytes | Zero |
| 11, compare a retry with the remembered plaintext | Zero |
| 12, clear a remembered offer with an empty view | Zero |
| 14, query authenticated ALPN with an empty view | 0 absent, 1 `http/1.1`, 2 `h2`, 3 `postgresql` |

The state bits are 1 for engine wants ciphertext, 2 for pending output ciphertext, 4 for accepted handshake, 8 for pending plaintext, 16 for peer `close_notify`, and 32 for transport EOF. The first bit guides socket reads. The engine can still consume already staged ciphertext while handshake output is pending. Drain pending plaintext before feeding additional ciphertext. Before publishing an authenticated stream, drain and send pending handshake output. Deliver pending plaintext before reporting the terminal state. Drain and send any queued `close_notify` before closing a healthy transport.

Status values are 0 success, 1 would block, 2 invalid argument, 3 protocol failure, 4 identity rejected, 5 trust rejected, 6 version rejected, 7 ALPN rejected, 8 authenticated peer close, 9 truncated transport, and 10 handshake pending. A non-success status carries a zero value. Contradictory or unknown foreign reports become protocol failures.

When Rustls queues a fatal protocol alert, the state query reports only pending ciphertext. The transport can send the alert within the original deadline, then the engine reports the saved rejection. Handshake admission, input, and application I/O remain rejected during the drain. A local policy rejection ends the handshake immediately. [Engine state and alert handling](rustls/native/src/session.rs)

## Build the macOS adapter

Use the pinned Cargo lock in the Rustls provider's `native` directory. Prepare its dependencies once, then build offline.

```sh
cargo rustc --locked --offline --release --manifest-path rustls/native/Cargo.toml -- \
  -C link-arg=-Wl,-install_name,@loader_path/libtruss-tls-engine.dylib \
  -C link-arg=-Wl,-current_version,1.0.0 \
  -C link-arg=-Wl,-compatibility_version,1.0.0 \
  -C link-arg=-Wl,-dead_strip_dylibs \
  -C link-arg=-Wl,-fixup_chains
```

The release module exports exactly `truss_tls_engine_open`, `truss_tls_engine_call`, and `truss_tls_engine_close`. The native bundle uses the installed name `libtruss-tls-engine.dylib`. Verify the artifact and its matching package and native locks with the managed linker before use.

Pass the approved adapter and its `package.native.lock` together to `truss stage-native --rustls PACKAGE PREBUILT_DIRECTORY BUNDLE_DIRECTORY`. Staging checks the adapter digest, the package lock identity, and the loader graph before publishing the directory. The lock is an input from artifact qualification.

Run [the macOS engine fixture](tests/loopback/check-macos.sh) with the two compiler executables. It uses committed local credentials and checks a fragmented handshake, wrong identity, required and optional ALPN, rejection of early plaintext, exact transfer, and the difference between `close_notify` and truncation. The macOS system trust case rejects the fixture’s private root. The fixture drives the same Truss package through both managed link paths without a network peer.

### Qualify a prebuilt macOS adapter

From the checkout root, point the fixture at the directory containing the candidate `libtruss-tls-engine.dylib`.

```sh
TRUSS_RUSTLS_NATIVE_DIR=/path/to/approved/rustls-1.1.0 \
    sh library/network/tls-stream/engine/backend/tests/loopback/check-macos.sh \
    truss-bootstrap /path/to/truss-compiler
```

The fixture checks operation 14 before and after authentication and verifies the selected protocol for `h2`, `http/1.1`, and absent ALPN. This qualifies the supplied artifact before you stage an application. [ALPN cases](tests/loopback/main.truss)

## Build the Linux adapter

Build the same pinned Cargo package on the target architecture using `cargo rustc --locked --offline --release -- -C link-arg=-Wl,-soname,libtruss_tls_engine.so.1`. Supply the resulting library under its SONAME with the target's `libgcc_s.so.1`, `libc.so.6`, and dynamic loader. ARM64 uses `ld-linux-aarch64.so.1` and amd64 uses `ld-linux-x86-64.so.2`. The managed linker checks architecture, artifact digests, and the loader dependency graph.

Use the 1.1.0 adapter in the [Linux interop fixture](../../tests/openssl/README.md) to qualify the image and its loaders against the target lock.

For an approved ARM64 bundle, `package.linux-native.lock` starts with `truss-linux-rustls-engine-lock-v1`, the `target` record, and the SHA-256 `package-lock` record for the tracked target lock. The four `artifact NAME SHA256` records follow in the order engine, GCC runtime, libc, and loader. Use the bundle's loader and library path when running the fixture on Linux.

```sh
truss-bootstrap build-native --linux-tls-engine --target aarch64-unknown-linux-gnu PACKAGE BUNDLE loopback
truss-bootstrap verify-native --linux-tls-engine --target aarch64-unknown-linux-gnu PACKAGE BUNDLE loopback
BUNDLE/ld-linux-aarch64.so.1 --library-path BUNDLE BUNDLE/loopback
```

To qualify a self-hosted image, pass `--compiler SELF_HOSTED_COMPILER` before `--linux-tls-engine` to both commands. Verification regenerates and seals the self-hosted image and compares all its bytes. Add `--replay-only` after an initial proof-producing build. Both compiler stages ran the ARM64 and amd64 fixtures with the pinned loaders. The amd64 run used x86 translation on ARM64.

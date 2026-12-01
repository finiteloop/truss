# HTTP/2 server send state

Keep the response cursor and flow credit synchronized with completed transport writes. The transport retains each frame's identity and serialized bytes until it accepts the whole frame.

## Contract guarantees

A commit requires the complete frame header and payload. Committing DATA advances the body cursor and debits both windows by exactly its payload length. Committing HEADERS preserves credit. An unknown-length response at EOF can finish with empty DATA, leaving the cursor and both windows unchanged even when stream credit is zero or negative. [Contract](server_send.truss) · [Counted response sources](../response/source/README.md)

## Verification

```sh
truss test library/network/http/two/server/send
sh library/network/http/two/server/send/check-linux.sh C0 C2 LOCAL_ARM64_BUILD_IMAGE_ID
```

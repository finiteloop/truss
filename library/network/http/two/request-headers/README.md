# HTTP/2 request headers

Validate decompressed fields before routing a request. The provider enforces pseudo-header order and the HTTP/2 restrictions on field names and values. Ordinary requests and CONNECT have distinct forms, and extended CONNECT is outside this profile. [HPACK block decoding](../hpack/block/README.md)

## Contract guarantees

Each accepted field consumes one slot and exactly its name and value lengths plus 32 bytes. Accepted fields stay within both budgets, and a pseudo-header cannot be accepted once regular fields begin. Rejection yields no replacement state.

Completion for an ordinary request requires a method, scheme, and path, with an asterisk path permitted only for OPTIONS. CONNECT requires an authority with a port and omits the scheme and path. [Contract](request_headers.truss)

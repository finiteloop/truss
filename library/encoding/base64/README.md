# Base64

Turn binary data into ASCII using the standard Base64 alphabet and padding. Decoding accepts canonical groups, including empty input, and rejects whitespace, incorrect padding, and nonzero pad bits. [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648.html#section-4)

## Contract guarantees

On success, encoding gives the exact padded length and decoding gives the exact length implied by the encoded extent and terminal padding. Malformed input or insufficient space leaves the destination untouched. The decoder proves that each one-, two-, or three-byte output from its packing step is the high part of four decoded sextets in order. The native suite checks complete results against standard vectors. Connecting the alphabet and padding checks to the exact public result across all groups remains open.

[Contract](base64.truss) · [Native and replay cases](package.tests)

```sh
suite=library/encoding/base64
truss test "$suite"
truss-bootstrap test "$suite"
```

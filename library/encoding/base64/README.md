# Base64

Turn binary data into ASCII using the standard Base64 alphabet and padding. Decoding accepts canonical groups, including empty input, and rejects whitespace, incorrect padding, and nonzero pad bits. [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648.html#section-4)

## Contract guarantees

On success, encoding gives the exact padded length. Decoding gives the exact length implied by the encoded extent and terminal padding. Its public contract relates each input quartet to its destination bytes using the standard Base64 alphabet. The equalities for padded quartets also require zero pad bits. Malformed input and insufficient space leave the destination untouched. The native suite checks complete results against standard vectors.

[Contract](base64.truss) · [Native and replay cases](package.tests)

```sh
suite=library/encoding/base64
truss test "$suite"
truss-bootstrap test "$suite"
```

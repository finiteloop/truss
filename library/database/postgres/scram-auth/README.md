# PostgreSQL SCRAM-SHA-256 credentials

Derive the proof a client sends and the signature it expects back from the server. Supply the prepared password, parsed challenge, and exact authentication transcript for this exchange. Treat the server as authenticated only after its verifier matches the expected signature.

## Contract guarantees

Derivation checks the caller’s budgets and preserves both destinations on failure. On success, it preserves the bytes after the encoded client proof and raw server signature. Both verifier comparison outcomes establish a 44-byte input with precisely one terminal padding byte, the shape for a 32-byte signature.

The provider proof checks every byte of the decoded signature comparison, including exact equality on a match. The Base64 contract now relates every quartet of the supplied verifier to its decoded bytes, including terminal padding. Composing those two guarantees in the public verifier contract remains open, along with complete transcript-bound credential derivation and a hardware timing audit. Native tests check the composed credentials against the SCRAM-SHA-256 reference exchange. [Contract](postgres_scram_auth.truss) · [Base64 guarantees](../../../encoding/base64/README.md) · [Tests](package.tests)

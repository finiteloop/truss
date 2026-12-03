# Strict UTF-8

Validate UTF-8, read one scalar at a byte offset, or encode a scalar into a counted buffer. Strict UTF-8 excludes overlong forms, surrogates, and code points above U+10FFFF.

## Contract guarantees

A successful scalar read establishes the exact Unicode value and the next byte offset. Rejection of malformed or truncated input leaves the offset at the start of the rejected scalar. The width-specific writers prove exact spellings for multibyte scalars. The general encoder preserves the destination on failure.

The shipping `validate` contract proves that every byte before the reported offset belongs to a strict scalar in the input view. On success, this covers the entire input. On rejection, the contract proves that no complete strict scalar starts at the reported offset. For a recognized lead with enough bytes available, it identifies the applicable continuation or range violation. For a validated prefix of length `n`, the provider proves at least `ceil(n/4)` and at most `n` successful scalar reads, with one additional read on rejection.

The whole-input test checks that callers can use the published coverage clause and compares the shipped validator against the checked traversal and the streaming validator at every two-offer split of the fixture inputs. A universal proof linking the shipping streaming chunk loop to the checked partition fold remains open.

[Contract](utf8.truss) · [Checked traversal](tests/whole-input/validation.truss) · [Streaming scalar proof](tests/whole-input/stream-proof.truss) · [Streaming UTF-8](../streaming-utf8/README.md)

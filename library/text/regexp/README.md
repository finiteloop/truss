# Regular expressions

Search strict UTF-8 text for a pattern. Matches are byte ranges at scalar boundaries. The earliest start wins, and at that start the longest match wins. Search checks the full input for malformed UTF-8, including text after a match.

## Contract guarantees

Compilation establishes a bounded program extent and diagnostics use byte offsets. Failed compilation can leave partial data in the program buffer. A reported match has ordered endpoints at an ASCII byte, a valid UTF-8 lead byte, or the end of the input. A malformed UTF-8 diagnostic bounds the offset and identifies a non-ASCII byte. Program storage and search scratch are caller-owned. A scratch-capacity error proves that fewer than eight scratch words per instruction were supplied. Keep the compiled prefix intact for repeated searches.

Native cases check leftmost-longest matching and scalar boundaries. Equivalence of the compiled automaton to the grammar, completeness of match and no-match results, whole-input validation, and the per-boundary work bound remain open proof obligations.

## Pattern syntax

Patterns support alternation, grouping, `*`, `+`, `?`, whole-input anchors, character classes, and scalar ranges. A dot matches any scalar, including a newline. `\d` and `\s` use Unicode 16.0.0 decimal digits and whitespace. The grammar excludes backreferences, lookaround, and counted repeats.

[Contract](regexp.truss) · [Native and replay cases](package.tests)

```sh
truss test library/text/regexp
```

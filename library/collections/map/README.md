# Generic map

The generic operations admit integers, booleans, and payload-free enum keys
with copyable values. Within a valid live prefix, `find` returns the first
equal key and a miss from `find` or `lookup` proves absence. A successful
`insert` either replaces the first equal key or appends an absent key at the
next spare slot. It stores the supplied key and value and preserves every other entry.
A rejected insertion preserves all entries and the supplied length.

The integer lookup also proves the exact value returned. Relating a generic
`lookup` result to the first matching entry remains open. Its result contains
only `Value`, so the proof needs an erased index witness or an existential
relation that binds the returned value to the selected entry.

[Contract](map.truss) · [Provider proof](inline/package.proof)

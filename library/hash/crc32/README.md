# CRC-32 and CRC-32C

Compute a rolling 32-bit checksum over bytes. Use IEEE CRC-32 for gzip and ZIP, or Castagnoli for CRC-32C. Start at zero and carry the returned checksum between chunks, keeping the polynomial fixed.

## Contract guarantees

An empty chunk leaves the checksum unchanged. For either named update, the same starting checksum and the same input bytes give the same result.

[Compare partitions](crc32.truss) gives the checksums for the same input offered as one slice and at the requested cuts. The provider proves that both results match using the fold, initial state, and final complement used by the named updates. Repeated cuts are allowed. A cut outside the unconsumed input is skipped, and the final suffix is always included.

The partition fixture also checks the results against repeated public updates and standard vectors. A proof of general correspondence with the polynomial definition remains open.

[Contract](crc32.truss) · [Partition fixture](tests/partition/main.truss) · [Native and replay cases](package.tests)

```sh
truss test library/hash/crc32
```

On arm64 macOS, run `sh library/hash/crc32/check-partition.sh truss-bootstrap truss` for the partition check.

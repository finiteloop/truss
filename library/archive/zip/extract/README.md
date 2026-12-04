# Rooted ZIP extraction

Extract regular files from a classic ZIP or ZIP64 archive beneath an existing directory. The provider checks names, conflicting entries, and member data before it opens the root. It accepts at most 32 members and eight name components per member, subject to the caller’s tighter limits. Supply a scratch buffer large enough for the biggest decoded member. [Archive path policy](../../path/README.md)

## Contract guarantees

The report distinguishes successful preflight from validation failure with `validated`. The planned member and byte totals are bounded by the caller’s budgets. A failed preflight has zero planned and acknowledged totals and performs no host writes. Publication walks the admitted plan in directory order. After a host failure, the acknowledged totals describe the completed prefix. If publication is uncertain, the current file can be visible and is omitted from those totals.

Before publication, the provider resolves each plan row's retained central-directory offset to its local header. A checked, read-only pass proves that every header starts before its payload, every payload ends at or before the central directory, and every pair of distinct plan rows has disjoint local-record intervals. The interval includes the local header even when the payload is empty. Publication uses those same validated spans and checks each against the retained entry and its recovered header. Preflight checks names, overlaps, and decoded data in directory order.

Exact DEFLATE byte correspondence across both decode passes remains open.

Publication uses a staging file in the destination directory and refuses existing destinations. Supply a trusted absolute root with one terminal NUL and existing parent directories. The guarantee depends on stable directory ancestry and cooperating writers that leave the destination and reserved `.truss-archive-stage` name alone. Host filename equivalence and whole-archive atomicity are outside this model. [Public contract](rooted_zip.truss) · [Native verification](check-native.sh)

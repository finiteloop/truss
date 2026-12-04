# 10. Proving a contract

A proof of a straight-line function often follows directly from the code and its preconditions. At a loop, the checker needs a statement it can use on every iteration. The invariant describes what the loop has accomplished so far. A decreasing measure accounts for how much work remains.

[Bounded claims](#reason-about-bounded-indices) · [Storage contents](#prove-what-storage-contains) · [Models and lemmas](#reuse-proof-definitions) · [Order and membership](#prove-order-and-membership) · [Byte processing](#prove-properties-of-byte-processing) · [Byte histories](#track-byte-contents-across-calls)

## Prove a prefix copy

Create a package and save the example below as `main.truss` in that directory.

```sh
work=$(mktemp -d)
printf '%s\n' 'package "copy-prefix" {}' > "$work/package.truss"
```

```truss
function copy_prefix(input: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> UnsignedWord
    effects { read(input), write(output) }
    requires input.len <= output.len
    ensures result == input.len and same_bytes(output, 0, old(input), 0, result)
    terminates
{
    let mutable copied: UnsignedWord = 0
    while copied < input.len
        invariant copied <= input.len and same_bytes(output, 0, old(input), 0, copied)
        decreases to_natural(input.len) - to_natural(copied)
    {
        output[copied] = input[copied]
        copied = copied + 1
    }
    copied
}

function main() -> UInt8 {
    let input: [UInt8; 3] = [12, 34, 56]
    let mutable output: [UInt8; 4] = [0, 0, 0, 99]
    let count = copy_prefix(&input, &mutable output)
    if count == 3 and output[0] == 12 and output[1] == 34 and output[2] == 56 and output[3] == 99 {
        0
    } else { 1 }
}
```

```sh
truss lock "$work"
truss check "$work"
truss run "$work"
```

`same_bytes(output, 0, old(input), 0, copied)` says that the first `copied` bytes of the output agree with the first `copied` bytes of the input on entry. The proof uses the same statement at three points.

1. **Before the loop.** `copied` starts at zero. The empty prefixes agree.
2. **After each iteration.** The guard and the capacity precondition give `copied < input.len <= output.len`, so both accesses are valid. The assignment extends agreement by one byte. The increment also reduces `input.len - copied`, a quantity the bound keeps nonnegative.
3. **After the loop.** The guard is false, so `copied >= input.len`. The invariant supplies the other inequality, yielding equality. Substituting that count into the invariant proves the postcondition.

`main` checks that byte `99` survives in this particular call. The postcondition in `copy_prefix` describes only the copied prefix and the returned count. A caller that needs a guarantee about the suffix would need a statement covering that range.

## Read a failed obligation

Replace `output[copied] = input[copied]` with `output[copied] = 0` and run
`truss check "$work"`. Both compilers report that the loop invariant
fails after an iteration. The next output byte could differ from the
input byte. Restore the original assignment to make the proof pass again.

When a loop has several `invariant` clauses, the self-hosted checker
prints the first clause it cannot establish on the failing path. Put
the bound and the prefix equality on separate `invariant` lines to see
which clause fails. Loop entry, invariant preservation, and the
nonnegativity and strict decrease of the measure have distinct diagnostics.

Use `proof { assert ... }` to check an intermediate fact where you expect
it to hold. The checker uses the facts available at that point and erases
the assertion before execution. For checks that exercise particular
inputs or host behavior, see [Testing Truss programs](12-testing.md).

## Reason about bounded indices

### Instantiate a bounded claim

`forall(index, end, predicate)` says that the predicate holds for every
integer index from zero up to, and excluding, `end`. Choose a fresh name
for the index. A nonpositive bound gives an empty domain.

An affine predicate can use integer comparisons with constant coefficients,
Boolean literals, and conjunctions with `and`. Bounds, witnesses, and
comparisons can use scalar values and lengths, including entry values
such as `old(start)`. In `old(rows[index].key)`, the current index selects
a row from the entry snapshot.

```truss
function width(extent: UInt64, start: UInt64) -> UInt64
    requires start <= extent
    ensures forall(index, result, old(start) + index < extent)
    terminates
{
    extent - start
}

function read_at(input: &Slice<UInt8>, start: UInt64, witness: UInt64) -> UInt8
    effects { read(input) }
    requires start <= input.len
    terminates
{
    let extent = input.len
    let count = width(extent, start)
    if witness >= count { return 0 }
    proof { assert instantiate(index, count, start + index < extent, witness) }
    input[start + witness]
}
```

The `instantiate` assertion checks that the witness belongs to the stated range and that the bounded claim holds. The resulting comparison gives `read_at` the bound needed for its access. The binder and assertion erase from executable code.

On a nonempty interval, an affine comparison holds everywhere if it holds at both endpoints.

### Use two quantified indices

Pairwise distinctness of initialized bytes is a predicate on two ranks.
The outer witness fixes the upper rank. The inner witness must then fit
the range below that rank.

```truss
function distinct_at(s: &Slice<UInt8>, upper: UInt64, lower: UInt64) -> UInt8
    effects { read(s) }
    requires lower < upper and upper < s.len
    requires forall(i, s.len, forall(j, i, s[j] != s[i]))
    ensures s[lower] != s[upper]
    terminates
{
    proof { assert instantiate(i, s.len, forall(j, i, s[j] != s[i]), upper, lower) }
    0
}
```

A quantified hypothesis describes the contents at its observation point.
After a write, an entry observation still refers to the original contents.
A fact about those contents can justify a current read when the checker
establishes equality at the selected index. The wrapped probe example
uses this rule to retain reachability facts through a write to a vacant
cell. [Circular probe proof](../../library/collections/circular-probe/README.md)

### Give an index as a witness

`exists(index, end, predicate, witness)` checks `0 <= witness < end` and the predicate at that exact witness. This form lets a public contract identify a returned index and say what a client can read there. Its predicate can compare indexed integer elements at affine subscripts. The checker also checks each accessed sequence's bounds at the chosen witness.

```truss
ensures match result {
    Some(found) => exists(index, source.len, source[index] == key, found),
    None => true,
}
```

The Bytes contract includes this guarantee for `find_byte`. In the successful result arm the caller can use both the index bound and the matching byte, including on a subslice. The runtime search also exercises missing and empty inputs. [Bytes contract](../../library/memory/bytes/bytes.truss)

An entry witness such as `exists(index, used, old(entries[index].key) == key, result.index)` evaluates the supplied `result.index` and reads that position in the input's entry snapshot. The checker establishes that the witness fits both `used` and the entry extent. [Map contract](../../library/collections/map/map.truss)

The right side of an entry witness can read a live sequence at an explicit index. The claim `exists(row, old(rows.len), old(rows[row].offset) == next.rows[next.index].offset, next.index)` compares the entry and returned offsets at `next.index`. The checker verifies the initialized extent of each read.

#### Prove uniqueness with package lemmas

The `WordCounts` package defines `rows_unique(rows, bytes)` over immutable snapshots of the rows and byte arena. Each row must name an in-bounds window, and its spelling must differ from every earlier row. Its `key_absent` predicate says that no row names the offered spelling.

The `append_unique_row` lemma establishes uniqueness after adding a new row. Its premises include uniqueness before the append, absence of the new key, and the relevant row and byte preservation facts. A count-only update can prove that the window contents stayed the same. A caller can use the checked `unique_match` lemma to show that two witnesses for the same spelling name the same row. [WordCounts models and lemmas](../../library/collections/word-counts/word_counts.truss)

### Read bounded sequence windows

The sequence form compares an integer element or field at the bound index with an affine threshold independent of that index, or with the bound index itself. For example, `forall(prior, index, entries[prior].key != key)` says a scan has ruled out a match in every visited slot. The checker establishes the sequence extent and reasons about a fresh arbitrary index. The previous prefix and the just-checked element cover the prefix after each iteration. At a returned match, the same invariant establishes that every earlier slot has a different key.

Use a sequence universal as a positive precondition, postcondition, invariant, or assertion. A caller can instantiate the clause after checking that a witness lies in the prefix. Subslice bounds refer to the view, and the proof relates them to the backing sequence. Each quantified fact refers to a particular content version. The checker preserves it when the entire prefix is disjoint from a write. Use `old(entries[prior].key)` in the comparison to select the entry version of a parameter. The bound and witness still use their normal scope. [Map contract](../../library/collections/map/map.truss)

For example, `forall(row, occupied, slots[row].next <= row)` rules out
forward links and cycles when zero represents no link and a positive
link encodes a row plus one. The binder refers to the view. For a
subslice, row zero starts at the subslice's backing offset, so a
claim about one view does not establish the same indexed comparison
for a shifted view. Instantiation uses the witness relative to the
view that established the fact.

A universal over a contiguous window of current contents can use
`forall(index, count, values[start + index] > 0)`. The offset is an affine
expression independent of the binder, and the checker establishes that the
window fits the sequence. `instantiate` takes a witness relative to the
window's start. A comparison with `index` also uses the relative index.
The shifted form supports integer elements and a single integer record field.
Use either a contiguous offset or the byte stride syntax in one subscript.

A byte sequence can use a fixed positive stride at the bound index, as in `forall(row, rows, prefixes[22 * row] <= 20)`. For a nonempty claim, the last sampled position `22 * (rows - 1)` must be within the view. The same form with `instantiate` reads the byte at the witness's sampled position. A write can preserve the prefix when it is checked to avoid every sampled position, including a write to the gap between two samples.

## Match a tagged payload

A postcondition can match the result and then match an enum payload bound in one of its arms. Each match covers all variants of its own enum. The outer arm establishes which payload is active, and the inner arm can name its tag's fields. A caller can use those field facts after matching the corresponding tags in executable code. [Nested error example](../../bootstrap/tests/fixtures/nested-result-proof/main.truss)

A postcondition can also match an enum field of the returned record, as in `match result.status { Ready => ..., Waiting => ... }`. A path can descend into a nested record or a record bound by an active result arm. Both compilers check each variant's payload at its declared field offset. This form selects returned data and stays within postconditions. [Returned record example](../../bootstrap/tests/fixtures/result-field-match/main.truss)

A tagged payload can contain initialized scalar storage. An arm can give its initialized length and then assert a point such as `grown[old(owner.len)] == byte` to describe an append. A matched caller can use the checked point. Writes to provably different indices preserve it, while replacing that point requires fresh evidence for its value. [Tagged storage example](../../bootstrap/tests/fixtures/tagged-storage-point/main.truss)

A checked adapter can give one outcome of an imported operation its own
result arm. The ScalarMap caller puts replacement in the outer success arm
and carries append and failure payloads through the two inner arms. The
adapter checks the old row witness and both retained ranges against the
public `put` contract. The caller establishes that its retained witness
and the replaced index differ, then proves the ordering needed by each
range. [ScalarMap replacement caller](../../library/collections/scalar-map/tests/indexed/generic-put/fixture.truss)

## Prove what storage contains

### Compare byte windows

A checked byte window also proves equality of individual reads at aligned
positions within it. For example, if `index < count` and
`same_bytes(output, at, input, start, count)` holds, a proof can assert
`output[at + index] == input[start + index]`. The checker associates each
read with its observed backing contents. A fresh read of an overwritten
byte needs a matching equality for the resulting contents.

A function or model lemma can require a positive `same_bytes` conjunct.
At the call, the checker establishes both range bounds and the equality of
the complete windows. The body can then use that equality to justify
aligned reads. A caller can pass two matching views of the same bytes or
windows in distinct storage whose equality has been proved. [Byte window requirement example](../../bootstrap/tests/fixtures/byte-input-requirement/main.truss)

Use `same_sequence(left, right)` to compare byte windows with different cut
points. Each side is a `byte_window(source, start, length)` or a
`byte_concat(first, second)` of two windows. The checker verifies total
length and the ranges on both sides of each cut. A window over `old(source)`
captures the entry bytes. These expressions are erased and can appear in
positive clauses in a public model. [Public byte sequence example](../../bootstrap/tests/fixtures/byte-sequence/contract.truss) · [Archived pending-block join](https://github.com/finiteloop/truss/blob/ddf4e54c04c1d0335c332ed24dcadc2d29b20fa4/library/crypto/sha256/tests/check.py)

Assert the equality between aligned reads on its own line to use it in a
later scalar assertion. For example, after asserting
`output[at + index] == input[start + index]`, a proof can use a known
literal at the source to establish the same literal at the destination.

Two checked byte windows can establish a longer equality. The first starts
at the requested offsets in both sequences, and its length determines the
start of the second in both sequences. The checker establishes each window
for the current backing contents and under the conditions that hold at the
assertion. For example, after copying a prefix and then a suffix into disjoint
output views, the matching windows establish equality of the full output.

Two checked byte equalities can also compose through one shared window.
The shared contents must have the same version and byte offset across
both equalities, and both must cover the requested extent. For example,
successive copies through a temporary buffer can establish that the final
bytes match the original input. [Byte window composition example](../../bootstrap/tests/fixtures/byte-window-transitivity/main.truss)

A checked byte range can have a data-dependent length. Once both windows are in bounds, an empty range is equal by definition. The nonempty case must establish byte equality for its full extent. [Optional byte example](../../bootstrap/tests/fixtures/conditional-byte-range/main.truss)

A checked `same_bytes` relation can transfer a contiguous `UInt8` comparison
to the corresponding interval in a different window. The checker requires the
entire destination interval to be inside the proven equality and its translated
interval to be inside the source comparison. Both facts refer to specific
content versions. A comparison against a fixed threshold, such as an excluded
separator byte, keeps the same threshold after the transfer.

A repeated byte initializer such as `[0; 128]` can establish that all bytes
in a bounded window equal its initial value. This proof identifies the
initialized contents and tracks the claimed interval through later writes.
A checked `same_bytes` frame can carry a literal byte equality to a newer
version when it covers the same absolute indices. [Byte range regressions](../../bootstrap/tests/stage_one/byte_ranges.rs)

### Compare immutable sequences

Use `snapshot(view)` to observe the initialized contents of a view.
In the example below, `old(snapshot(words))` supplies the entry contents,
and `update` describes the sequence with one cell replaced. The equality
checks the new value at that cell and preservation of every other cell.

```truss
function replace_cell(words: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> ()
    effects { read(words), write(words) }
    requires at < words.len
    ensures snapshot(words) == update(old(snapshot(words)), at, value)
    terminates
{
    words[at] = value
}
```

Split a snapshot at a checked `at <= words.len` with
`slice(snapshot(words), 0, at)` and `slice(snapshot(words), at, words.len)`.
Their `concat` equals the original snapshot. The bounds include empty prefixes
and suffixes. These sequence operations erase before lowering.

### Preserve initialized ranges

A proof can also read an integer field of a copyable record in initialized
`Storage`. A tagged postcondition can name the returned storage and an
explicit in-bounds row witness. A bounded prefix claim over an owner uses
a named storage parameter or local. [OwningMap contract](../../library/collections/owning-map/owning_map.truss)

A postcondition can attach a universal comparison to the initialized
prefix of a returned `Storage` owner. In a tagged result, select the
owner in its matching result arm. It can be a field of the selected
payload. For example, a successful table constructor can establish
`forall(prior, table.rows.len, table.rows[prior].key != excluded)`.
The fact follows the selected backing when the caller moves the owner
out of the result. A write that overlaps the prefix invalidates it.
Use `old` with direct entry sequence parameters.

When a check proves that a write stays inside a quantified interval,
the unaffected portions before and after the write keep the same
comparison. The checker must establish the claim separately on every
changed position. For an upper bound, an earlier fact can also supply
the same comparison at a proved larger bound.

For slices or typed storage owners with the same element type,
`same_elements_range(after, old(before), start, count)` preserves
every element from `start` up to `start + count` at the same relative
index. The range must fit in both slices or initialized prefixes. Slices support
integers and copyable scalar records. Typed storage also supports
move-only elements. Use it as a
positive clause in a postcondition, loop invariant, or assertion.
The entry snapshot can be the source when the called function
returns a different backing allocation. An append can preserve the
entire old prefix. A replacement can preserve the two ranges on
either side of its changed row.
[ScalarMap contract](../../library/collections/scalar-map/scalar_map.truss)

`stored_element(owner, index, value)` states that an initialized typed storage
slot contains the given value. `same_element_value(left, right)` compares two
values of the same storage element type. Use named values or fields. An entry
expression such as `old(incoming)` refers to the original value after an
ownership move. For owning elements these predicates include nested owner
identities and extents. They add no executable loan or copy. The checker
uses the proved result arm and, for a stored element, its content version
and initialized index bound.

A checked aligned element range can carry an existing sequence universal
onto the returned backing. The range must preserve the entire requested
interval, and the claim must use the same field and relative index origin.
For example, an append that preserves the old rows also preserves an
earlier first-match witness for an unrelated key. The caller can pass that
witness and its prefix exclusion to a checked lookup.

The checker can combine several aligned ranges with individual checked
elements. Each range carries only the portion covered by the original
universal claim. For a replacement at a known position, the left and right
frames preserve the previous comparison on either side. The replacement
element must satisfy the comparison whenever it lies inside the requested
interval.

When a checked call preserves an initialized `Storage<UInt8>` range with `same_elements_range`, the checker can carry an existing `same_bytes` relation through the covered range at its original indices. A write outside that range can preserve the relation. [Byte storage frame example](../../bootstrap/tests/fixtures/byte-storage-frame/main.truss)

A proved equal next byte can extend that carried range by one. The two point observations must still belong to the current content versions at those exact indices. [Checked copy loop](../../bootstrap/tests/fixtures/byte-storage-append/main.truss)

A checked `forall` over an initialized scalar prefix can extend by one when a store at its endpoint establishes the same scalar comparison. Frame the original prefix with `same_elements_range` so the proof can carry its values to the new contents. The proof uses the most recent value at the written index. [Checked bucket insertion](../../bootstrap/tests/fixtures/word-count-probe/stamp.truss)

### Prove a pointwise transform

Use `mapped_elements(after, old(before), start, count, transform, factor)`
to check that every destination element in the range equals
`transform` applied to the source element at the same relative index
and to the named factor. The first argument of `transform` takes the
source element. Its remaining arguments and its result use the same
integer type. It must be a local, effect-free function with checked
termination and no preconditions. Supply additional scalar arguments in
parameter order. The proof checks their integer bounds, including when
the range is empty.

Use the claim as a positive loop invariant, assertion, or postcondition.
An in-place loop can describe the processed prefix with `mapped_elements`
and the unprocessed suffix with `same_elements_range`. Checked calls
carry the mapped range through its borrow. Two contiguous ranges compose
when they apply the same function with equal arguments and each source
range matches its corresponding entry interval. [Parallel transform fixture](../../bootstrap/tests/fixtures/parallel-transform/transform.truss)

### Relate record views

A sequence universal can bound the mathematical sum of two unsigned fields from the same row. For example, `forall(row, rows.len, to_natural(rows[row].offset) + to_natural(rows[row].length) <= bound)` checks that each span ends within its extent. Use the same formula with `instantiate` to obtain the bound at a selected row. The proof can extend the prefix after a whole-record append when both new fields establish the bound.

A universal can also compare two unsigned fields of each row for exact
equality with a mathematical difference of zero, as in
`forall(row, rows.len, to_natural(rows[row].left) - to_natural(rows[row].right) == 0)`.
Both field reads refer to the same row and content version. A checked
whole-record append extends the prefix when its two fields agree.
[Equal record fields](../../bootstrap/tests/fixtures/record-difference-prefix/main.truss)

For a copyable record sequence, an equality clause or proof assertion can
relate different index expressions. Reads of the same integer field agree
when those expressions select the same absolute row in one content version.
For a subslice, include its backing offset in that equality. A write can
change the content version, so entry observations still refer to the entry
snapshot.

An unranked model lemma can also relate scalar integer reads at equal
affine indices in the same view. For example, a checked sift step can apply
a lemma that transfers a repaired edge at a dynamically selected hole to
the corresponding left or right child index. The lemma requires both reads
to be in bounds. The proof uses the content version at the application.
[Combined one-child sift](../../bootstrap/tests/fixtures/scalar-index-congruence/main.truss)

A descriptor can select the source row for its own field comparison.
For example, `forall(at, descriptors.len, descriptors[at].offset == rows[descriptors[at].index].offset)`
checks that every descriptor has an in-bounds source index and that its
stored offset agrees with the selected source row. Use `instantiate` with
an in-bounds descriptor rank to obtain the source index bound and the field
comparison. The descriptor field and its unsigned index field use the
same relative rank.

A whole-record append can extend the claim with one checked descriptor.
A whole-record permutation preserves the claim when it permutes only rows
covered by the proof and the source contents, origin, and length are the
same as before. A changed source snapshot requires new evidence.
[Dependent record prefix fixture](../../bootstrap/tests/fixtures/dependent-record-prefix/main.truss)

A source field can also be compared at the selected and positional ranks.
For example, `forall(at, order.len, rows[order[at].index].count == rows[at].count)`
establishes that every descriptor selects a row with the count expected at
its position. An identity append establishes the next point. A checked
subview permutation preserves the claim when the exterior records stay in
place and a separate fixed-field prefix establishes the same count across
the entire permuted range in the corresponding source view. Instantiation
establishes both source bounds and the selected equality.
[Positional lookup fixture](../../bootstrap/tests/fixtures/positional-lookup-prefix/main.truss)

A bounded universal can compare unsigned fields at the same rank in two
views. For example, `forall(row, count, packed[row].value == original[row].value)`
gives the value relation without transferring either view. The live view can
use an affine shift. Use `old(original[row].value)` to refer to a direct
input sequence at entry.

To keep a same-rank equality after replacing one row in each view, establish
that both new views preserve their own rows before and after the changed
rank. Then check that the two current fields agree at that rank. The original
bounded equality and these four frames establish equality over the full
current prefix. [Paired replacement regression](../../bootstrap/tests/stage_one/storage_sequences.rs)

The `same_bytes` form can take record fields as the two offsets and the
length. The following claim proves that every retained spelling is exact
and both byte windows are in bounds.

```truss
forall(row, count, same_bytes(output[0..used], packed[row].offset,
    input, original[row].offset, original[row].length))
```

The optional zero-based byte view erases. The checker ties the relation to
the contents and origins of both row and byte views. A checked append can
extend the claim by one rank. Later writes preserve an earlier claim when
there is a checked frame over its row prefix and byte windows. Use
`instantiate` with the same relation and a checked rank to obtain the
comparison or byte equality and its bounds at that rank.
[Checked compaction](../../library/collections/byte-map/byte_map.truss)

## Reuse proof definitions

### Name a public model predicate

A package can name a claim about its public values and reuse that claim in a contract, provider, or caller.

```truss
contract Prefix {
    model predicate excludes(items: &Slice<Int16>, end: UnsignedWord, key: Int16) {
        forall(index, end, items[index] != key)
    }

    function absent(items: &Slice<Int16>, end: UnsignedWord, key: Int16) -> Bool
        effects { read(items) }
        requires end <= items.len
        ensures if result { excludes(items, end, key) } else { true }
        terminates
}
```

The provider can use `excludes(values, next, sought)` as its loop invariant. A caller that imports `Checked = Prefix` can assert `Checked.excludes(rows, used, key)` on a successful result and instantiate the prefix claim at a checked witness. The proof rules still require the same sequence extent and witness bounds.

A transparent model predicate can take up to eight parameters. Declare
them as integers, `Bool`, read-only slices of copyable elements, or immutable
proof sequences (`Seq<T>`). A mutable slice can supply a read-only parameter
of the same element type. The definition sees its parameters, its quantified
variables, and other model predicates from the same contract. The checker
rejects cycles and limits expansion to 16 active definitions and 128
expansions per clause.

The predicate name and expansion erase before native code generation. The body is part of the public contract identity in caller evidence. A provider body can change under a new approved source lock and reuse the same evidence for an unchanged contract.

Use `model predicate accepted(state: &State, end: UInt64) { abstract }` to expose a predicate about an opaque owner. The selected provider defines the same model signature with a concrete body over its private representation. A refinement can use scalar fields, a sole inline byte-array field, or typed storage fields in an opaque resource. A postcondition can relate an owner returned by an operation to its entry state with `old`. The caller obtains facts from checked contracts and carries them when the owner moves. A write to state used by the predicate requires evidence for the new version. [Owning SHA-256 state](../../library/crypto/sha256/sha256.truss) · [Map contract](../../library/collections/owning-map/owning_map.truss)

### Define an integer model function

A public contract can name an expression that computes a mathematical integer. For example, a framing contract can use one definition of the byte after a frame in its provider guarantees and in client proofs.

```truss
model function frame_end(start: UInt64, count: UInt64) -> Integer {
    to_natural(start) + to_natural(count)
}

function advance_frame(start: UInt64, count: UInt64) -> UInt64
    requires count <= 18446744073709551615 - start
    ensures result == frame_end(start, count)
    terminates
```

In a client that imports the contract as `Frame`, write `Frame.frame_end(start, count)` inside a proof term. Arguments are named places with the declared types. A model function can call another model function in the same contract. The checker rejects cycles and checks bounds on any indexed reads when the expanded expression is used. The definitions and their calls erase from the executable. Portable caller replay checks the expanded definition and its argument bindings.

### Unfold a ranked model function

Declare the rank when the definition depends on a smaller instance of itself.
This function adds one per step. The branch guard justifies `n - 1` as a
machine argument and establishes a strictly smaller nonnegative rank.

```truss
model function tally(n: UInt64) -> Integer decreases n {
    if n == 0 { 0 } else { tally(n - 1) + 1 }
}
```

Use `assert unfold(R.tally(n))` in a client proof block with `R` as the
contract import. On the `n > 0` branch it establishes the successor equation.
On the `n == 0` branch it establishes equality to zero. The recursive call
in the successor equation remains available for congruence or another
explicit unfold at a checked argument.

### Apply a public model lemma

The Bytes contract names the full-view absence claim with `byte_absent(source, key)`. It also exports a lemma that derives an exact point observation.

```truss
model lemma absent_byte_at(source: &Slice<UInt8>, key: UInt8, witness: UnsignedWord) {
    requires byte_absent(source, key)
    requires witness < source.len
    ensures source[witness] != key
    proof { assert instantiate(index, source.len, source[index] != key, witness) }
}
```

Both compilers introduce arbitrary values of the declared types, assume the requirements, and check each proof assertion and the conclusion. This check runs for every lemma in the package, including unused declarations. An unranked lemma body consists of proof assertions. Its parameters use the same types as a model predicate.

In the `None` arm of `Bytes.find_byte`, a client with an in-bounds witness can write `proof { apply B.absent_byte_at(source, key, witness) }` where `B` is the import alias. The application checks the requirements with those actual arguments and adds the instantiated conclusion to the proof. The theorem, witness checks, and applications erase before native lowering and participate in strict source proof replay. [Bytes contract](../../library/memory/bytes/bytes.truss)

### Prove a lemma by decreasing rank

A lemma with a `decreases` clause can use scalar locals and forward conditionals in its proof body. Assert facts and apply the lemma itself inside nested proof blocks. For example, this proof refers to a shorter prefix until the witness is its final index.

```truss
model lemma excluded_at(items: &Slice<Int16>, end: UnsignedWord, key: Int16, witness: UnsignedWord) {
    requires excludes(items, end, key)
    requires witness < end
    ensures items[witness] != key
    decreases end
    proof {
        let smaller: UnsignedWord = end - 1
        if witness < smaller {
            proof { apply excluded_at(items, smaller, key, witness) }
        } else {
            proof { assert instantiate(index, end, items[index] != key, witness) }
        }
    }
}
```

The entry requirements establish a nonnegative rank and justify the checked subtraction. At the recursive application the checker proves the requirements for the shorter prefix and establishes that its rank is nonnegative and strictly smaller than the entry rank. It then admits the conclusion for those arguments. The proof body erases, including the scalar computation and branches. [Induction rule](../../verification/RankedLemmas.lean)

## Prove order and membership

### Order adjacent elements and byte keys

`forall(index, pairs, rows[index].count >= rows[index + 1].count)`
compares each count with its successor in a nonincreasing run. Use
`<=` for a nondecreasing run. Require `pairs < rows.len` so the last
successor fits. Use `instantiate` at a witness below `pairs` to get
the comparison at that pair. A ranked lemma can relate arbitrary
endpoints. For an interior run, compare `rows[start + index].count`
with `rows[(start + 1) + index].count` and require
`to_natural(start) + pairs < rows.len`.

A write preserves the claim when it misses the entire run, including
the last successor. To extend an ordered suffix, check the new boundary
pair using current values. The heap extraction example checks that the
next root fits before the suffix and sifts within a disjoint prefix.
Its contract proves nondecreasing order on completion and identifies
the violating boundary on early return. [Outer extraction example](../../bootstrap/tests/fixtures/adjacent-frame/outer.truss)

`lex_rank(keys, at, bytes)` is a proof-only order value for a descriptor at
`at`. Its `offset` and `length` fields select an unsigned byte span in the
named `bytes` owner or read-only slice. Shorter proper prefixes come first,
and the `index` field breaks ties between equal spellings. Compare ranks with other ranks.
An adjacent or heap-edge universal can compare descriptors by this order.
The checker tracks both the descriptor contents and the byte arena used to
make the comparison.

To prove a comparator agrees with that order, assert
`lex_rank_witness(keys, left, right, bytes, matched)`. Both spans must fit
the arena and share exactly `matched` leading bytes. The next bytes must
differ when both spans continue. At an endpoint, the lengths and tie
indices determine the order. The witness and ranks erase from the program.
[Ordered byte-key sort](../../library/collections/sort/inline/inline_sort.truss)

To order byte keys only within equal-count groups, guard the rank comparison
with equality of a field in the two adjacent records.

```truss
forall(pair, pairs, if rows[pair].count == rows[pair + 1].count {
    lex_rank(keys, pair, bytes) <= lex_rank(keys, pair + 1, bytes)
} else { true })
```

Use a named initialized record owner or read-only slice for the guard records
and the same integer field on both sides. The record and descriptor indices
can have separate starting offsets. Both adjacent windows must fit, so a whole-view claim can use
`if keys.len > 0 { ... } else { true }` around the quantifier. Instantiate
the claim at an admitted position to obtain rank order when those two fields
are equal. The checked order of an entire interval also proves this guarded
order there. A proved count change covers its one pair. Frames preserve the
claim where they retain both descriptors and the same count records and
byte arena apply.

### Prove that exchanges preserve elements

Use `transposed_pairs(keys, values, first, second)` in a positive
postcondition or proof assertion to prove that the key and payload at
each endpoint move together and all other pairs retain their entry
contents. Pair a mutable `UInt64` key view with a mutable unsigned
integer view or a mutable flat record view of up to eight integer fields.
The views must have equal lengths and `first < second < keys.len`.

Use `permuted_pairs(keys, values)` in a postcondition, loop invariant,
or proof assertion to preserve the multiset of entry pairs, including
duplicate occurrences. The proof composes across matching views and
content versions. A permutation of two interior subviews extends to
their enclosing views when the subviews cover the same relative
positions and both views retain all exterior elements. The predicate
erases. [Integer payload fixture](../../bootstrap/tests/fixtures/paired-permutation) · [Record payload fixture](../../bootstrap/tests/fixtures/paired-record-permutation)

For one supported mutable slice, `transposed_elements(values, first, second)`
proves an exchange and `permuted_elements(values)` preserves the entry
multiset, including every field of record elements. An interior exchange
composes when both exterior ranges are preserved. A joint permutation
establishes `permuted_elements` for either view. A fixed per-record bound
carries through a permutation when its proved interval covers the entire
rearranged window. Prove properties tied to an element's position
separately. [Single-view permutation fixture](../../bootstrap/tests/fixtures/element-permutation/main.truss)

Track an entry index through exchanges when a caller needs to know where
that pair ends up.

- The paired extraction tracks an entry key and payload through each swap.
  The extraction and finite swap trace both prove that two distinct tracked
  origins stay distinct and in bounds. The trace checks this in forward and
  reverse order, and its inverse table recovers a selected origin at its
  forward destination. [Paired tracking](../../bootstrap/tests/fixtures/tracked-extraction/main.truss) · [Finite permutation trace](../../bootstrap/tests/fixtures/permutation-trace/main.truss)
- The logged extraction records exact swap endpoints and proves that replay
  of the recorded prefix agrees with a tracked position. A full log stops
  extraction before the next swap. The native case checks all pairs against
  replay, including after partial extraction. [Logged extraction and replay](../../bootstrap/tests/fixtures/extraction-events/main.truss)
- The mapped sort proves that the forward table locates a selected entry
  pair and the reverse table recovers its origin. The two-origin variant
  also proves distinct, in-bounds destinations and checks reverse recovery
  for the first origin. The native cases check both complete tables and all
  pairs, including duplicate keys and identical pairs. [Mapped pair sort](../../bootstrap/tests/fixtures/mapped-sort/main.truss) · [Two-origin pair sort](../../bootstrap/tests/fixtures/mapped-sort-two/main.truss)

### Relate keys and record fields after a permutation

A `UInt64` key view or initialized owner can share a checked prefix
with a same-index unsigned field of a record sequence.
`paired_sum(keys, rows, count, end, total)` says that the key and the
`count` field add to the mathematical integer `total` at every index below
`end`. The prefix must fit in both sequences. To grow it by one position,
establish that the preceding ranges are preserved and that the new key
and field have the required sum.

A checked paired permutation preserves this relation when its input
prefix covers the whole permuted view and both view origins, extents,
and content versions match. In a proof assertion,
`paired_sum_at(keys, rows, count, end, total, selected)` checks the witness
bound and exposes the sum at that index. An adjacent comparison on the
keys proves the reversed comparison on the paired field when the sum
prefix covers both endpoints. The count-key fixture uses this rule to
derive nonincreasing counts from the checked nondecreasing key order.
[Count-key fixture](../../bootstrap/tests/fixtures/paired-count-order)

### Prove heap order

For a `UInt64` heap view, `forall(parent, edges, keys[parent] >= keys[2 * parent + 1])`
checks left edges. Use `2 * parent + 2` for right edges. All indices are
relative to the view. The left claim fits when `2 * edges <= keys.len`,
and the right claim fits when `2 * edges + 1 <= keys.len`, using proof
arithmetic. `instantiate` supplies the comparison at a chosen parent.
A ranked lemma can follow the edges to prove that the root dominates a
selected node in an admitted heap. [Heap example](../../bootstrap/tests/fixtures/heap-edges/main.truss) · [Ranked heap lemma](../../bootstrap/tests/fixtures/heap-sift-frame/contract.truss)

On a mutable view, `same_elements_except(keys, first, second)` preserves
all elements outside two strictly ordered, in-bounds indices. An edge
comparison carries across a write when both endpoints are preserved.
After an exchange, use the frame to retain untouched edges and prove
the affected comparisons from the new values. [Framed sift example](../../bootstrap/tests/fixtures/heap-sift-frame/main.truss)

Use an `if` guard to restrict the parent range or exclude the parent
being repaired. For example, use
`forall(parent, end, if parent >= first { keys[parent] >= keys[2 * parent + 1] } else { true })`.
Add `and parent != hole` to the guard, or use `parent != hole` on its own.
Both `first` and `hole` must be independent of `parent`, the floor
`first` must be nonnegative, and the child extent must fit. A witness
must be below `end` and satisfy the guard. Writes before the parent
window preserve the comparisons. A write to an admitted parent or
child needs a fresh proof for the affected edge. [Heap edge window fixture](../../bootstrap/tests/fixtures/heap-edge-window)

- The first sift either proves the root already dominates its children
  or promotes a child and leaves its former position as the hole. The
  repaired root can also bound any children of that hole. At a nonroot
  hole, check that its predecessor dominates both candidates before
  promoting the larger child. This keeps the incoming edge and uses the
  promoted child's prior outgoing comparisons to bound the next hole's
  children. [First sift](../../bootstrap/tests/fixtures/guarded-heap-step/main.truss) · [Initial predecessor bound](../../bootstrap/tests/fixtures/root-heap-envelope/main.truss) · [Nonroot sift](../../bootstrap/tests/fixtures/nonroot-heap-step/main.truss)
- A ranked loop preserves both guarded edge families and carries the
  predecessor bounds while the next hole has the same orientation and
  two children. Its rank is the view length minus the current predecessor
  index. Frontier variants return the unresolved hole with its predecessor
  and the bounds on the children still present. A leaf is outside both
  parent ranges, so guarded order there implies full heap order. A
  terminal parent with one child can reach that case by exchanging with
  its child. [Ranked promotions](../../bootstrap/tests/fixtures/ranked-heap-sift/main.truss) · [Ranked frontier](../../bootstrap/tests/fixtures/ranked-heap-frontier/left.truss) · [Terminal sift](../../bootstrap/tests/fixtures/terminal-heap-step/main.truss)

### Check reachability in a linear-probe index

`probe_index(rows, bytes, buckets, used)` states that each of the first
`used` rows has a valid byte window and a reachable marker in the
`UInt64` bucket view. Each row has `UInt64` fields named `offset` and
`length`. The marker is the row index plus one. Its probe starts at
the exact FNV-1a fingerprint modulo the bucket count. Every bucket
before the marker in cyclic order must be occupied. [Fingerprint proofs](#check-an-fnv-1a-fingerprint-over-a-byte-window)

To extend the proof, `probe_index_add` takes the old row count, exact
fingerprint, home, and written position. The checker requires the
old vacancy, occupied prefix, new marker, and frames for the rest
of the buckets. `probe_index_refresh` takes one changed row and checks
its spelling fields and the frames around it. This lets a count
change preserve the index.

`probe_rejected` records the scanned cyclic prefix for an exact query.
Extend it with the checked next position and, when the length matches,
a checked differing-byte witness. `probe_stopped` requires that the
prefix reached the first zero or covered the complete ring.
`probe_key_absent` follows by `probe_absent_at` from the stopped prefix,
the full maintained index, and the exact query hash and home.
[Checked lifecycle](../../bootstrap/tests/fixtures/word-count-lifecycle/README.md)

## Prove properties of byte processing

### Exclude byte patterns

Use `byte_pattern_absent(view, first, ...)` to say that a byte window or
concatenation contains no complete occurrence of a pattern of one to eight
literal byte values written in decimal. The checker can extend a known
pattern-free prefix by one byte when the resulting window is shorter than
the pattern or a checked comparison rules out the last possible occurrence. A
`same_sequence` or exact byte copy can carry the claim to equal contents.
Writes invalidate the claim when they may change any byte in the view.
These predicates add no runtime checks. [Proof example](../../bootstrap/tests/fixtures/byte-pattern-absence/main.truss)

A standalone `assert byte_pattern_conflict(view, offset, match, first, ...)`
closes an unreachable proof branch. The checker requires a current absence
fact for `view`, a complete match at `offset` inside that view, and evidence
that the contiguous `match` window contains every named literal byte. The
match must refer to the same versioned bytes at the selected offset. [First delimiter proof](../../bootstrap/tests/fixtures/byte-pattern-conflict/main.truss)

Use `escaped_prefix(input, start, end, delimiter, escape)` for a half-open
window of a named immutable byte slice. The window contains no unescaped
delimiter and ends between complete escape pairs. From `start`, an escape
consumes the following byte. Every other byte must differ from the delimiter.
The delimiter and escape are distinct byte literals. An empty window, a plain
run, and a complete escape pair satisfy the claim. Checked adjacent windows
compose for the same version of the input. A quote at `end` is therefore the
first unescaped quote from `start` when `delimiter` is `34` and `escape` is
`92`. The predicate describes framing. Check which escapes and byte values
the format accepts separately. [Checked JSON scanner](../../library/encoding/json/inline/inline_json.truss)

### Compare unsigned bit operations

Truss can prove that two evaluations of the same unsigned bit operation
give equal results when their widths and operands agree. This applies to
bitwise Boolean operations and to shifts with checked counts. An equality
between two evaluated values uses the operands from those evaluations,
including the byte versions that supplied them.
[Bit operation fixture](../../bootstrap/tests/fixtures/bit-congruence/main.truss)

For unsigned XOR and wrapping multiplication, a proof can establish equal
results by proving that corresponding operands are equal at the same integer
width. An assertion about an intermediate result makes that equality
available for the next operation. [Checked fingerprint windows](../../bootstrap/tests/fixtures/fingerprint-windows/main.truss)

### Compare results of local functions over bytes

Truss can prove equality between unsigned results of two calls to the same
local function. The function takes unsigned integers and immutable byte
views. Its reachable local functions must be checked for termination and
trap freedom and use local integer and initialized sequence operations.
The proof compares every scalar argument and the complete byte view at each
call, including its length and content version. A checked byte frame can
preserve this equality across a disjoint write.
[Checked call results](../../bootstrap/tests/fixtures/readonly-results/main.truss)

### Compare updated slices from local calls

Two calls to the same checked local function can establish equality of
their updated slices. The function must return unit and take one mutable
unsigned slice, one immutable byte slice, and optionally one unsigned scalar.
Its closed call graph must terminate, be free of traps and host operations, and only
observe numeric contents. Ordinary frame facts must establish equality
of both complete entry views and any scalar argument. The equality applies
to the exact output origins and content versions. An overlapping write requires
fresh proof. [Compression output fixture](../../library/crypto/sha256/tests/compression-output.truss)

### Prove equal parser results from equal byte views

Add `deterministic_bytes` to a public `terminates` contract operation to
let callers prove equality of corresponding unsigned result fields. The
operation takes immutable byte views and optional unsigned arguments. It
returns an unsigned value, a transparent record of scalar values, or a
payload-free enum. The checker examines the selected provider's concrete
read-only body and its terminating call closure. A dependency call across
a provider boundary must also declare and establish `deterministic_bytes`.

For two calls to the same selected implementation, prove `same_bytes` over
each complete input view and equality of all scalar arguments. You can then
assert equality of the corresponding unsigned results or record fields.
The proof tracks the input ranges and their versions at each call. [Example](../../bootstrap/tests/fixtures/deterministic-byte-results/main.truss)

### Check a radix fold over written bytes

`radix_fold(bytes, start, end, initial, radix, bias, expected)` describes a half-open window of a named borrowed byte slice. The window must fit the slice. The radix is an unsigned integer literal of at least two. With a numeric bias, each byte contributes the digit `byte - bias`, which must be at least zero and less than `radix`. Starting at `initial`, each step multiplies the accumulator by the radix and adds the digit. The final accumulator must equal `expected`.

An empty window establishes the fold when the initial and expected values agree. With a numeric bias, Truss can check the first byte of a nonempty window and reuse a proved fold for its strictly shorter suffix with the updated accumulator. The evidence follows the underlying byte contents across checked disjoint writes. An overlapping write requires fresh evidence for the changed window.

Use a radix fold as a positive contract clause, loop invariant, or proof assertion. A backward writer can track the fold of its written suffix with the remaining quotient as its initial value. At loop exit, proving that the quotient is zero connects the full written window to the original input. [Checked decimal loop](../../bootstrap/tests/fixtures/radix-fold/provider.truss)

A forward reader can reuse a proved fold for the same starting position and one fewer byte. Truss checks the last byte of the current window and proves that the new accumulator equals the prefix accumulator times the radix plus that digit. The rule reuses earlier prefix evidence when the exact bytes still agree. [Checked forward step](../../bootstrap/tests/fixtures/radix-fold/forward.truss)

For ASCII hexadecimal, write `radix_fold(bytes, start, end, initial, 16, ascii_hex, expected)`. The erased alphabet maps `0` through `9` to zero through nine and both `A` through `F` and `a` through `f` to ten through fifteen. The forward rule checks the current last byte against these ranges and adds its exact digit to sixteen times the proved prefix value. [Checked hexadecimal caller](../../bootstrap/tests/fixtures/radix-fold/hex-parser-client.truss)

For standard Base64, write `radix_fold(bytes, start, end, initial, 64, ascii_base64, expected)`. The digits follow the order `A`–`Z`, `a`–`z`, `0`–`9`, `+`, and `/`. Handle terminal `=` padding outside the fold. [Base64 decoder contract](../../library/encoding/base64/base64.truss)

Two proved folds give equal values when a checked byte relation establishes
equal windows of the same length, and both folds have the same initial value,
radix, and digit mapping. The checks use the byte content versions named by
the folds. An overlapping write requires a fresh proof for the changed
window. [Checked equal fold results](../../bootstrap/tests/fixtures/radix-fold/equal-results.truss)

Use `radix_fold_pair(bytes, first, second, width, radix, bias, span, first_minimum, second_minimum, expected)` to combine two zero-initial folds of the same width. Their decoded values must be in the intervals `[first_minimum, first_minimum + span)` and `[second_minimum, second_minimum + span)`. Subtract the respective minima. The first remainder times `span` plus the second remainder must equal `expected`. Width, radix, span, and both minima are unsigned integer literals. Width and span are positive. Use this predicate as a positive contract clause, loop invariant, or proof assertion over a named byte slice. Each window must fit the current byte view, and a write that changes either window requires new fold evidence. [Paired fold caller](../../bootstrap/tests/fixtures/radix-fold/paired-client.truss)

A bounded claim can describe fixed-stride radix records. This example uses
one width byte, up to twenty ASCII decimal digits, and a trailing tab.

```truss
forall(row, count, bytes[22 * row] > 0
    and bytes[22 * row] <= 20
    and radix_fold(bytes, 22 * row + 1,
        22 * row + 1 + to_natural(bytes[22 * row]), 0, 10, 48, rows[row].count)
    and bytes[22 * row + 1 + to_natural(bytes[22 * row])] == 9
    and (if bytes[22 * row] > 1 { bytes[22 * row + 1] > 48 } else { true }))
```

The fixed stride must fit each width byte, all admitted digits, and the
separator. The prefix must fit both the byte view and the value rows. A new
record needs the ordinary point proof for its fold, separator, and first
digit. Checked frames across earlier byte records and value rows preserve
their contents across later writes. Use `instantiate` with an in-bounds
rank to obtain its exact width bounds, digit fold, separator, and canonical
first-digit condition at the current versions.
[Framed radix record fixture](../../bootstrap/tests/fixtures/radix-fold/framed-records.truss)

A bounded fold can also describe contiguous windows with a fixed width.
This example describes eight unsigned words in a big-endian byte view.

```truss
forall(rank, 8, radix_fold(bytes, at + 4 * rank, (at + 4 * rank) + 4,
    0, 256, 0, words[rank]))
```

The base is a nonnegative literal or unsigned scalar, the width is a
positive literal, and each value is the unsigned element at the same rank.
For a common width, radix, and numeric bias, equality of the exact byte
windows gives equality of the corresponding elements. Equality of the
elements gives equality of their fixed-width encodings. Both directions
use checked equality at the exact origins and content versions.
[Checked word encoding](../../library/crypto/sha256/tests/chain-codec.truss)

For a complete Base64 prefix, four input bytes correspond to three output bytes at each rank.

```truss
forall(group, groups, radix_fold(input, 4 * group, 4 * group + 4, 0, 64, ascii_base64,
    65536 * output[3 * group] + 256 * output[3 * group + 1] + output[3 * group + 2]))
```

Both prefixes must fit their views. To extend this proof, establish the exact fold for the new group and preserve the earlier output bytes. [Base64 decoder provider](../../library/encoding/base64/inline/inline_base64.truss)

### Bound a value by a radix power

`radix_fits(value, rank, radix)` is an erased claim that `value < radix^rank`. The value and rank are mathematical integers in the `UInt64` range. The radix must be an unsigned integer literal of at least two.

Use it as a positive clause in a checked source contract, loop invariant, or proof assertion. With a concrete rank, Truss compares the value against the exact power. A power above the maximum `UInt64` admits every value in that range. At rank zero, the power is one, so the only admitted value is zero.

At a symbolic rank, Truss can reuse a bound for a greater or equal value at the same rank and radix. It can also lower the rank by one when the old value is at least the radix times the new value. For example, dividing by ten preserves a base-ten fit when the rank decreases by one. This bound pairs with `radix_fold` when a backward digit writer tracks both the unprocessed quotient and the written suffix. [Checked quotient loop](../../bootstrap/tests/fixtures/radix-fits/quotient.truss)

### Check an FNV-1a fingerprint over a byte window

The historical fingerprint clause uses the checked ranked model. For new
proofs, define the fingerprint as a ranked model function over the
specified byte window. [Ranked model functions](#unfold-a-ranked-model-function)

`fnv1a64_fold(bytes, start, end, expected)` states that the UInt64 FNV-1a fingerprint of a half-open window of a named borrowed byte slice equals `expected`. The window must fit the slice. The accumulator starts at 14695981039346656037. For each byte, XOR the accumulator with the byte widened to UInt64 and multiply the result by 1099511628211 with UInt64 wrapping.

Use it as a positive contract clause, loop invariant, or proof assertion. An empty window yields the initial value. A forward loop extends a checked prefix with the exact byte at the next index and the exact wrapping step. At function exit, the entire-window postcondition carries the fingerprint to callers.

When two checked fingerprints cover equal-length byte windows with a proved `same_bytes` relationship, Truss can prove the results equal. This works through separate function calls and borrowed subviews. The equality follows the checked byte versions across disjoint writes. A changed window requires new byte evidence. [Checked fingerprint callers](../../bootstrap/tests/fixtures/fingerprint-windows/independent.truss)

## Track byte contents across calls

### Bind a byte window to a producer

In a public model, `computed_bytes(Definition.emit, "…", output, input)`
states that the output window holds the result of the pinned operation for
the input window and a zero-filled destination of the same length. Supply a
`byte_window` for the output. The input is a `byte_window` or, with a checked
block-digest proof source, a `byte_concat` of two windows in message order.
The concatenation is erased and adds no runtime allocation. The contract manifest binds the `Definition`
role. The pin is the SHA-256 of the concatenated binary digests of the
contract manifest, contract source snapshot, provider manifest, and
provider source snapshot, in that order. The version 2 lock records those
digests on the contract and provider entries for the role.

The definition is a checked, terminating byte producer with a write-only
destination byte slice, an immutable input byte slice, and a unit result.
Its executable calls stay within its own provider. An implementation that
calls the operation declares that dependency in its own manifest.

A checked call from a proven zero-filled destination establishes the fact.
Exact byte copies preserve the relation. Two facts for the same definition
with equal input bytes and equal output lengths prove equal output bytes.
Clients use the public model to replay the same proof with providers that
establish its contract. The predicate is erased. [SHA-256 example](../../library/crypto/sha256/sha256.truss)

### Relate block histories

In a local proof, `block_history(step, output, seed, input, blocks, width, packing)`
records an ordered fold of the first `blocks` complete `width`-byte input
windows. The initial state equals the immutable `seed`. Each step uses the
same checked two-argument mutable function and the exact next input window.
`packing` is zero for a typed output slice or a positive offset for its fixed-width big-endian
encoding in a byte slice. Use `packed_bytes(offset)` for an explicit packed byte offset,
including `packed_bytes(0)` for an encoding at the start of the slice. The checker derives equality between two current
outputs from histories over the same step, seed, and block count. The input
windows must agree byte for byte through the completed block prefix.
The input can be a named read-only byte slice, a `byte_window`, or
`byte_concat` of two byte windows. Each window must fit its source. The
checker uses the exact content version and offset of each window, including
when a complete block crosses the join.
A private provider proof can name a step defined in the same provider. Its
closed call graph stays within that provider.
[SHA-256 call history fixture](../../library/crypto/sha256/tests/call-history.truss) · [Transport between matching prefixes](../../library/crypto/sha256/tests/call-history-transport.truss)

For a complete padded history, use `byte_pad(message, extent, delimiter, trailer_width, value)` as the input. It describes a message byte window followed by the delimiter, enough zeros to fill the extent, and a one- to eight-byte big-endian encoding of the value. To establish the padded history, prove the physical history using the actual padding bytes, then prove the message ranges, delimiter, zeros, and trailer value. The complete logical history retains those contents after the physical padding storage leaves scope.

`block_digest(step, output, input, seed, width, delimiter, trailer_width, scale)` checks a packed output window against a complete padded history. Supply the seed as an array literal whose first number is the unsigned word width, followed by up to eight seed words. It checks the shortest complete-block padding with the trailer value equal to the input length multiplied by `scale`. A public `computed_bytes` model can add an approved proof source as its fifth and sixth arguments. The source must declare this result for the exact input and output and have an identical deterministic executable closure to the original pinned operation. That relation can establish the original model without another runtime call. [Witnessed SHA-256 contract](../../library/crypto/sha256/sha256.truss)

### Erased byte histories

Use an erased byte history when a function needs to prove something about bytes after their runtime buffer goes out of scope. A capture records the exact current content of a bounded window. Concatenation records the order of the windows. An alias of an entire history keeps the same proof identity.

```truss
proof {
    assert capture_bytes(received, byte_window(offer, 0, offer.len))
    assert capture_bytes(saved, captured_bytes(received))
}
```

An erased input is immutable within the callee. Declare it in a standalone requirement with `erased_byte_argument(history, extent)`. The extent may be omitted for an arbitrary word-sized history. A result declaration `erased_byte_result(history, extent, relation)` checks that every return establishes the history and the relation with its ordinary result. Use `captured_length(history)` to read its extent in a proof. An opaque model can use a typed `ErasedBytes` parameter and its `.len`.

A function can declare one erased input and one erased result. Use `block_width(width)` in place of the extent to expose the number of whole blocks as `block_quotient(captured_bytes(history), width)`. The width is a positive integer literal. The quotient belongs to that exact version of the history.

Use `with_erased` around a direct call and explicitly map each declared input and output. A caller may use the same mutable proof name for its input and output. The callee reads the incoming value before the call publishes the checked result.

```truss
let mutable state = with_erased(Hash.start(), erased_out(history))
let accepted = with_erased(Hash.absorb(&mutable state, offer),
    erased_in(history), erased_out(history))
```

Loop proofs can carry a history with `invariant capture_extent(history, count)` and an invariant relating its contents to the checked state. The checker verifies the actual incoming history and the next history at each reached back edge. Erased bindings are local to a function and occupy no runtime storage. [SHA-256 example](../../library/crypto/sha256/tests/erased-stream/main.truss)

### Count direct calls in a proof

`calls(operation)` gives the number of direct calls to a named local operation since entry to the current invocation. For an operation returning one unsigned integer, `sum_returns(operation)` gives the sum of those actual returned values, including discarded results. For an operation with a checked erased byte result, `sum_captured_lengths(operation)` sums the lengths of the bytes bound by `erased_out` on those calls. The ordinary return value can have any type. A function can track `calls` and one sum for the same operation. Each term starts at zero and changes only on a direct call to that operation. They are mathematical naturals and erase from the executable.

Use a loop invariant to carry the count from one iteration to the next. For example, `invariant calls(accept) == to_natural(at)` establishes that a decoder has invoked `accept` once per examined byte. A postcondition can relate the count to the returned byte extent and bound the work on early returns. [Streaming decoder proof](../../library/encoding/streaming-utf8/streaming_utf8.truss)

Use the return sum to track reported progress when an operation returns a short count. The HTTP client's fixed-length body loop accounts for the declared length as the remaining bytes plus the sum returned by its output calls. If output fails partway through a write, the sum includes the bytes already accepted. [Fixed-length response proof](../../programs/http-client/fixed.truss)

### State a stable file premise

Use `requires stable_file(file)` as the first standalone requirement of a theorem about an immutable borrow of an opaque file resource. It assumes that the same live regular descriptor keeps fixed contents and extent for the duration of the theorem. A caller must establish that premise for the exact borrow it supplies.

`file_extent(file)` denotes the size of the admitted image, and `file_image(file)` names its immutable bytes in a byte-range proof. The audited Darwin provider rule binds its first `UInt32` field to the live descriptor. A successful length call supplies the exact extent, and a positive positioned read supplies the exact reported prefix at the requested offset. These terms erase from the executable. The checker admits the audited length, positioned-read, and thread-local error operations in this scope. [Stable file proof fixture](../../bootstrap/tests/fixtures/stable-file-image/main.truss)

---

← [Writing contracts](09-writing-contracts.md) · [Contents](README.md) · [Generics, storage, and collections](11-generics-storage-collections.md) →

# Language syntax and built-ins

This appendix collects the spellings used in the manual. The core chapters explain the rules with examples you can build.

## Names and literals

Identifiers begin with an ASCII letter or underscore, followed by any number of ASCII letters, digits, or underscores. Names are case-sensitive. Use `//` for a line comment or `/* ... */` for a block comment. Block comments can nest.

Integer literals are decimal. The surrounding type determines the width and signedness, so a literal must fit the type at its use. A character literal such as `'A'` supplies the numeric code for one ASCII character. A string literal supplies a sequence of bytes, which you can lend as a slice with `&"hello"`. String and character escapes include `\n`, `\r`, `\t`, `\0`, escaped quotes, and an escaped backslash. [Values and control flow](03-values-and-control-flow.md)

## Types and constructors

| Form | Meaning |
| --- | --- |
| `()`, `Bool` | Unit and Boolean values. Use `true` and `false` for Booleans. |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | Fixed-width unsigned integers. |
| `Int8`, `Int16`, `Int32`, `Int64` | Fixed-width signed integers. |
| `UnsignedWord`, `SignedWord` | Unsigned and signed word types. A word is 64 bits on arm64 macOS. |
| `[Element; N]` | Fixed-length array owning its elements. Write `[value; N]` to repeat an element in an array literal. |
| `&Slice<Element>`, `&mutable Slice<Element>` | Read-only and writable slice views. Their lengths and indices count elements. |
| `Point { x: 1, y: 2 }` | Named record literal. A field selection uses `point.x`. |
| `Value.Ready`, `Item(number)` | A qualified payload-free variant and a payload constructor inferred from the surrounding enum type. [Enums and matches](04-records-and-enums.md) |
| `Option<Value>` | An optional value with `Some(value)` and `None` variants. |
| `Result<Value, Failure>` | A typed outcome with `Success(value)` and `Error(failure)` variants. |
| `Storage<Element>`, `ByteRegion` | Owners for dynamically allocated elements or bytes. [Typed storage](11-generics-storage-collections.md) |
| `Channel<Element>`, `Sender<Element>`, `Receiver<Element>`, `Mutex<State>` | Owned handles used in [concurrent programs](16-concurrency.md). |

Ordinary references borrow an existing place. Write `&value` to lend a shared view or `&mutable value` to lend an exclusive writable view. A range such as `&values[start..end]` includes `start` and excludes `end`. [Ownership and borrowing](05-ownership-and-borrowing.md)

## Operators

Binary operators are listed from strongest to weakest binding. Operators in a row associate from left to right. Use parentheses to choose a different grouping.

| Operators | Operation |
| --- | --- |
| `*`, `/`, `modulo` | Multiply, divide, and take the residue. |
| `+`, `-` | Add and subtract. A prefix `-` negates a signed value. |
| `<`, `<=`, `>`, `>=` | Compare ordered values. |
| `==`, `!=` | Compare equality. Payload-free enum variants of the same type can be compared by tag. |
| `and` | Evaluate the right operand only when the left is true. |
| `or` | Evaluate the right operand only when the left is false. |

Function arguments are evaluated left to right. An indexed assignment checks the destination before evaluating the assigned value. Ordinary range-checked arithmetic and integer conversions trap if their result is out of range. Division and `modulo` also trap for a zero divisor. Signed division uses a nonnegative residue smaller than the divisor's magnitude. [Machine integers](03-values-and-control-flow.md#integer-operations)

| Built-in family | Operation |
| --- | --- |
| `checked_add`, `checked_subtract`, `checked_multiply`, `checked_negate`, `checked_divide`, `checked_modulo` | Return `Result` with `ArithmeticError` on failure. |
| `wrapping_add`, `wrapping_subtract`, `wrapping_multiply`, `wrapping_negate` | Compute modulo the integer width and keep the low bits. |
| `UInt16(value)`, `checked_convert<T>(value)`, `reinterpret_bits<T>(value)` | Convert with a checked range, return conversion failure as a result, or reinterpret bits at the same width, respectively. |
| `bitwise_and`, `bitwise_or`, `bitwise_xor`, `bitwise_not`, `shift_left`, `shift_right` | Operate within the declared width. Shifts require a count below that width. Signed right shift extends the sign bit. |
| `read_byte`, `write_byte`, `write_error_byte` | Read or write one byte on a standard stream. `read_byte` returns `UInt16`, using 256 for end of input or a read failure. The write operations trap on failure. [Effects](08-effects-and-host-interfaces.md) |
| `allocate<T>`, `initialize_next`, `try_initialize_next`, `pop_initialized`, `transfer_initialized`, `release_storage`, `release_empty_storage` | Manage capacity, initialization, and ownership of dynamic typed storage. [Storage operations](11-generics-storage-collections.md#allocate-for-a-length-known-at-runtime) |

## Declaration and control words

| Where | Spellings |
| --- | --- |
| Package manifests | `package`, `requires`, `from`, `version`, `bind`, `to`, `provider`, `source`, `git`, `subdir`, `variant`, `path`. [Packages and variants](07-packages-and-providers.md) |
| Types and implementations | `contract`, `implementation`, `of`, `record`, `enum`, `opaque`, `owned`, `resource`, `type`, `representation`, `layout` |
| Functions and imports | `function`, `external`, `imports`, `effects`, and `private` for implementation helpers |
| Bindings and control flow | `const`, `let`, `mutable`, `if`, `else`, `match`, `while`, `return`, `try`, `defer` |
| Proofs and claims | `model predicate`, `model function`, `model lemma`, `requires`, `ensures`, `terminates`, `invariant`, `decreases`, `proof`, `assert`, `apply` |

In a postcondition, `result` denotes the returned value and `old(expression)` refers to the value at function entry. Use `to_natural` in a proof to reason about a nonnegative value in the mathematical domain without its machine width. The proof language also supports `unchanged` and `same_bytes` for claims about storage contents. A positive `same_bytes` requirement obliges the caller to prove both range bounds and byte equality. A positive `same_bytes` claim in a result arm establishes both facts when the caller selects that arm. A bound `ByteRegion` or `Storage<UInt8>` can name either range, including a storage field in a selected result payload. A storage window is bounded by its initialized length. [Contracts](09-writing-contracts.md) · [Proofs](10-proving-a-contract.md)

`computed_bytes(Definition.emit, "…", output, input)` is an erased predicate in a public model. It relates the destination to a pinned, closed byte-producing operation on the specified input bytes and a zero-filled entry destination. [Computed bytes](10-proving-a-contract.md#bind-a-byte-window-to-a-producer)

`computed_bytes` can also take a pinned proof source that establishes `block_digest` for the complete result. The checker compares the executable closures before applying the source summary. With that summary, the input can be a `byte_concat` of two windows in message order. A model predicate over an opaque owned state can use `{ abstract }` in the contract and supply its checked refinement in the provider. [Block histories](10-proving-a-contract.md#relate-block-histories) · [Named model predicates](10-proving-a-contract.md#name-a-public-model-predicate)

`byte_pattern_absent(view, first, ...)` describes a `byte_window` or `byte_concat` with no complete occurrence of a pattern of one to eight literal byte values written in decimal. It is an erased proof predicate. [Byte pattern predicates](10-proving-a-contract.md#exclude-byte-patterns)

`assert byte_pattern_conflict(view, offset, match, first, ...)` closes a branch
with a proved complete literal match inside a view known to exclude the same
pattern. It checks the exact bounds, byte contents, and versioned storage.

`deterministic_bytes` on a public terminating operation verifies its concrete
read-only byte-processing closure. Equal complete byte views and unsigned
arguments to the same resolved operation establish equal corresponding
unsigned result projections. [Byte-result proofs](10-proving-a-contract.md#prove-equal-parser-results-from-equal-byte-views)

A postcondition can exhaustively match a tagged `result`, one of its enum fields, or an enum or enum field bound through an active result arm. Each arm names the selected variant's payload values. [Tagged payloads](10-proving-a-contract.md#match-a-tagged-payload)

`forall(index, end, predicate)` checks a bounded claim over `0 <= index < end`. Inside a nested claim a later bound can use an earlier index. The predicate can use affine comparisons, initialized sequence reads, conjunctions and guarded cases. Each read needs its own bounds. An indexed observation can select entry contents with `old(sequence[index].field)`. In a proof assertion, `instantiate(index, end, predicate, witness, ...)` specializes a proved universal at each supplied witness in order. Each witness must fit the range after the preceding substitutions. [Bounded claims](10-proving-a-contract.md#instantiate-a-bounded-claim)

`prove_forall(index, end, predicate, hint)` checks the hint and predicate with an arbitrary in-range index and establishes the universal. `exists(index, end, predicate)` states a bounded existential. `witness(index, end, predicate, value)` proves it by checking the supplied value. `eliminate(index, end, predicate, conclusion)` proves a conclusion by temporarily assuming an arbitrary witness satisfying the existential. A fifth argument can supply a hint that uses that local witness. The conclusion uses only the surrounding scope. These proof actions erase before lowering. [Scoped quantifiers](10-proving-a-contract.md#use-two-quantified-indices)

`Seq<T>` is an immutable, erased proof sequence. Observe a named initialized view with `snapshot(view)` and use `old(snapshot(view))` to refer to the entry contents. The proof operations are `empty<T>()`, `singleton<T>(value)`, `slice(sequence, first, end)`, `concat(left, right)`, and `update(sequence, index, value)`. A slice uses an exclusive end and a functional update creates a new sequence. The checker establishes each operation's bounds and compares equal-length sequences pointwise. Copyable records with integer fields support pointwise equality through their fields. `Seq<T>` can also be a formal parameter of a transparent model. [Sequence examples](10-proving-a-contract.md#compare-immutable-sequences)

An adjacent `lex_rank` universal can use a guard of the form `if rows[index].field == rows[index + 1].field { comparison } else { true }`. The guard uses a named record owner or read-only record slice. The checker uses the exact guard field, contents, and positions when carrying the order to another claim. [Adjacent byte-key order](10-proving-a-contract.md#order-adjacent-elements-and-byte-keys)

A record-field universal can compare a descriptor’s integer field with a source record field selected by its unsigned index, as in `forall(i, end, descriptors[i].offset == rows[descriptors[i].index].offset)`. Instantiation establishes the source index bound and the field comparison at the selected descriptor rank. [Dependent record prefix fixture](../../bootstrap/tests/fixtures/dependent-record-prefix/main.truss)

A positional lookup universal can compare the same source field at the selected and positional ranks, as in `forall(i, end, rows[order[i].index].count == rows[i].count)`. A subview permutation carries the claim through checked exterior frames and a uniform source field on the entire permuted range. [Positional lookup fixture](../../bootstrap/tests/fixtures/positional-lookup-prefix/main.truss)

A row universal can compare unsigned fields in two views at the same rank or use row fields as the offsets and length in `same_bytes`. The byte operands can use initialized owners, borrowed views, or a bounded proof prefix of the form `output[0..used]`. Instantiation obtains the chosen field equality or byte equality with both byte bounds. [Row claims and examples](10-proving-a-contract.md#relate-record-views)

A contract can export a `model predicate name(parameters) { claim }` declaration. Parameters have explicit types. A `Seq<T>` parameter accepts an immutable proof sequence. Use the name in the defining contract or provider and qualify it with a contract import in a client. The checker expands the definition into the same typed proof rules it uses for local clauses. [Named model predicates](10-proving-a-contract.md#name-a-public-model-predicate)

A contract can export `model function name(parameters) -> Integer { expression }`. The expression uses mathematical integers with the same affine arithmetic and checked index reads as other proof terms. Calls expand the definition with typed named arguments. Definitions and their calls erase from the executable. [Integer model functions](10-proving-a-contract.md#define-an-integer-model-function)

A ranked model function declares `decreases` and may call itself directly in its body. Each call checks its declared `requires` clauses. The checker verifies a nonnegative rank and a positive decrease at each recursive call. A ranked model can return `Integer` or a fixed-width integer. In a proof assertion, `unfold(call)` establishes one layer of the body for an admitted call. Fixed-width proof terms include `bitwise_xor<UInt64>`, `wrapping_multiply<UInt64>`, and `word_remainder<UInt64>`, with the indicated unsigned width and a positive divisor for remainder. [Ranked model example](10-proving-a-contract.md#unfold-a-ranked-model-function)

A contract can also export a `model lemma name(parameters) { requires … ensures … proof { assert … } }`. Each declaration proves its guarantee under its requirements. Use `apply Alias.name(arguments)` in a proof block to establish the guarantee after checking the requirements at that point. Use `using(Alias.name(arguments))` inside a scoped proof hint to apply the lemma at the hint's local indices. A model lemma's proof can use earlier model lemmas from the same contract by name. A lemma with `decreases` may use `apply` to call itself at a checked smaller nonnegative rank. [Public model lemmas](10-proving-a-contract.md#apply-a-public-model-lemma) · [Ranked lemmas](10-proving-a-contract.md#prove-a-lemma-by-decreasing-rank)

A lemma whose first parameter is a shared borrow of an opaque type can declare `proof { abstract }`. The selected implementation supplies `model lemma name(parameters) { assert … }` with the same parameter names and types. Its assertions may use private representation fields. The checker verifies the public conclusion from the public requirements in that representation. Clients apply the lemma to use the conclusion without accessing those fields. An application can use `old(owner)` to refer to an entry parameter after a call has consumed it.

`exists(index, end, predicate, witness)` checks the same range at a supplied witness and the predicate with that witness substituted for the fresh binder. The predicate supports conjunctions of integer comparisons, including initialized sequence reads at affine subscripts. Each read needs its own established bounds. The proof introduces no runtime binding for the index. [Witnessed claims](10-proving-a-contract.md#give-an-index-as-a-witness)

Integer proof terms can select fields of copyable record elements in a named array or slice, such as `rows[index].key` or `old(rows[index].value.number)`. Each access needs an in-bounds index. The checkers relate fields to whole-record stores and keep observations across writes to established disjoint indices, including writes through a subslice. A write that may overlap invalidates the prior observation. [Typed storage](../compiler/front-end.md#typed-storage-and-ownership-facts)

`same_elements(left, right)` compares the entire initialized contents of two `Storage<Element>` places of the same type, including the identity of any owned element. The operands can name record fields and entry snapshots such as `old(vector)`. Use it as a positive assertion, loop invariant, or postcondition, including in a result match. [Typed storage](../compiler/front-end.md#typed-storage-and-ownership-facts)

`mapped_elements(destination, source, start, count, function, ...)` checks a pointwise transform between integer slices or initialized storage ranges of the same element type. Each destination element equals the named total effect-free function applied to the source element at the same relative index and any supplied scalar arguments. The scalar signature uses the sequence element type for every argument and the result. [Range proofs](10-proving-a-contract.md#prove-a-pointwise-transform)

`calls(operation)` counts direct invocations of a named local operation in the current function call. `sum_returns(operation)` sums their actual unsigned scalar return values. Both are erased mathematical naturals that start at zero and can track the same operation in one function. [Call accounting](10-proving-a-contract.md#count-direct-calls-in-a-proof)

`requires stable_file(file)` opens a theorem under the explicit premise of one immutable borrowed regular descriptor with fixed contents and extent. `file_extent(file)` and `file_image(file)` are erased terms for its size and bytes. [Stable file premises](10-proving-a-contract.md#state-a-stable-file-premise)

`same_elements_except(entries, index)` checks an in-bounds exception in a named mutable slice parameter of copyable elements. Every other element retains its complete entry value. Use it as a positive postcondition or proof assertion. The guarantee supports scalar and record field reads through the unchanged ranges, including when the call borrows a subslice. [Typed storage](../compiler/front-end.md#typed-storage-and-ownership-facts)

An indexed observation through a subslice uses an element offset relative to the backing storage. If a helper returns the first element of `&values[1..3]`, a write to `values[2]` preserves the observed value at index 1. A write that may overlap index 1 invalidates that observation for subsequent reads. Entry snapshots still refer to the earlier contents. [Typed subslice proofs](../../bootstrap/tests/stage_one/typed_subviews.rs)

`same_allocation(left, right)` states that two same-type storage owners refer to the same backing allocation, or both have zero capacity and no backing. It accepts the same named places, entry snapshots, and positive proof positions as `same_elements`. The predicate is erased at compile time. A write preserves backing identity and can change the initialized contents. [Typed storage](../compiler/front-end.md#typed-storage-and-ownership-facts)

---

[Contents](README.md)

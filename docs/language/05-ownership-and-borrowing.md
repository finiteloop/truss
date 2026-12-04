# 5. Ownership, borrowing, and slices

An array owns its elements. A slice lends a view of those elements for an operation. An owned resource such as a `ByteRegion` or a file handle adds a responsibility. Every returning path must release the owner or transfer it to somewhere that can take responsibility for it.

## Lend an array

A local array of type `[UInt16; 4]` holds four initialized elements. Write `&values` to lend a read-only view and `&mutable values` to lend a writable view. The corresponding parameter types are `&Slice<UInt16>` and `&mutable Slice<UInt16>`. A slice's `len` and indices count elements. For example, a view of two `UInt16` elements has `len == 2`.

A range `start..end` includes `start` and stops before `end`. It must satisfy `start <= end <= values.len`. A range or index outside the bounds traps. A mutable view grants exclusive access to its range. A call can take two mutable views of the same array when the checker can establish that their ranges are disjoint. It can also take multiple read-only views of the same elements.

Local arrays can hold copyable records, such as an array of the `Position` records in [chapter 4](04-records-and-enums.md). Indexing copies one record. An indexed assignment replaces the whole record at that position.

In a new directory, save this dependency-free manifest as `package.truss`.

```truss
package "manual-borrowed-halves" {}
```

Save the program as `main.truss` in the same directory.

```truss
function mark_halves(left: &mutable Slice<UInt16>, right: &mutable Slice<UInt16>) -> ()
    effects { write(left), write(right) }
{
    if left.len > 0 { left[0] = 10 }
    if right.len > 0 { right[0] = 20 }
}

function main() -> UInt8 {
    let mutable values: [UInt16; 4] = [0; 4]
    mark_halves(&mutable values[0..2], &mutable values[2..4])
    if values[0] == 10 and values[2] == 20 { 0 } else { 1 }
}
```

The `write` effects declare which borrowed arguments the function may change. [Effects and host interfaces](08-effects-and-host-interfaces.md)

From the package directory, write the lock offline before running the example.

```sh
truss lock --offline .
truss run .
```

The program exits with status zero. Change the first range to `0..3` and run `truss check .`. The views now share element `2`, so the call fails the borrow check. An earlier argument's borrow stays live while the remaining arguments are evaluated.

Borrowed views are temporary. An application function with `-> &Slice<UInt8> borrows input` can return its shared `input` slice or a view derived from it. The caller can pass that result to another function while the originating storage stays live. To use a view later, keep its owner and construct a new view at the next call. A function can also return an index or range descriptor as a value and let the caller borrow from its own storage.

## Transfer an owner

Scalars and ordinary copyable records can be copied. A `ByteRegion` is an owner, so passing it by value moves it into the callee. A record containing it also moves. When you move a field, the record's other live fields remain available. Moving the entire record requires all of its fields to be live.

You can lend a live copyable record field with `&request.metadata`, or use `&mutable request.metadata` when the request is mutable. An inline array field lends a slice. The loan can refer to a field nested inside the owning record, and its sibling fields remain available after the call. Moving an enclosing field also moves the copyable fields inside it.

The following example creates a request with an owned buffer. Passing the `buffer` field to `release_buffer` moves that field. The caller still reads the request's tag. The callee reads the byte length before releasing the region.

Use a new package directory with this `package.truss`. [Packages and providers](07-packages-and-providers.md)

```truss
package "manual-owned-buffer" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}
```

Put the following listing in `main.truss`.

```truss
record Buffer { bytes: ByteRegion }
record Request { buffer: Buffer, tag: UInt8 }

function release_buffer(buffer: Buffer) -> UnsignedWord
    imports M = Memory
    effects { host_io }
{
    let bytes = buffer.bytes
    let length = bytes.len
    M.release(bytes)
    length
}

function main() -> UInt8
    imports M = Memory
    effects { host_io }
{
    let request = Request {
        buffer: Buffer { bytes: M.reserve(32) },
        tag: 7,
    }
    let length = release_buffer(request.buffer)
    if length == 32 and request.tag == 7 { 0 } else { 1 }
}
```

From the new package directory, resolve the bundled library offline and run.

```sh
truss lock --offline .
truss run .
```

The program exits successfully when it gets the requested 32 bytes. If reservation fails, `Memory.reserve` returns an empty region that still passes through `Memory.release`. Add `let repeated = release_buffer(request.buffer)` immediately after the first call and run `truss check .`. The checker rejects the second move.

The same responsibility applies to an owner inside an enum. Matching a move-only value consumes it and brings the active payload into the chosen arm. A wildcard can discard a copyable field. Give a resource payload a name so the arm can release or transfer it.

A contract can expose an `opaque resource type` with a private provider representation. A concrete record can hold a resource from a bound contract by its package name, as in `record Slot { connection: Sql.Connection }`. Lend the field to an operation with `&slot.connection`, or move it by passing `slot.connection` to an operation that consumes it. The importing package can use the resource through the selected contract. The resource's layout stays private to its provider.

A provider that holds owned fields releases or transfers each field when it closes its resource. The checker tracks availability after each field move. [Owning map example](../../library/collections/owning-map/table.md)

[Errors and cleanup](06-errors-and-cleanup.md) · [Heap storage and collections](11-generics-storage-collections.md)

---

← [Records, enums, and matching](04-records-and-enums.md) · [Contents](README.md) · [Errors and cleanup](06-errors-and-cleanup.md) →

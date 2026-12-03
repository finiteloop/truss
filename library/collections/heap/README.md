# Bounded min-heap

Use a caller-owned slice as a priority queue. Entries come out in ascending priority, with the smaller value first when priorities tie. Duplicate pairs are allowed. Start with an empty cursor and maintain the live slice through the heap operations.

## Contract guarantees

A successful insertion or removal changes the live count by exactly one. Insertion into an empty heap stores the new entry at the head. In a nonempty heap the head after insertion is either the original head or the exact inserted entry. Peek returns the exact head, and pop returns that same head from before the update. A successful pop preserves the multiset of the entire backing slice. Rejection preserves the cursor and backing slice unchanged.

Heap order across updates and a multiset relation over the changing live range remain open proof obligations. The native suite checks removal order and retained entries, including tied priorities.

[Contract](heap.truss) · [Native and replay cases](package.tests)

```sh
truss test library/collections/heap
```

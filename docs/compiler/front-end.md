# Front end

## From source to typed core

The bootstrap parser builds source trees using explicit jobs and result stacks. Elaboration resolves source names and types to numeric identities, concrete signatures, and layouts. Core validation checks initialized places, control flow, call layouts, and effects before source proof checking. The native lowering consumes the checked program. [Rust parser](../../bootstrap/src/parser/machine.rs) · [Elaboration](../../bootstrap/src/elaborate.rs#L678) · [Core validation](../../bootstrap/src/core_validate.rs#L18)

The self-hosted parser emits typed instruction records alongside signature, layout, and source-position tables. The core validator checks frame slots, stack effects, label destinations, return widths, and call signatures. Ownership checks track moves, loans, and resources through returning paths. Proof checking runs with resolved types and source positions in scope. [Compilation attempt](../../compiler/parse.truss#L1709) · [Typed core](../../compiler/typed_core.truss) · [Ownership checks](../../compiler/ownership.truss)

## Parser continuations

Both parsers use heap-backed worklists for ordinary executable nesting. The Rust parser carries typed jobs for expressions, types, and blocks. The self-hosted compiler uses a linked frame chain for executable expressions, blocks, and calls, with separate machines for constant expressions, concrete types, and generic-body syntax. Nested invocations grow scratch workspaces. Proof nesting and search have their own checking policy. [Rust jobs](../../bootstrap/src/parser/machine.rs) · [Self-hosted executable machine](../../compiler/parser_machine.truss) · [Proof checker](proof-checker.md)

### Address domains

The self-hosted parser keeps header addresses, action tags, frame offsets, and arena extents in separate catalogs. The header includes the package and proof context and each parsing driver's state. Its addresses are unique below `PARSER_FUNCTION_BASE`. Declaration tables have runtime capacities. Payload families can overlay words, so a frame field is meaningful only in the active family that initialized it. [Parser header](../../compiler/parser_state.truss) · [Action tags](../../compiler/parser_actions.truss) · [Frame fields](../../compiler/parser_frames.truss) · [Workspace layout](../../compiler/parser_workspace.truss#L4)

### Frame header and action set

Each executable frame occupies `PM_FRAME_WORDS` words and has room for the call-loan rows. The previous-frame field is zero at the root and otherwise names a live parent. The count is exact, the action belongs to the declared expression, block, or call family, and the reserved word is zero. `pm_action_group` admits declared tag ranges and leaves gaps invalid. `pm_push` validates the action and exact count before allocating. `pm_child` validates both actions, and `pm_tail` validates its replacement. The caller supplies a live current frame for child and tail transitions. [Frame width and fields](../../compiler/parser_frames.truss#L7) · [Action validation](../../compiler/parser_machine.truss#L7)

### Entry, suspension, and completion

1. `pm_push` allocates a zeroed frame at the scratch cursor, records its parent, and makes it current. Existing frames and tables keep their addresses throughout the attempt.
2. The entry action initializes every field its continuation will read. It can reserve extra scratch above its frame, such as the seen-field set for a record literal.
3. `pm_child` records the parent's next action before pushing the child above the parent's extra scratch. The parent resumes after the child completes.
4. `pm_finish` releases scratch from the child's frame start, restores the parent, and publishes the result type or status through `PM_VALUE`. The parent frame, its loans, and its extra scratch stay live. The parent reads `PM_VALUE` before scheduling another child. A non-slice result clears the view origin.
5. `pm_tail` replaces the current action in place and keeps its extra scratch. A change of family initializes every field required by the new continuation before suspension. Finishing the parent releases its frame and remaining extras in last-in, first-out order. Frame addresses stay within their parser machine.

`pm_run` saves the enclosing frame and scratch checkpoint and starts an isolated root chain. It restores those two values on success and failure. Other mutations remain in place, including changes to captures, locals, the token cursor, and emitted code. A failed step abandons the attempt, including when a child push fails after changing the parent action. Resuming a different grammar path from that checkpoint would consume partially changed semantic state. Only a dedicated capacity error requests a fresh attempt. [Machine and restoration](../../compiler/parser_machine.truss#L34) · [Scratch allocator](../../compiler/parser_workspace.truss#L289) · [Retry driver](../../compiler/parse.truss#L1579)

### Captures, ownership, and evaluation order

| Action family | State and sequencing across children |
| --- | --- |
| Binary and postfix expressions | Save source and emission positions for contextual literals. Retain the receiver capture and its previous value while evaluating the index. |
| Calls | Retain the signature, argument cursor, pending-owner state, and earlier argument loans during left-to-right evaluation. Restore earlier capture values in reverse argument order when the call completes. |
| Borrow ranges | Keep the owner captured through both range bounds and restore the capture after the closing bracket. |
| Record and variant literals | Keep initialized values, seen fields where applicable, and the enclosing pending-owner flag. An owned partial literal cannot be abandoned by an early exit. |
| Assignment | Retain the destination and its capture across index and value evaluation. Emit the bounds guard before the value child and restore the original capture on completion. |
| Blocks and matches | Keep local and cleanup checkpoints, branch result types, arm bindings, and seen variants. |
| Storage initialization | Require a free reservation and hold a fresh exclusive reservation while evaluating the value. |
| Channel sends | Check that the captured endpoint is still valid after evaluating the payload. |

### Regression boundary

The protocol tests cover the frame and header schemas, declared and reserved tags, invalid frame widths, retention of parent loans and scratch, and restoration on nested success and failure. Deep-source tests exercise parser, elaboration, and lowering together. [Protocol regression](../../bootstrap/tests/stage_one/parser_protocol.rs) · [Deep source regression](../../bootstrap/tests/scalability.rs#L117)

## Capacity and allocation

The self-hosted lexer counts tokens to size the token workspace. Parser table offsets and capacities come from a runtime plan. The driver discards the attempt on a dedicated table-exhaustion status, doubles the indicated plan entry, allocates fresh storage, reloads metadata, and retries. Syntax, type, ownership, and proof failures return through their own diagnostics. Checked size arithmetic and fallible allocation guard the major source, parser, proof, and native buffers. The Rust bootstrap uses fallible reservations for major buffers. Ordinary Rust allocation for boxed syntax, strings, and some worklists can still terminate the process on memory exhaustion. [Token counting](../../compiler/package_tokens.truss#L165) · [Workspace plan and growth](../../compiler/parser_workspace.truss#L21) · [Typed workspace allocation](../../compiler/workspace.truss) · [Rust artifact reservation](../../bootstrap/src/artifact.rs#L67)

The workspace plan's checked word extent applies to parser storage. Native emission has separate bounds. AArch64 uses bounded branch displacements, Darwin Mach-O checks the width of its file-offset fields, and Linux ELF checks image extents. The static amd64 writer also caps text and thunk bytes below the signed `rel32` range. A failed size or allocation check in emission prevents publication of a partial executable. [AArch64 branches](../../compiler/encode.truss#L1178) · [Mach-O limits](../../compiler/macho.truss#L8) · [ARM64 ELF sizing](../../compiler/elf.truss#L10) · [amd64 ELF sizing](../../compiler/elf_amd64.truss#L4) · [Native code](native-code.md)

The bootstrap's amd64 emitter uses a heap-backed worklist for nested expressions, blocks, and calls. Specialized storage and host operations retain a nesting limit, and inline literals have a separate size limit. Source parsing and proof checking have separate resource policies. [amd64 lowering](../../bootstrap/src/amd64_codegen/lowering.rs) · [Bootstrap amd64 limits](../../bootstrap/src/amd64_codegen.rs#L24)

## Generic specialization

An instance is identified by its resolved template and concrete type arguments. Package scope and the selected binding distinguish otherwise identical templates or layouts. Elaboration substitutes the concrete types, checks the instantiated signature and contracts, and uses the resolved layouts in calls. Named layouts resolve over dependency worklists, and concrete layout properties are computed from the children. [Rust elaboration](../../bootstrap/src/elaborate.rs) · [Self-hosted generic functions](../../compiler/generic_functions.truss) · [Concrete layouts](../../compiler/concrete_layout_worklist.truss)

The parameter-flow graph tracks dependencies between generic parameters and marks edges that grow a type. Expansion checks changed discovery frontiers for strongly connected components. A growing edge within such a component implies an expanding cycle and is rejected. Repeated instances on an unchanged graph reuse its validation. [Generic expansion](../../compiler/generic_expansion.truss)

## Typed storage and ownership facts

The initialized extent describes the live prefix of a typed allocation. An append adds the element at the next index. Popping or transferring a resource element moves its owner. The checker tracks backing identity independently of contents and initialized length. Zero-capacity storage has no backing. Moving an owner retains its contents version. A transfer records the source window and destination offset. A write creates a new version for the affected storage, and `old` selects the entry version.

Proofs of sequence equality can compose bounded chains of prefix facts whose extents and premises cover the current path. A record-field observation identifies the backing version, absolute element index, and field. A subview contributes its base offset. After a write, the checker can follow the earlier version for a disjoint point, including a point that the program has not yet read. Replay checks those structural relationships along with the affine certificates. [Bootstrap sequence checker](../../bootstrap/src/proof_sequence.rs) · [Self-hosted record writes](../../compiler/package_proof_affine_record_writes.truss) · [Sequence frame regressions](../../bootstrap/tests/stage_one/sequence_frame.rs)

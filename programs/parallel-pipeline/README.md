# Parallel buffer pipeline

A producer sends owned byte buffers to a scoped worker through a bounded channel. The worker transforms each buffer in place and sends it back on a second channel. The program runs two cases on arm64 macOS.

In the first case, the input queue holds two 4 KiB frames. A third send gets its buffer back unchanged. The worker forwards the first transformed frame and returns the second in its task result when the output queue is full. The parent checks all bytes of both outputs against a sequential calculation and releases both buffers.

In the second case, the parent requests cancellation before publishing a frame. The worker checks the token after receiving the frame and returns the same buffer without transforming it. The parent joins the worker, checks the returned bytes, and reclaims both channels. The worker uses a bounded polling loop and reports failure if it spends that budget before a frame arrives.

From the repository root on ARM64 macOS, build with the installed Truss toolchain to retain a proof receipt. Run the workspace executable, then replay the receipt.

```sh
truss build programs/parallel-pipeline
programs/parallel-pipeline/build/aarch64-apple-darwin/workspace/parallel-pipeline
truss check programs/parallel-pipeline --replay-only
```

A successful run prints one line and exits with status 0. Statuses 1 and 2 indicate channel allocation failure, 3 indicates input staging failure, 4 indicates thread creation failure, 5 indicates failure to publish the cancellation frame, and 6 indicates an unexpected result. The cancellation run adds 10 to those statuses.

The compiler checks that each path consumes or transfers its live owners and that a rejected send returns the buffer with its bytes unchanged. The frame routines have checked termination claims and verify bounds on every read and write. The byte comparison and work scheduling are exercised by the executable. [Scoped tasks and channels](../../docs/language/16-concurrency.md)

After building with the self-hosted compiler, use the bootstrap to check compiler lowering of the linked channel operations and the thread start and join calls. The channel checks cover the typed payload copies, publication order, allocation and reclamation. The checks assume live descriptors and valid stack operands at each operation entry. [Channel operations and linked checks](../../docs/compiler/native-verification.md#scoped-concurrency)

```sh
truss-bootstrap verify programs/parallel-pipeline --host \
    --image programs/parallel-pipeline/build/aarch64-apple-darwin/workspace/parallel-pipeline
```

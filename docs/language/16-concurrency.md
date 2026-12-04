# 16. Concurrent programs

Truss lets you move a value into a task, lend disjoint slices to parallel workers, send owners through bounded channels, and share protected state through a mutex. Choose the primitive by deciding who needs to own or borrow the data while the work runs. Both compilers support these operations on ARM64 macOS and in static ARM64 and amd64 Linux executables. Managed Linux SQLite and Rustls profiles have their own operation scopes. [Concurrency design](../compiler/native-verification.md#scoped-concurrency)

## Start a task and join it

`spawn(worker, value)` takes a named function and moves one transferable value into it. The worker must have a checked termination claim and no preconditions or process-wide effects such as `host_io`. The call returns `Success(task)` or `Error(original)`. On startup failure, the caller gets the original argument back and decides whether to run the work sequentially, return it, or release it.

This example uses a pure worker and returns the original number if the task cannot start.

```truss
function increment(value: UInt64) -> UInt64 terminates {
    wrapping_add(value, UInt64(1))
}

function increment_in_task(value: UInt64) -> Result<UInt64, UInt64> effects { host_io } {
    match spawn(increment, value) {
        Success(task) => Success(join(task)),
        Error(original) => Error(original),
    }
}
```

The task handle stays local to the function that starts it. `join` waits for completion, consumes the handle, and returns the result. Each path out of the function, including an early `return` or `try` exit, must consume the handle. A task that returns `()` can be joined using `defer join(task)`. When the result contains an owner, join explicitly and account for that owner.

The worker can take a final `token: &Cancellation` parameter and declare `read(token)`. Call `request_cancellation(task)` to publish a flag. The worker polls it with `cancellation_requested(token)` at points where it can exit safely. It can finish before observing the request, and the caller still joins it. Decide which values the worker returns after stopping and which it cleans up before returning.

Starting the task publishes the argument and the caller's preceding writes to its storage. Joining makes the worker's writes visible to the caller. Transferable values include scalars, byte regions, typed storage, endpoints, mutex handles, and supported aggregates of these types. The argument and result fit within seven and eight ABI words respectively. Opaque host file and socket handles stay with their owner.

## Lend independent slices in parallel

Use `parallel_each` when two invocations can work on disjoint mutable slices. Each can also read the same shared slice. The compiler checks that both writable ranges are disjoint from each other and from the shared slice. Both invocations finish before the call returns `true`. If startup fails, the call returns `false` before either invocation runs, so the caller can do both pieces of work sequentially.

Make a package to add a shared offset to both halves of a byte array.

```sh
work=$(mktemp -d)
loans="$work/parallel-loans"
mkdir "$loans"
```

Save this as `$loans/package.truss`.

```truss
package "parallel-loans" {}
```

Save this as `$loans/main.truss`.

```truss
function offset_values(values: &mutable Slice<UInt8>, offsets: &Slice<UInt8>) -> ()
    effects { read(values), write(values), read(offsets) }
    terminates
{
    if offsets.len == 0 { return }
    let offset = offsets[0]
    let mutable index: UnsignedWord = 0
    while index < values.len invariant index <= values.len decreases values.len - index {
        values[index] = wrapping_add(values[index], offset)
        index = index + 1
    }
}

function main() -> UInt8 effects { host_io } {
    let mutable values: [UInt8; 4] = [248, 10, 20, 30]
    let offsets: [UInt8; 1] = [8]
    if parallel_each(offset_values, &mutable values[0..2], &mutable values[2..4], &offsets) == false {
        offset_values(&mutable values[0..2], &offsets)
        offset_values(&mutable values[2..4], &offsets)
    }
    if values[0] == 0 and values[1] == 18 and values[2] == 28 and values[3] == 38 { 0 } else { 1 }
}
```

```sh
truss lock --offline "$loans"
truss run "$loans"
```

The program exits with status zero after observing each updated byte. In this call `values[0..2]` and `values[2..4]` have no overlapping indices. Try changing just the second loan in the `parallel_each` call to `values[1..4]` and running `truss check "$loans"`. The checker rejects the overlapping mutable loans. Restore the original slice afterward.

`offset_values` is the same terminating function in both paths. Its effects authorize only accesses to its own slices. One invocation runs in a new thread and the other on the calling thread, which then joins the new thread. [Parallel transform fixture](../../bootstrap/tests/fixtures/parallel-transform/transform.truss) · [Executable verification scope](../compiler/native-verification.md#scoped-concurrency)

## Move data through bounded channels

`channel<Element>(capacity)` returns a `Result<Channel<Element>, AllocationError>`. A successful channel has one typed sender and one typed receiver. Each endpoint has one owner and can move into a task along with its other arguments. Messages arrive in the order they were sent, and the queue has a fixed capacity. Elements can occupy up to seven ABI words.

| Operation | Outcome |
| --- | --- |
| `try_send(sender, value)` | `Sent` transfers ownership to the queue. `SendFull(value)` and `SendClosed(value)` return the value to the caller. |
| `try_receive(receiver)` | `Received(value)` transfers the earliest queued value to the caller. `Empty` and `Closed` carry no value. |
| `close_sender(sender)` | Consumes the sender. The receiver can drain queued values. |
| `request_receiver_close(receiver)` | Publishes a request to stop accepting sends. An already admitted send can still publish. |
| `try_close_receiver(receiver)` | Reclaims the queue after the sender has closed and the queue is empty. `ReceiverBusy(receiver)` returns the receiver so the caller can keep draining or try again. |

Sending and receiving return promptly on full and empty queues. The program chooses whether to retry, return backpressure to a producer, or stop. Channel creation and reclamation use `host_io`. The worker can send, receive, and publish close flags within its restricted effects.

From the repository root on Apple Silicon macOS, build the pipeline to save a proof receipt. Run the workspace executable to see backpressure and cancellation with move-only values, then replay the source proofs.

```sh
package=programs/parallel-pipeline
truss build --offline "$package"
"$package/build/aarch64-apple-darwin/workspace/parallel-pipeline"
truss check "$package" --replay-only
```

```text
parallel pipeline verified both frames, backpressure, and cancellation
```

The pipeline passes byte regions through two channels. The parent fills the two-slot input queue and gets its third buffer back unchanged. The worker consumes the first two buffers and transforms each in place. The one-slot output queue takes the first buffer, and the worker returns the second in its join result. The parent checks both results and releases both regions.

In the cancellation case, the parent publishes cancellation before sending a frame. The worker checks the token after receiving the frame and returns the region unchanged. Its deferred `close_sender` runs on every exit. The parent closes its input sender, joins the task, drains outstanding messages, and reclaims the queues. The worker has a bounded polling loop and can report that it ran out of polls. The source checks ownership and preservation on rejected sends. The executable exercises both scenarios and compares the resulting bytes with their expected values. [Pipeline source and checks](../../programs/parallel-pipeline/README.md)

## Share state under an invariant

Use a mutex when tasks need to update the same record. `mutex(initial, invariant)` checks the initial copyable record of up to seven ABI words against a named, terminating read-only predicate. Creation returns a handle or an error for a rejected state or allocation failure. `share_mutex` makes an additional owned handle if it can acquire the lock. Release the handles when their owners finish. The allocation is freed after the final release.

`try_update_mutex` takes a named terminating callback that gets an exclusive borrow of a private candidate record. After the callback, the predicate runs again. `Updated` commits the candidate, `Rejected` preserves the previous state, and `Busy` means the lock was unavailable. `snapshot_mutex` gives the caller a copy of the state or `None` when the lock is busy. In this example adapted from the native mutex regression, `invalid` proposes a state that violates `ordered`. [Mutex regression](../../bootstrap/tests/stage_one/mutex.rs)

```truss
record Bounds { low: UInt64, high: UInt64 }

function ordered(value: &Bounds) -> Bool effects { read(value) } terminates {
    value.low <= value.high
}

function invalid(value: &mutable Bounds) -> () effects { write(value) } terminates {
    value.low = 14
    value.high = 12
}

function main() -> UInt8 effects { host_io } {
    let handle = match mutex(Bounds { low: 2, high: 4 }, ordered) {
        Success(found) => found,
        Error(_) => { return 1 },
    }
    defer release_mutex(handle)
    match try_update_mutex(handle, invalid) {
        Rejected => {},
        Updated => { return 2 },
        Busy => { return 3 },
    };
    match snapshot_mutex(handle) {
        Some(state) => if state.low == 2 and state.high == 4 { 0 } else { 4 },
        None => 5,
    }
}
```

Create a fresh package, save the program as `main.truss`, and run it.

```sh
mutex_demo=$(mktemp -d)
printf 'package "invariant-mutex" {}\n' > "$mutex_demo/package.truss"
# Save the program above as "$mutex_demo/main.truss" before continuing.
truss lock --offline "$mutex_demo"
truss run "$mutex_demo"
```

It exits with status zero when the update is rejected and the snapshot still contains `2` and `4`. The invariant constrains the values any task can observe through the mutex. Deadlock freedom, progress, and fairness depend on how tasks retry, wait, and use shared resources.

The web database service supervises child processes for database work while a reactor handles HTTPS connections. Each process has its own address space and can perform socket and file I/O. Open handles inherited by a worker can still refer to shared host state, such as a file position. Call `ProcessWorkers.start_worker` while the supervisor has no live scoped tasks. The child resumes at that call site with a copy of the caller's state, and scoped threads belong to the process that created them. [Effects and host interfaces](08-effects-and-host-interfaces.md) · [Process worker contract](../../library/system/process-workers/process_workers.truss)

---

← [Project — Build a directory manifest](15-directory-manifest.md) · [Contents](README.md) · [Capstone — Build a web database service](17-http-service.md) →

# Transactional outbox

Commit a revision-checked state change and an outbound message together. A receipt keyed by operation ID remains available when the caller loses the commit response. State and messages are opaque byte sequences. [Contract](outbox.truss) · [SQLite provider](sqlite/)

## Transaction lifecycle

1. Initialize the store and close the returned handle. Use `prepare_seed` with the key, starting revision, and state to install a new state key. Stage and commit the seed as a write.
2. Use `prepare_stage` to open a write transaction. Bind the state key, expected revision, positive operation ID, next state, and outbound message. Each bind consumes the statement and returns its successor on success. A failed bind closes the statement. An unused statement can be closed explicitly.
3. Call `stage` on the bound statement. A successful stage transfers a prepared write. Call `commit` once and close its confirmed handle, or call `abort` to abandon the write. Both state and message become visible on commit.
4. If a stage reports a conflict or a commit outcome is unknown, use `prepare_receipt` with the original inputs and read it with `read_receipt`. A row that matches confirms the original revision. A row that differs means the operation ID was used for different input. A missing receipt after a stage conflict identifies a stale or missing state revision. After an unknown commit, an absent receipt is a read observation. Reattempt with the same operation ID and inputs so the revision check and unique operation key guard against duplicates.

The SQLite provider takes a NUL-terminated absolute file path. It prepares fixed SQL statements and binds values as separate parameters. It appends the state revision and outbound message in one transaction and retains prior revisions and receipts. Read the latest state by key and the durable message by operation ID. Each successful read owns its row until the caller closes it. SQLite and the filesystem supply transaction and durability behavior. Truss checks resource ownership and row access across the provider operations. Dispatch is a separate operation.

## Counter fixtures

The fixtures seed a counter at value `41`, revision `7`. Operation `501` records value `42` and `counter.changed` at revision `8`. The replay fixture checks statement-role rejection, visibility before commit, matching replay, changed input, and stale revisions. The uncertain-commit fixture discards the outcome after either an abort or a successful commit and checks the receipt and values through new connections.

```sh
truss test library/database/sql/outbox
truss-bootstrap test library/database/sql/outbox
```

The runtime fixtures use the system SQLite provider on Darwin ARM64. The Linux fixtures need an approved native SQLite link profile and a Linux runner.

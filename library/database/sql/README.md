# SQL lifecycle

Use one connection model for preparing statements, binding values, reading rows, and running transactions across drivers. Drivers choose the SQL dialect, parameter and row limits, and connection target format. [SQLite on Darwin](../sqlite/system/macos/README.md) · [SQLite on Linux](../sqlite/system/linux/README.md) · [PostgreSQL](../postgres/client/macos/README.md)

## Contract guarantees

Statement and transaction operations transfer the connection owner with its resulting state, including on rejection. Row access requires a checked row-ready fact, and finishing a statement returns an idle connection. The driver copies successful byte bindings, so the caller can reuse its input buffer. A commit with an unknown outcome returns a retired owner for cleanup. Resolve the transaction’s effects before retrying it.

The step cancellation flag is checked before starting work. A canceled step returns an owner that can still step and preserves its local statement state and current row. Invalid-state and missing-parameter results also preserve that snapshot. A driver that supports in-flight cancellation can supply a counted session secret. Pass exactly that prefix with the original target. A successful dispatch means the request was sent. Read the statement outcome on the original session. [Contract](sql.truss)

The shared contract still needs a proof linking successful byte bindings to their exact indexed values and a typed row model connecting column metadata, byte access, and provider row capture. SQLite's native copied-binding and row-lifetime behavior remains a provider premise.

## Scripted driver

Use the deterministic driver to test caller state transitions without a database. With `:memory:`, run `SELECT ?1, ?2, ?3` to read back bound values. Use `SELECT value FROM counter` and `UPDATE counter SET value = ?1` to observe commit and rollback. The `:commit-unknown:` target exercises retirement after an unconfirmed commit. [Scripted provider](scripted/scripted_sql.truss) · [Tests](package.tests)

```sh
truss test library/database/sql
truss-bootstrap test library/database/sql
```

## Self-hosted publication

The published scripted binding initializes its typed storage in the first accepted prepare or transaction. The standalone fixture records the remaining self-hosted proof gap when allocation and initialization occur together. [Publication fixture](tests/publication-init)

```sh
probe=library/database/sql/tests/publication-init
truss-bootstrap proof check "$probe"
truss proof update "$probe"
```

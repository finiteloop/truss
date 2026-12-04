# 12. Testing Truss programs

A Truss test is a package with a normal `main`. It can use the same imports, effects, and proof clauses as a program. `truss test` reads `package.tests` and checks or runs the package at `tests/<name>/` for each case. Each test package has its own manifest and lockfile.

The installed test runner uses the toolchain's target. Use `--target` to select a different target explicitly. Create the corresponding locks for the test packages before running the suite. Runtime cases need an executable target for the host, and affected selection keeps a baseline for each target.

Put one case per line. Names use ASCII letters, digits, hyphens, and underscores. A bare name means build and run, with a zero exit status required. Add an expectation after the name to check source without running it.

| Manifest entry | Passing result |
| --- | --- |
| `wrapped` | The package builds and the executable exits zero. |
| `wrapped run tracked` | The executable is repeatable from its compiled inputs and exits zero. Add case-relative fixture paths after `tracked` if it reads fixture files. |
| `bounds check` | The compiler accepts the source and its proofs. |
| `wrapped-replay at tests/wrapped replay` | The compiler checks the current proof obligations using a retained receipt. Generate it with a build or a runtime case using the same package and shared sources. |
| `forged-count reject proof.assertion` | Source checking fails with `proof.assertion`. The package still needs a valid lock and its pinned dependencies. |

Give each test a distinct name when using expectations or affected selection. The runner skips empty lines and attempts the remaining selected tests after a case fails. It exits nonzero if any selected case fails. Use `--list` to preview the cases without building them. Repeat `--case <name>` to select several exact names. Selected cases run in manifest order, and an unknown name fails before any test runs.

Use `at <directory>` after the case name to select an existing package directory relative to the suite. `--list --paths` prints package directories relative to the suite for the full manifest or exact `--case` selections. The runner rejects `--paths` with `--affected`.

A case can also use `with <directory>` before its expectation to compile with that directory's top-level Truss sources. `with .` uses the suite directory. The compiler leaves out the shared `main.truss` and uses the case's own file when both directories have a source with the same path. The merged source participates in affected selection. [HTTP client suite](../../programs/http-client/package.tests)

## Rerun affected cases

First run the complete suite successfully to record its inputs. Then use `--affected` after an edit. Add `--list` to see the decisions before running anything.

```sh
truss test
truss test --affected --list
truss test --affected
```

The compiler compares the cases with the last complete passing run. A change to the compiler, the case's source, its locked provider graph, its replay receipt, or a tracked fixture can select it again. Ordinary runtime cases run every time because they can depend on the host. Use `run tracked` when a case is deterministic and its declaration lists every fixture input. A tracked case may list zero fixture paths if it only uses compiled inputs. Fixture paths are relative to the case package. The test itself still inherits the invoking directory. Keep fixture bytes stable while the suite runs.

The lock pins the published evidence for dependencies. A deliberate change to a selected release's evidence changes the lock and selects affected cases.

If the compiler cannot use the baseline, it selects the complete suite. The summary identifies unchanged and removed cases. Only a complete passing run without a selection flag replaces the baseline. Use `--case` to run a named case directly.

## Test deque wraparound

The Deque suite uses three entries. `wrapped` runs the deque with concrete values and checks that inserting and removing at both ends preserves the expected order after wraparound. `wrapped-replay` replays the proof receipt from that same package. `forged-count` checks that the compiler rejects an assertion that insertion succeeded with a cursor whose count exceeds the buffer capacity. [Suite manifest](../../library/collections/deque/package.tests) · [Runtime case](../../library/collections/deque/tests/wrapped/main.truss) · [Rejection case](../../library/collections/deque/tests/forged-count/main.truss)

Copy the suite to try it. The installed toolchain resolves its pinned standard-library dependencies when running the cases.

```sh
work=$(mktemp -d)
deque="$work/deque"
mkdir -p "$deque/tests"
cp library/collections/deque/package.tests "$deque/"
for name in wrapped forged-count; do
    source="library/collections/deque/tests/$name"
    mkdir "$deque/tests/$name"
    cp "$source"/main.truss "$source"/package.truss "$source"/package*.lock "$deque/tests/$name/"
done
truss test "$deque" --list
truss test "$deque" --list --paths --case wrapped
truss test "$deque"
```

The named listing prints `tests/wrapped`. The suite passes after running `wrapped`, replaying its receipt, and observing the expected rejection. In the copied `tests/wrapped/main.truss`, change `cells[0] == 50` to `cells[0] == 51` in `wrapped`, then check and run that case.

```sh
truss check "$deque/tests/wrapped"
truss test "$deque" --case wrapped
```

The source check still passes. The test fails because the observed cell contains `50` and the altered `wrapped` function returns `false`. To inspect the case's exit status, use `truss run "$deque/tests/wrapped"` followed by `printf 'status %s\n' "$?"`.

## Choose what the test exercises

Source proofs can establish a statement for every input covered by the checked preconditions. A test can exercise a representative value across several operations, check a byte-for-byte format, or observe what happens against the host. In the deque example, the cell comparison observes the outcome of one concrete sequence of operations.

A contract also gives you a way to control the test environment. The Reader fixture binds a deterministic provider that returns one byte, then reports an interruption on the next read. The test checks that the caller reports the interruption and preserves its output buffer. The provider still has to satisfy the imported contract. Tests using real files, sockets, or scheduling exercise the corresponding target behavior. [Reader test](../../library/io/reader/tests/interrupted-case/main.truss) · [Deterministic provider](../../library/io/reader/tests/interrupted-case/packages/test/interrupted-reader/1.0.0/module.truss)

---

← [Generics, storage, and collections](11-generics-storage-collections.md) · [Contents](README.md) · [Reusing proofs and checking executables](13-reusing-proofs.md) →

# Comparing two local Truss compilers

Compile the same seven programs with each compiler, check their behavior against independent references, and measure runtime and verified rebuild time on Apple Silicon macOS. The suite runs offline with Python 3.9 or newer, a Truss bootstrap, two self-hosted compiler executables and their library roots.

## Benchmark list

| Program | Task | What the eval checks |
| --- | --- | --- |
| Binary telemetry | Expand run-length encoded sensor samples into a bounded output slice | Exact decoded samples, short and long runs, invalid lengths, truncated pairs and an exact-fit buffer |
| Fixed-scale decimals | Parse signed prices and quantities into a coefficient and scale | Exact signed result, preserved scale, malformed and overflowing values, excess precision and error positions |
| JSON events | Validate mixed nested records with text, arrays and numeric fields | Acceptance and rejection against Python's JSON decoder on the selected strict grammar |
| UTF-8 | Validate English, Arabic, Japanese and emoji intermixed with invalid bytes | Validity and exact start of the first invalid sequence |
| Base64 | Decode canonical padded binary fields | All decoded bytes, invalid alphabet, missing or misplaced padding and noncanonical pad bits |
| SHA-256 | Hash binary records spanning padding and block boundaries | Every digest byte against Python's hashlib |
| Inventory | Simulate 365 dependent daily replenishment decisions per seed | Exact sum of daily closing balances against a separate implementation |

## Run

From the candidate checkout, install the base revision and the candidate into separate directories. For this comparison the base revision was `39827b7`. The installer prerequisites are described in the [contributor guide](../../CONTRIBUTING.md).

```sh
bench_dir=$(mktemp -d)
git worktree add --detach "$bench_dir/base-src" 39827b7
sh "$bench_dir/base-src/tools/install-truss.sh" "$bench_dir/baseline"
sh tools/install-truss.sh "$bench_dir/candidate"

base_root="$bench_dir/baseline/share/truss"
candidate_root="$bench_dir/candidate/share/truss"
python3 tools/compiler-evals/run.py \
    --baseline "$base_root/truss-compiler" \
    --candidate "$candidate_root/truss-compiler" \
    --bootstrap "$bench_dir/candidate/bin/truss-bootstrap" \
    --baseline-root "$base_root" \
    --candidate-root "$candidate_root" \
    --out "$bench_dir/evals"
```

Choose a fresh output directory for each run. `--eval-only` runs correctness and compiler checks. The default timed run uses 12 paired rounds. `--pairs` accepts multiples of six so each build order is represented equally. `--target-ms` sets the approximate duration of a baseline batch, and defaults to 120.

Both compilers build each program against identical baseline dependency pins. The runner also resolves each program against the candidate library root. When the pins change, a third build holds the compiler fixed and changes its dependencies. This isolates the decimal library update for the current branch.

Each binary must match independent expected bytes on four seeded corpora before timing begins. Positive and negative inputs are mixed. Malformed frames, an invalidated bounds check, and a deliberately false inventory contract have distinct expected outcomes. A mismatch fails the run. Every timed invocation checks full outputs on its first pass and an eight-byte checksum accumulated over every pass. Input generation and oracle evaluation happen outside the timer.

The small-corpus benchmarks measure warm in-memory computation including process startup and framing. Each program uses a fixed amount of work for all of its configurations. The runner balances configuration order and shuffles workload order between rounds. Compare times within a workload. The practical threshold for labeling a change is a 5% paired median change with a per-workload bootstrap interval excluding zero. Use the raw rounds to inspect variation.

The result directory contains `RESULTS.md`, `results.json`, `runtime.csv`, six warm replay-build samples per compiler for each of three packages in `build-times.json`, and `manifest.json` with hashes and eval counts.

## Full-file telemetry

The streaming follow-up runs the same packet decoder with buffered file I/O. It generates a deterministic file of one million packets, writes every decoded record, then compares the full output length and SHA-256 with an independently generated expected result outside the timer. The input and temporary output files are removed after a successful run.

```sh
python3 tools/compiler-evals/stream.py \
    --baseline "$base_root/truss-compiler" \
    --candidate "$candidate_root/truss-compiler" \
    --bootstrap "$bench_dir/candidate/bin/truss-bootstrap" \
    --baseline-root "$base_root" \
    --out "$bench_dir/stream"
```

The stream runner emits `stream.json` with byte counts, hashes, all timings and the paired comparison. The defaults are six measured pairs after a warmup on each build. The timer includes the native process reading and writing locally cached files. It ends after closing the output and does not force a durable disk sync.

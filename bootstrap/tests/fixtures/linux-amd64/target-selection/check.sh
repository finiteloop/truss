#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-target-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

darwin=aarch64-apple-darwin
linux=aarch64-unknown-linux-gnu
amd64=x86_64-unknown-linux-gnu
for compiler in "$bootstrap" "$self_hosted"; do
    "$compiler" --help > "$work/help"
    grep -F "The supported targets are $darwin, $linux, and $amd64." "$work/help" > /dev/null
    grep -E 'build-native --self-hosted LINUX_PROFILE \[--target [^]]+\] \[--replay-only\]' "$work/help" > /dev/null
done
suite="$work/suite"
app="$suite/tests/target-check"
reference="$work/reference"
mkdir -p "$app" "$reference"
printf '%s\n' 'target-check check' > "$suite/package.tests"
cat > "$app/package.truss" <<'TRUSS'
package "target-selection" {}
TRUSS
cat > "$app/main.truss" <<'TRUSS'
function main() -> UInt8
    ensures result == 0
    terminates
{
    0
}
TRUSS
cp "$app/"*.truss "$reference/"
for target in "$darwin" "$linux" "$amd64"; do
    "$bootstrap" lock --offline --target "$target" "$reference"
    "$self_hosted" lock --offline --target "$target" "$app"
done
for name in package.lock "package.$linux.lock" "package.$amd64.lock"; do
    cmp "$app/$name" "$reference/$name"
done
printf '%s\n' 'C0 and C2 standalone lock bytes agree for all three triples'

for target in "$darwin" "$linux"; do
    "$self_hosted" build --locked --offline --target "$target" "$app"
    "$self_hosted" check --locked --offline --replay-only --target "$target" "$app"
    test -f "$app/build/$target/target-selection"
    "$self_hosted" test --target "$target" "$suite"
    test -s "$suite/build/$target/.test-baseline"
done
"$app/build/$darwin/target-selection"
machine=$(od -An -tu1 -j18 -N2 "$app/build/$linux/target-selection" | xargs)
test "$machine" = '183 0'
printf '%s\n' 'ARM64 artifact and test baseline directories are distinct; both replay'

"$self_hosted" test --target "$darwin" "$suite" --list --paths > "$work/darwin-paths"
"$self_hosted" test --target "$amd64" "$suite" --list --paths > "$work/amd64-paths"
cmp "$work/darwin-paths" "$work/amd64-paths"
test -s "$work/amd64-paths"
"$self_hosted" build --locked --offline --target "$amd64" "$app"
"$self_hosted" check --locked --offline --replay-only --target "$amd64" "$app"
machine=$(od -An -tu1 -j18 -N2 "$app/build/$amd64/target-selection" | xargs)
test "$machine" = '62 0'
# The suite contains only a source check, so amd64 metadata can exercise
# target-isolated affected selection without running an amd64 child here.
"$self_hosted" test --target "$amd64" "$suite"
test -s "$suite/build/$amd64/.test-baseline"
"$self_hosted" test --target "$amd64" "$suite" --affected --list > "$work/amd64-affected"
printf 'target-check\tcheck\tunchanged\n' > "$work/amd64-expected"
cmp "$work/amd64-expected" "$work/amd64-affected"
for name in package.lock "package.$linux.lock" "package.$amd64.lock"; do
    cmp "$app/$name" "$reference/$name"
done
printf '%s\n' 'amd64 builds and replays the scalar fixture and uses its own check-only test baseline'

# A real locally bound package activates development-lock resolution.
for fixture in "$work/c0-workspace" "$work/c2-workspace"; do
    mkdir -p "$fixture/app" "$fixture/contract" "$fixture/provider"
    cat > "$fixture/truss.workspace" <<'TRUSS'
package test/target-counter 1.0.0 contract
package test/target-counter/inline 1.0.0 provider
TRUSS
    cat > "$fixture/contract/package.truss" <<'TRUSS'
package "test/target-counter" {}
TRUSS
    cat > "$fixture/contract/counter.truss" <<'TRUSS'
contract TargetCounter { function value() -> UInt8 ensures result == 0 }
TRUSS
    cat > "$fixture/provider/package.truss" <<'TRUSS'
package "test/target-counter/inline" {
    requires TargetCounter from "test/target-counter" version "1.0.0"
}
TRUSS
    cat > "$fixture/provider/counter.truss" <<'TRUSS'
implementation InlineCounter of TargetCounter {
    function value() -> UInt8 { 0 }
}
TRUSS
    cat > "$fixture/app/package.truss" <<'TRUSS'
package "target-workspace-selection" {
    requires TargetCounter from "test/target-counter" version "1.0.0"
    bind TargetCounter to provider "test/target-counter/inline" version "1.0.0"
}
TRUSS
    cat > "$fixture/app/main.truss" <<'TRUSS'
function main() -> UInt8 imports Counter = TargetCounter { Counter.value() }
TRUSS
    "$bootstrap" proof update "$fixture/provider"
done
for target in "$darwin" "$linux" "$amd64"; do
    "$bootstrap" lock --offline --target "$target" "$work/c0-workspace/app"
    "$self_hosted" lock --offline --target "$target" "$work/c2-workspace/app"
done
for name in package.dev.lock "package.$linux.dev.lock" "package.$amd64.dev.lock"; do
    cmp "$work/c0-workspace/app/$name" "$work/c2-workspace/app/$name"
done
printf '%s\n' 'C0 and C2 workspace development lock bytes agree for all three triples'

for target in "$darwin" "$linux"; do
    app="$work/c2-workspace/app"
    "$self_hosted" build --locked --offline --target "$target" "$app"
    "$self_hosted" check --locked --offline --replay-only --target "$target" "$app"
    test -x "$app/build/$target/workspace/target-workspace-selection"
done
printf '%s\n' 'ARM64 workspace artifacts and receipts use their distinct target directories'

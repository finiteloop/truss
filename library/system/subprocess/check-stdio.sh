#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-stdio.sh PLATFORM BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
platform=$1
case "$platform" in
    darwin)
        target=aarch64-apple-darwin
        variant=macos
        case_name=stdio
        ready_case=stdio-ready
        ready_reject_case=stdio-ready-reject
        reject_case=reject-host
        ;;
    linux)
        target=aarch64-unknown-linux-gnu
        variant=linux
        case_name=linux-stdio
        ready_case=linux-stdio-ready
        ready_reject_case=linux-stdio-ready-reject
        reject_case=reject-linux-host
        ;;
    *) printf 'unsupported subprocess fixture platform %s\n' "$platform" >&2; exit 2 ;;
esac
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-subprocess-stdio.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

release="$here/system"
published="$release/$variant"
provider="$work/provider"
implementation="$provider/$variant"
mkdir -p "$implementation"
cp "$release/package.truss" "$release/package.lock" "$provider/"
cp "$published/"*.truss "$published/package.proof" "$implementation/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$provider"
definition="${platform}_subprocess.truss"
for compiler in "$bootstrap" "$self_hosted"; do
    env PATH=/nonexistent "$compiler" proof check "$provider" --target "$target"
    rm "$implementation/package.proof"
    env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target"
    cmp "$published/package.proof" "$implementation/package.proof"
    sed -e '/    function read_stdout(/,/    function write_stdin(/{' -e '/if count > offered/d' -e '}' \
        "$published/$definition" > "$implementation/$definition"
    if env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target" > "$work/reject-count.log" 2>&1; then
        printf 'accepted an unbounded stdout count: %s\n' "$compiler" >&2
        exit 1
    fi
    grep -Fq read_stdout "$work/reject-count.log" || { cat "$work/reject-count.log" >&2; exit 1; }
    cmp "$published/package.proof" "$implementation/package.proof"
    sed 's/stdout_readable: readable,/stdout_readable: true,/' "$published/$definition" > "$implementation/$definition"
    if env PATH=/nonexistent "$compiler" proof update "$provider" --target "$target" > "$work/reject-direction.log" 2>&1; then
        printf 'published readiness for an unrequested direction: %s\n' "$compiler" >&2
        exit 1
    fi
    grep -Fq wait_stdio_ready "$work/reject-direction.log" || { cat "$work/reject-direction.log" >&2; exit 1; }
    cmp "$published/package.proof" "$implementation/package.proof"
    cp "$published/$definition" "$implementation/"
done

app="$work/app"
ready="$work/ready"
reject_direction="$work/reject-direction"
mkdir "$app" "$ready" "$reject_direction"
cp "$here/tests/stdio/main.truss" "$here/tests/$case_name/package.truss" "$here/tests/$case_name/package.lock" "$app/"
cp "$here/tests/stdio-ready/main.truss" "$here/tests/$ready_case/package.truss" "$here/tests/$ready_case/package.lock" "$ready/"
cp "$here/tests/stdio-ready-reject/main.truss" "$here/tests/$ready_reject_case/package.truss" \
    "$here/tests/$ready_reject_case/package.lock" "$reject_direction/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app" "$ready" "$reject_direction"
for stage in c0 c2; do
    compiler=$bootstrap
    if [ "$stage" = c2 ]; then compiler=$self_hosted; fi
    "$compiler" check --offline --locked --replay-only --target "$target" "$app"
    "$compiler" build --offline --locked --replay-only --target "$target" "$app" -o "$work/$stage"
    env PATH=/nonexistent "$compiler" build --offline --locked --target "$target" "$ready"
    env PATH=/nonexistent "$compiler" check --offline --locked --replay-only --target "$target" "$ready"
    cp "$ready/build/$target/subprocess-stdio-ready" "$work/ready-$stage"
    if env PATH=/nonexistent "$compiler" check --offline --locked --target "$target" --diagnostic-format=json \
        "$reject_direction" > "$work/reject-direction-$stage.log" 2>&1; then
        printf 'caller proved readiness for an unrequested direction: %s\n' "$compiler" >&2
        exit 1
    fi
    grep -Fq '"code":"proof.assertion"' "$work/reject-direction-$stage.log"
done

reject="$work/reject"
mkdir "$reject"
cp "$here/tests/$reject_case/"*.truss "$here/tests/$reject_case/package.lock" "$reject/"
if "$bootstrap" check --offline --locked --target "$target" "$reject" > "$work/reject-c0.log" 2>&1; then exit 1; fi
if "$self_hosted" check --offline --locked --target "$target" "$reject" > "$work/reject-c2.log" 2>&1; then exit 1; fi
grep -Fq "external function ${platform}_subprocess_spawn_stdio is only available in a provider" "$work/reject-c0.log"
grep -Fq 'invalid external function declaration or unaudited host binding' "$work/reject-c2.log"

if [ "$platform" = darwin ]; then
    "$bootstrap" verify "$app" --host --image "$work/c2" > "$work/linked.log"
    grep -Fq 'scope bounded explicit child argv/envp, private file actions and selected stdin/stdout destinations' "$work/linked.log"
    for symbol in init adddup2 destroy; do
        grep -Fq "assumption darwin.libSystem.posix_spawn_file_actions_$symbol.v1" "$work/linked.log"
    done
    "$bootstrap" verify "$ready" --host --image "$work/ready-c2" > "$work/linked-ready.log"
    grep -Fq 'scope capacity, alignment and timeout projection for bounded Darwin poll batches' "$work/linked-ready.log"
    "$work/c0"
    "$work/c2"
    "$work/ready-c0"
    "$work/ready-c2"
else
    "$bootstrap" verify "$app" --target "$target" --image "$work/c0" > "$work/linked.log"
    grep -Fq 'checked exec stdio, bounded argv/envp tables, close-on-exec launch report and selected-child routes' "$work/linked.log"
    "$bootstrap" verify "$ready" --target "$target" --image "$work/ready-c0" > "$work/linked-ready.log"
    grep -Fq 'checked bounded poll batch link and thunk' "$work/linked-ready.log"
    if [ "$(uname -s)/$(uname -m)" = Linux/aarch64 ]; then
        "$work/c0"
        "$work/c2"
        "$work/ready-c0"
        "$work/ready-c2"
    else
        runtime=sha256:88200866dfff7ea7f5cbcb6ec7c8a701889efe6fe859fe64d6990e4b07ea4171
        docker --context "${TRUSS_DOCKER_CONTEXT:-desktop-linux}" run --rm --pull never --network none --platform linux/arm64 \
            --mount "type=bind,source=$work,target=/fixture,readonly" "$runtime" sh -ceu '
                test "$(uname -m)" = aarch64
                /fixture/c0
                /fixture/c2
                /fixture/ready-c0
                /fixture/ready-c2
            '
    fi
fi
printf 'ARM64 %s exec stdio and readiness passed with both compiler stages\n' "$platform"

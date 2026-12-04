#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf '%s\n' 'Usage: check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED [CACHED_AMD64_LINUX_IMAGE]' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
image=${3-}
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
repo=$(CDPATH= cd -- "$source/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-amd64-storage-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)

target=x86_64-unknown-linux-gnu
darwin=aarch64-apple-darwin

linked_map_unmap() {
    candidate=$1
    tail -c 77 "$candidate" > "$work/tail"
    cmp "$work/expected-thunks" "$work/tail"
    od -An -v -tu1 "$candidate" | awk '
        { for (i=1; i<=NF; ++i) image[n++]=$i }
        END {
            map=n-77; unmap=n-22
            if (image[18] != 62 || image[19] != 0) exit 1
            for (at=194; at+4<map; ++at) {
                if (image[at] != 232) continue
                off=image[at+1]+256*image[at+2]+65536*image[at+3]+16777216*image[at+4]
                if (off>=2147483648) off-=4294967296
                dest=at+5+off
                if (dest==map) ++maps
                if (dest==unmap) ++unmaps
            }
            if (maps==0 || unmaps==0) exit 1
        }
    '
}

for stage in c0 c2; do
    case "$stage" in
        c0) tool=$bootstrap ;;
        c2) tool=$self_hosted ;;
    esac
    for role in owned-storage record-storage; do
        app="$work/$stage-$role"
        fixture="$source/../$role"
        mkdir "$app"
        cp "$fixture/"*.truss "$fixture/package.lock" "$app/"
        PATH=/nonexistent "$tool" check --locked --offline --target "$target" "$app"
        PATH=/nonexistent "$tool" build --locked --offline --target "$target" "$app"
        PATH=/nonexistent "$tool" check --locked --offline --replay-only --target "$target" "$app"
        generated="$app/build/$target/amd64-$role"
        if [ "$stage" = c0 ]; then
            "$bootstrap" verify --target "$target" "$app" --image "$generated"
            if [ "$role" = owned-storage ]; then
                tail -c 77 "$generated" > "$work/expected-thunks"
            fi
        fi
        linked_map_unmap "$generated"
        cp -p "$generated" "$work/$stage-image-$role"
        printf '%s\n' "$stage $role source, strict replay and linked map/unmap pass"
    done
done

reference="$work/payload-reference"
mkdir "$reference"
cp "$source/owned-payload/main.truss" "$source/owned-payload/package.lock" "$reference/"
sed 's@memory/regions/linux@memory/regions/darwin@' "$source/owned-payload/package.truss" > "$reference/package.truss"
TRUSS_LIBRARY_ROOT="$repo" "$bootstrap" fetch --offline --locked --target "$darwin" "$reference"
PATH=/nonexistent "$bootstrap" check --locked --offline --target "$darwin" "$reference"
PATH=/nonexistent "$bootstrap" build --locked --offline --target "$darwin" "$reference"
PATH=/nonexistent "$bootstrap" check --locked --offline --replay-only --target "$darwin" "$reference"
result=0
"$reference/build/$darwin/amd64-heap-owned-payload" > "$work/ref.out" 2> "$work/ref.err" || result=$?
test "$result" = 42
test ! -s "$work/ref.out" && test ! -s "$work/ref.err"

app="$work/owned-payload"
mkdir "$app"
cp "$source/owned-payload/"*.truss "$source/owned-payload/package.lock" "$app/"
TRUSS_LIBRARY_ROOT="$repo" "$bootstrap" fetch --offline --locked --target "$target" "$app"
PATH=/nonexistent "$self_hosted" check --locked --offline --target "$target" "$app"
PATH=/nonexistent "$self_hosted" build --locked --offline --target "$target" "$app"
PATH=/nonexistent "$self_hosted" check --locked --offline --replay-only --target "$target" "$app"
generated="$app/build/$target/amd64-heap-owned-payload"
linked_map_unmap "$generated"
cp -p "$generated" "$work/c2-image-owned-payload"
printf '%s\n' 'C0 Darwin owned-payload reference passed; C2 amd64 built and replayed with linked map/unmap'

bad="$work/moved-owner"
mkdir "$bad"
printf '%s\n' 'package "amd64-storage-moved" {}' > "$bad/package.truss"
cat > "$bad/main.truss" <<'TRUSS'
function main() -> UInt8 effects { host_io } {
    let owner = match allocate<UInt16>(2) {
        Success(storage) => storage,
        Error(_) => { return 1 },
    }
    release_storage(owner)
    if owner.len == 0 { 42 } else { 2 }
}
TRUSS
"$bootstrap" lock --offline --target "$target" "$bad"
for tool in "$bootstrap" "$self_hosted"; do
    if PATH=/nonexistent "$tool" check --locked --offline --target "$target" "$bad" > "$work/rejected" 2>&1; then
        printf '%s\n' 'a compiler accepted a storage owner after release' >&2
        exit 1
    fi
    grep -Fq 'may be uninitialized' "$work/rejected"
done
printf '%s\n' 'both stages reject reuse after release'

if [ -z "$image" ]; then exit 0; fi
case "$image" in
    sha256:*) ;;
    *) printf '%s\n' 'Supply a cached Linux image ID beginning with sha256:' >&2; exit 2 ;;
esac
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
endpoint=$(docker context inspect --format '{{(index .Endpoints "docker").Host}}' "$context")
case "$endpoint" in
    unix://*) ;;
    *) printf '%s\n' 'expected a local Docker Unix socket' >&2; exit 2 ;;
esac
docker --context "$context" run --rm --pull never --network none --platform linux/amd64 \
    --mount "type=bind,source=$work,target=/fixture,readonly" "$image" \
    timeout --kill-after=2 30 sh -ceu '
        test "$(uname -m)" = x86_64
        for image in /fixture/*-image-*; do
            status=0
            "$image" > /tmp/stdout 2>/tmp/stderr || status=$?
            test "$status" = 42
            test ! -s /tmp/stdout && test ! -s /tmp/stderr
            printf "%s exited 42\n" "${image##*/}"
        done
    '

# SQLite tool on Linux

## ARM64

The shared manifest resolves the Linux SQLite query, Files, and Process provider variants from the output target. Supply a local SQLite bundle with the approved loader and backend files. The runner supplies the [ARM64 native lock](package.linux-native.lock). The native lock binds the exact target-specific application lock and the hashes of the four local libraries. [Native lock format and premises](../../../CONTRIBUTING.md#scoped-linux-sqlite-linking)

Use the checkout check with the two compiler binaries, the approved directory, and a locally cached ARM64 image.

```sh
sh programs/sqlite-tool/linux/check.sh /path/to/truss-bootstrap /path/to/truss \
    /path/to/approved-sqlite-bundle LOCAL_ARM64_IMAGE_ID
```

The bootstrap verifies the linked executable before publishing. The check builds a private self-hosted candidate and enables its execution inside the fixture. Both run with networking disabled and the approved files mounted read-only. Each case starts a new process for initialization, commit, rollback, and reopening. The fixture also checks exact output for a quoted key, invalid UTF-8 rejection, missing-key status, and usage errors. [Application usage](../README.md)

## amd64

Run from the checkout root in a Linux amd64 environment with the
[installed amd64 toolchain](../../../CONTRIBUTING.md#build-the-toolchain)
and an approved local SQLite bundle. The [native lock](package.linux-native.lock)
lists the exact backend and loader hashes. Use a fresh working directory
and keep networking disabled for this check.

```sh
set -eu
install=/path/to/installed-truss
approved=/path/to/approved-amd64-sqlite-bundle
target=x86_64-unknown-linux-gnu
fixture=programs/sqlite-tool/linux
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-sqlite-tool-amd64.XXXXXX")
app=$work/application
bundle=$work/bundle
truss=$install/bin/truss
mkdir "$app" "$bundle"
cp "$fixture/../main.truss" "$fixture/../store.truss" "$app/"
cp "$fixture/../package.truss" "$fixture/../package.lock" "$app/"
cp "$fixture/package.linux-native.lock" "$bundle/"
for file in libsqlite3.so.0 libm.so.6 libc.so.6 ld-linux-x86-64.so.2; do
    test -f "$approved/$file"
    test ! -L "$approved/$file"
    cp "$approved/$file" "$bundle/"
done
"$truss" fetch --offline --locked --target "$target" "$app"

"$truss" build-native --linux-sqlite-tool --target "$target" "$app" "$bundle" bootstrap
"$truss" verify-native --linux-sqlite-tool --target "$target" --replay-only \
    "$app" "$bundle" bootstrap
"$truss" build-native --self-hosted --linux-sqlite-tool --target "$target" \
    "$app" "$bundle" self-hosted
"$truss" build-native --self-hosted --linux-sqlite-tool --target "$target" --replay-only \
    "$app" "$bundle" self-hosted-replay
cmp "$bundle/self-hosted" "$bundle/self-hosted-replay"
```

The bootstrap independently checks its complete linked image. The
self-hosted build uses the installed compiler and the bootstrap's scoped
native verifier. The final comparison checks byte-identical replay of the
self-hosted image. To run the same application cases with the pinned amd64
loader, copy the case script into the working directory with its loader
name adjusted.

```sh
sed 's/ld-linux-aarch64\.so\.1/ld-linux-x86-64.so.2/' \
    "$fixture/native-cases.sh" > "$work/native-cases.sh"
timeout 30 sh "$work/native-cases.sh" "$bundle" bootstrap "$work/c0-cases"
timeout 30 sh "$work/native-cases.sh" "$bundle" self-hosted "$work/c2-cases"
```

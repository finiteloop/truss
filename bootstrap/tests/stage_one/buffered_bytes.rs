use super::*;

#[test]
fn both_compilers_prove_buffered_transfers_preserve_unread_bytes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("buffered");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "buffered" {
    requires BufferedBytes from "truss/io/buffered-bytes" version "1.0.0"
    bind BufferedBytes to provider "truss/io/buffered-bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function main() -> UInt8 imports B = BufferedBytes {
    let mutable cursor = B.filled(0)
    let mutable bytes: [UInt8; 4] = [0; 4]
    let mutable out: [UInt8; 2] = [0; 2]
    if B.append(&mutable cursor, &mutable bytes, &"abc") != 3 { return 1 }
    if B.take(&mutable cursor, &bytes, &mutable out) != 2 { return 2 }
    if B.append(&mutable cursor, &mutable bytes, &"de") != 1 { return 3 }
    if out[0] != 'a' or out[1] != 'b' { return 4 }
    if B.take(&mutable cursor, &bytes, &mutable out) != 2 { return 5 }
    if out[0] != 'c' or out[1] != 'd' { return 6 }
    zero_transfers(&mutable cursor, &mutable bytes, &mutable out)
}

function zero_transfers(
    cursor: &mutable B.BufferWindow, bytes: &mutable Slice<UInt8>, out: &mutable Slice<UInt8>,
) -> UInt8 imports B = BufferedBytes effects { read(cursor), write(cursor), read(bytes), write(bytes), write(out) }
    requires cursor.first == 4 and cursor.last == 4 and bytes.len == 4 and out.len == 2
{
    if B.append(cursor, bytes, &"z") != 0 { return 7 }
    if B.take(cursor, &bytes, out) != 0 { return 8 }
    let mutable next = B.filled(2)
    if B.take(&mutable next, &bytes, &mutable out[1..1]) != 0 { return 9 }
    B.discard(&mutable next, 1)
    if B.take(&mutable next, &bytes, out) != 1 { return 10 }
    0
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        succeed(
            Command::new(package.join("build/aarch64-apple-darwin/buffered"))
                .output()
                .unwrap(),
        );
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    let fresh = fresh_provider(&fixture, "io/buffered-bytes/inline");
    let provider = fresh.join("inline_buffered_bytes.truss");
    let original = fs::read_to_string(&provider).unwrap();
    let overwritten = original.replace(
        "&mutable buffer[last..last + length]",
        "&mutable buffer[0..length]",
    );
    assert_ne!(overwritten, original);
    for compiler in compilers {
        fs::write(&provider, &original).unwrap();
        succeed(check_provider_source(compiler, &fresh));
        fs::write(&provider, &overwritten).unwrap();
        assert_rejected(
            &check_provider_source(compiler, &fresh),
            &[
                "source verification failed",
                "could not derive a required package.proof witness",
            ],
        );
    }
}

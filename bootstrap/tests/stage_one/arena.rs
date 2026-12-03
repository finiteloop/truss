use super::*;

const MANIFEST: &str = r#"package "arena-consumer" {
    requires Arena from "truss/memory/arena" version "1.0.0"
    bind Arena to provider "truss/memory/arena/inline" version "1.0.0"
}"#;

const CONSUMER: &str = r#"
function write_sections(header: &mutable Slice<UInt8>, payload: &mutable Slice<UInt8>) -> ()
    effects { write(header), write(payload) }
    requires header.len == 16 and payload.len == 24
    terminates
{
    header[0] = 37
    header[15] = 37
    payload[0] = 91
    payload[23] = 91
}

function write_packet(bytes: &mutable Slice<UInt8>) -> Bool
    imports Bump = Arena
    effects { write(bytes) }
{
    let extent = bytes.len
    if extent != 43 { return false }
    let mutable cursor = Bump.begin()
    let header = Bump.reserve(&mutable cursor, extent, 2)
    let payload = Bump.reserve(&mutable cursor, extent, 3)
    proof {
        assert header.allocated and payload.allocated
        assert header.start == 0 and header.end == 16
        assert payload.start == header.end and payload.end == 40
        assert cursor.slots == 5
    }
    let start = header.start
    let split = header.end
    let end = payload.end
    write_sections(&mutable bytes[start..split], &mutable bytes[split..end])
    true
}

function main() -> UInt8 imports Bump = Arena {
    let mutable bytes: [UInt8; 43] = [137; 43]
    if write_packet(&mutable bytes) == false { return 1 }
    if bytes[0] != 37 or bytes[15] != 37 or bytes[16] != 91 or bytes[39] != 91
        or bytes[40] != 137 { return 1 }

    let extent = bytes.len
    let mutable cursor = Bump.begin()
    let filled = Bump.reserve(&mutable cursor, extent, 5)
    if filled.allocated == false or filled.end != 40 { return 2 }
    let exhausted = Bump.reserve(&mutable cursor, extent, 1)
    let empty = Bump.reserve(&mutable cursor, extent, 0)
    let overflow = Bump.reserve(&mutable cursor, extent, 18446744073709551615)
    if exhausted.allocated or empty.allocated or overflow.allocated or cursor.slots != 5 {
        return 2
    }
    if bytes[0] != 37 or bytes[39] != 91 { return 3 }

    Bump.reset(&mutable cursor)
    let reused = Bump.reserve(&mutable cursor, extent, 1)
    if reused.allocated == false or reused.start != 0 or reused.end != 8
        or cursor.slots != 1 or bytes[0] != 37 { return 4 }

    cursor.slots = 18446744073709551615
    let invalid = Bump.reserve(&mutable cursor, extent, 1)
    if invalid.allocated or cursor.slots != 18446744073709551615 { return 5 }
    0
}
"#;

fn cli(compiler: &Path, package: &Path, arguments: &[&OsStr]) -> Output {
    Command::new(compiler)
        .env("PATH", "/nonexistent")
        .current_dir(package)
        .args(arguments)
        .output()
        .unwrap()
}

#[test]
fn both_compilers_check_aligned_arena_reservations_and_reset() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let stage_zero = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("arena-consumer");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("main.truss"), CONSUMER).unwrap();
    compiler_package::copy_dependencies(&package);
    for (compiler, name) in [(stage_zero, "arena-c0"), (stage_one.as_path(), "arena-c1")] {
        succeed(cli(compiler, &package, &["lock".as_ref()]));
        let image = fixture.0.join(name);
        succeed(cli(
            compiler,
            &package,
            &["build".as_ref(), "-o".as_ref(), image.as_os_str()],
        ));
        succeed(Command::new(&image).output().unwrap());
        if compiler == stage_one {
            let scopes: [&[&OsStr]; 2] = [&[], &["--function".as_ref(), "reserve".as_ref()]];
            for scope in scopes {
                let mut verify = vec!["verify".as_ref(), "--image".as_ref(), image.as_os_str()];
                verify.extend_from_slice(scope);
                let report =
                    String::from_utf8(succeed(cli(stage_zero, &package, &verify))).unwrap();
                let claim = if scope.is_empty() {
                    "verified main and its linked borrowed calls"
                } else {
                    "frame write occurrence matches the typed execution"
                };
                assert!(report.contains(claim), "{report}");
            }
        }
    }

    let fresh = fresh_provider(&fixture, "memory/arena/inline");
    let provider = fresh.join("inline_arena.truss");
    let original = fs::read_to_string(&provider).unwrap();
    let bad = original.replace(
        "slots > MAX_SLOTS { return failure }",
        "slots > MAX_SLOTS { cursor.slots = 0; return failure }",
    );
    assert_ne!(bad, original);
    for compiler in [stage_zero, stage_one.as_path()] {
        fs::write(&provider, &original).unwrap();
        succeed(check_provider_source(compiler, &fresh));
        fs::write(&provider, &bad).unwrap();
        assert_rejected(
            &check_provider_source(compiler, &fresh),
            &[
                "proof.postcondition",
                "could not derive a required package.proof witness",
            ],
        );
    }
}

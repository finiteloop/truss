use super::*;

const CALL_COUNTS: &str = r#"
function tick() -> () terminates {}
function indirectly() -> () terminates { tick() }

function repeat(limit: UnsignedWord) -> ()
    ensures calls(tick) == 2 * to_natural(limit) and old(calls(tick)) == 0
    terminates
{
    let mutable at: UnsignedWord = 0
    while at < limit
        invariant at <= limit
        invariant calls(tick) == 2 * to_natural(at)
        decreases limit - at
    {
        tick()
        tick()
        indirectly()
        at = at + 1
    }
}

function main() -> UInt8 {
    repeat(2)
    0
}
"#;

#[test]
fn both_compilers_check_unbounded_direct_call_counts() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("call-counts");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"call-counts\" {}\n",
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, CALL_COUNTS).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let targets = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |target: &Path, args: &[&str]| {
        bounded_output(
            Command::new(target)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for target in targets {
        succeed(command(target, &["build"]));
        succeed(command(target, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/call-counts"),
        )));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    let narrowed = CALL_COUNTS.replace(
        "calls(tick) == 2 * to_natural(limit)",
        "calls(tick) <= 18446744073709551615",
    );
    fs::write(source, narrowed).unwrap();
    for target in targets {
        assert_rejected(
            &command(target, &["check", "--diagnostic-format=json"]),
            &["proof.postcondition"],
        );
    }
}

#[test]
fn both_compilers_replay_public_scalar_spellings() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("public-scalars");
    fs::create_dir(&package).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/encoding/json/tests/public-scalar-roundtrip");
    for name in ["main.truss", "package.truss", "package.lock"] {
        fs::copy(source.join(name), package.join(name)).unwrap();
    }
    compiler_package::copy_dependencies(&package);
    let lock = fs::read(package.join("package.lock")).unwrap();
    let json_path = package.join("packages/truss/encoding/json/inline/1.0.0/inline_json.truss");
    let utf8_path = package.join("packages/truss/encoding/utf8/inline/1.0.0/inline_utf8.truss");
    let json = fs::read_to_string(&json_path).unwrap();
    let utf8 = fs::read_to_string(&utf8_path).unwrap();
    let fresh_json = fresh_provider(&fixture, "encoding/json/inline");
    let fresh_utf8 = fresh_provider(&fixture, "encoding/utf8/inline");
    let targets = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |target: &Path, args: &[&str]| {
        let mut process = Command::new(target);
        process
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args);
        if target == stage_one.as_path() && args.first() == Some(&"build") {
            // The cold C2 proof build for this package took 28 seconds.
            bounded_output_for(&mut process, std::time::Duration::from_secs(45))
        } else {
            bounded_output(&mut process)
        }
    };
    for target in targets {
        succeed(command(target, &["lock"]));
        assert_eq!(fs::read(package.join("package.lock")).unwrap(), lock);
        succeed(command(target, &["build"]));
        succeed(command(target, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(package.join(
            "build/aarch64-apple-darwin/json-public-scalar-roundtrip",
        ))));
        let fresh_check = |root: &Path| {
            bounded_output_for(
                Command::new(target)
                    .env("PATH", "/nonexistent")
                    .current_dir(root)
                    .args(["check", "--offline", "--locked", "--diagnostic-format=json"]),
                std::time::Duration::from_secs(90),
            )
        };
        for root in [&fresh_json, &fresh_utf8] {
            succeed(fresh_check(root));
        }
        let raw_width_boundary = "if first <= 239 { return read_raw_three(content, offset) }";
        let fresh_default = [
            "proof.assertion",
            "proof.postcondition",
            "proof.unestablished",
        ];
        let fresh_boundary = ["proof.call-precondition"];
        for (path, before, guard, changed) in [
            (
                &json_path,
                &json,
                "if output.len < 6 { return 0 }",
                "if output.len < 7 { return 0 }",
            ),
            (
                &json_path,
                &json,
                "let canonical_width: UnsignedWord = 6",
                "let canonical_width: UnsignedWord = 5",
            ),
            (
                &json_path,
                &json,
                "if second == 'f' { return JsonScalar { valid: true, next: offset + 2, scalar: 12 } }",
                "if second == 'f' { return JsonScalar { valid: true, next: offset + 2, scalar: 13 } }",
            ),
            (
                &json_path,
                &json,
                raw_width_boundary,
                "if first <= 238 { return read_raw_three(content, offset) }",
            ),
            (
                &json_path,
                &json,
                "JsonScalar { valid: true, next: next, scalar: scalar }",
                "JsonScalar { valid: true, next: next, scalar: scalar - 1 }",
            ),
            (
                &utf8_path,
                &utf8,
                "if scalar < 65536 or scalar > 1114111",
                "if scalar <= 65536 or scalar > 1114111",
            ),
        ] {
            assert_eq!(before.matches(guard).count(), 1);
            let mutated = before.replace(guard, changed);
            fs::write(path, &mutated).unwrap();
            succeed(command(target, &["lock"]));
            assert_rejected(
                &command(
                    target,
                    &["check", "--replay-only", "--diagnostic-format=json"],
                ),
                &[
                    "proof.invalid-evidence",
                    "stale package.proof",
                    "dependency package.proof pin mismatch",
                ],
            );
            fs::write(path, before).unwrap();
            fs::write(package.join("package.lock"), &lock).unwrap();

            let root = if path == &json_path {
                &fresh_json
            } else {
                &fresh_utf8
            };
            let edited = root.join(path.file_name().unwrap());
            fs::write(&edited, mutated).unwrap();
            let fresh_codes = if target == stage_one.as_path() {
                &["could not derive a required package.proof witness"][..]
            } else if guard == raw_width_boundary {
                &fresh_boundary[..]
            } else {
                &fresh_default[..]
            };
            assert_rejected(&fresh_check(root), fresh_codes);
            fs::write(edited, before).unwrap();
        }
        succeed(command(target, &["check", "--replay-only"]));
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn both_compilers_validate_utf8_against_the_rust_reference() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("utf8");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "utf8" {
    requires Utf8 from "truss/encoding/utf8" version "1.0.0"
    bind Utf8 to provider "truss/encoding/utf8/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function main() -> UInt8 imports U = Utf8 effects { read_stdin, write_stdout } {
    let valid: [UInt8; 10] = [65, 194, 162, 226, 130, 172, 240, 159, 152, 128]
    let euro = U.next_scalar(&valid, 3)
    if euro.valid == false or euro.next != 6 or euro.scalar != 8364 { return 1 }
    let last = U.next_scalar(&valid, 6)
    if last.valid == false or last.next != 10 or last.scalar != 128512 { return 2 }
    let exhausted = U.next_scalar(&valid, 10)
    if exhausted.valid or exhausted.next != 10 or exhausted.scalar != 0 { return 3 }

    let mutable encoded: [UInt8; 5] = [255; 5]
    if U.encode_scalar(0, &mutable encoded) != 1 or encoded[0] != 0 or encoded[1] != 255 { return 6 }
    if U.encode_scalar(128, &mutable encoded) != 2 or encoded[0] != 194 or encoded[1] != 128 { return 7 }
    if U.encode_scalar(2048, &mutable encoded) != 3 or encoded[0] != 224
        or encoded[1] != 160 or encoded[2] != 128 { return 8 }
    if U.encode_scalar(1114111, &mutable encoded) != 4 or encoded[0] != 244
        or encoded[1] != 143 or encoded[2] != 191 or encoded[3] != 191 { return 9 }
    if U.encode_scalar(55296, &mutable encoded) != 0 or U.encode_scalar(1114112, &mutable encoded) != 0
        or U.encode_scalar(65536, &mutable encoded[0..3]) != 0
        or encoded[0] != 244 or encoded[1] != 143 or encoded[2] != 191 or encoded[3] != 191
        or encoded[4] != 255 { return 10 }

    let mutable bytes: [UInt8; 16] = [0; 16]
    while true {
        let size = UnsignedWord(read_byte())
        if size == 256 { return 0 }
        if size > bytes.len { return 4 }
        let mutable at: UnsignedWord = 0
        while at < size {
            let byte = read_byte()
            if byte >= 256 { return 5 }
            bytes[at] = UInt8(byte)
            at = at + 1
        }
        let result = U.validate(&bytes[0..size])
        write_byte(if result.valid { 1 } else { 0 });
        write_byte(UInt8(result.prefix));
    }
    0
}
"#,
    )
    .unwrap();
    let mut input = Vec::new();
    let mut expected = Vec::new();
    let mut case = |bytes: &[u8]| {
        input.push(bytes.len().try_into().unwrap());
        input.extend(bytes);
        match std::str::from_utf8(bytes) {
            Ok(_) => expected.extend([1, bytes.len().try_into().unwrap()]),
            Err(error) => expected.extend([0, error.valid_up_to().try_into().unwrap()]),
        }
    };
    case(b"");
    for first in 0..=255 {
        case(&[first]);
        for second in 0..=255 {
            case(&[first, second]);
        }
    }
    for bytes in [
        &b"\xe0\xa0\x80"[..],
        b"\xe0\x9f\xbf",
        b"\xed\x9f\xbf",
        b"\xed\xa0\x80",
        b"\xee\x80\x80",
        b"\xf0\x8f\xbf\xbf",
        b"\xf0\x90\x80\x80",
        b"\xf4\x8f\xbf\xbf",
        b"\xf4\x90\x80\x80",
        b"a\xf4\x8f\xbf",
        b"\xef\xbb\xbfA",
    ] {
        case(bytes);
    }
    let mut seed = 32452843_u32;
    for _ in 0..4096 {
        let mut buffer = [0; 16];
        for byte in &mut buffer {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            *byte = (seed >> 24) as u8;
        }
        case(&buffer[..(seed as usize % 17)]);
    }

    succeed(provider_cli(&package, "lock", &[]));
    for (name, compiler) in [
        ("utf8-rust", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("utf8-truss", stage_one.as_path()),
    ] {
        let image = fixture.0.join(name);
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        let output = succeed(fixture.compile(&image, &input));
        assert_eq!(output.len(), expected.len(), "{name}");
        for (case, (actual, expected)) in output.chunks(2).zip(expected.chunks(2)).enumerate() {
            assert_eq!(actual, expected, "{name}, case {case}");
        }
    }
}

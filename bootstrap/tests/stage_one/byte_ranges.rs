use super::*;
use truss::digest::sha256;

#[test]
fn both_compilers_prove_absence_in_joined_byte_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-pattern-absence");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"byte-pattern-absence\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/byte-pattern-absence/main.truss");
    let skipped = source.replace("if end >= 2 and", "if end > 2 and");
    let shifted = source.replace(
        "requires byte_pattern_absent(byte_concat(byte_window(left, 0,",
        "requires byte_pattern_absent(byte_concat(byte_window(left, 1,",
    );
    let overlap = source
        .replace("storage[end] = 'B'", "storage[end - 1] = 'B'")
        .replace(
            "    proof { assert same_bytes(storage, 0, old(storage), 0, end) }\n",
            "",
        );
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-pattern-absence"),
        )));

        for (changed, codes) in [
            (&skipped, &["proof.assertion"][..]),
            (
                &shifted,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                &overlap,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
        ] {
            fs::write(&entry, changed).unwrap();
            succeed(run(&["lock"]));
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(&run(&["check", "--diagnostic-format=json"]), codes);
        }
    }
}

#[test]
fn both_compilers_transfer_a_checked_no_write_frame_to_entry_bytes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("no-write-byte-window");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"no-write-byte-window\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/no-write-byte-window/main.truss");
    let written = source.replace(
        "    if written { return true }\n    proof {\n        assert unchanged(data)\n",
        "    if written == false { return false }\n    proof {\n",
    );
    let shifted = source.replace(
        "same_bytes(data, 0, old(data), 0",
        "same_bytes(data, 0, old(data), 1",
    );
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/no-write-byte-window"),
        )));
        for changed in [&written, &shifted] {
            fs::write(&entry, changed).unwrap();
            succeed(run(&["lock"]));
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
        }
    }
}

#[test]
fn both_compilers_preserve_byte_frames_across_scalar_enum_record_writes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("scalar-enum-byte-frame");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"scalar-enum-byte-frame\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/scalar-enum-byte-frame/main.truss");
    let changed = source.replace(
        "same_bytes(retained, 0, model, 0, model.len)",
        "same_bytes(input, 0, model, 0, model.len)",
    );
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/scalar-enum-byte-frame"),
        )));

        fs::write(&entry, &changed).unwrap();
        succeed(run(&["lock"]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.assertion"],
        );
    }
}

#[test]
fn both_compilers_replay_erased_byte_sequences_across_different_cuts() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-sequence");
    fs::create_dir(&package).unwrap();
    let source = include_str!("../fixtures/byte-sequence/main.truss");
    let entry = package.join("main.truss");
    let manifest = package.join("package.truss");
    fs::write(&entry, source).unwrap();
    let bytes = r#"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
"#;
    for (name, module, dependencies) in [
        (
            "sequence-parts",
            include_str!("../fixtures/byte-sequence/contract.truss"),
            "",
        ),
        (
            "inline-sequence-parts",
            include_str!("../fixtures/byte-sequence/provider.truss"),
            bytes,
        ),
        (
            "reverse-sequence-parts",
            include_str!("../fixtures/byte-sequence/reverse.truss"),
            bytes,
        ),
    ] {
        let path = package.join(format!("packages/example/{name}/1.0.0"));
        fs::create_dir_all(&path).unwrap();
        fs::write(
            path.join("package.truss"),
            format!("package \"example/{name}\" {{{dependencies}}}\n"),
        )
        .unwrap();
        fs::write(path.join("module.truss"), module).unwrap();
    }

    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let evidence = package.join("caller.proof");
    let evidence_path = evidence.to_str().unwrap();
    for name in ["inline-sequence-parts", "reverse-sequence-parts"] {
        fs::write(
            &manifest,
            format!(
                r#"package "byte-sequence" {{
    requires SequenceParts from "example/sequence-parts" version "1.0.0"
    bind SequenceParts to provider "example/{name}" version "1.0.0"
}}
"#
            ),
        )
        .unwrap();
        compiler_package::copy_dependencies(&package);
        for compiler in [bootstrap, stage_one.as_path()] {
            fs::write(&entry, source).unwrap();
            succeed(run(compiler, &["lock"]));
            succeed(run(compiler, &["build"]));
            succeed(run(compiler, &["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(
                package.join("build/aarch64-apple-darwin/byte-sequence"),
            )));
            fs::write(
                &entry,
                source.replace(
                    "byte_window(old(source), 0, 1)",
                    "byte_window(source, 0, 1)",
                ),
            )
            .unwrap();
            succeed(run(compiler, &["lock"]));
            assert!(!run(compiler, &["check", "--replay-only"]).status.success());
            assert_rejected(
                &run(compiler, &["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
        fs::write(&entry, source).unwrap();
        succeed(run(bootstrap, &["lock"]));
        if !evidence.exists() {
            succeed(run(bootstrap, &["prove-caller", "-o", evidence_path]));
        }
        let pin = sha256(&fs::read(&evidence).unwrap()).to_string();
        succeed(run(
            bootstrap,
            &[
                "check-caller",
                "--caller-evidence",
                evidence_path,
                "--caller-pin",
                &pin,
            ],
        ));
    }
}

#[test]
fn both_compilers_require_checked_byte_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-input");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "prefix-of-equal" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
    requires WindowProof from "example/window-proof" version "1.0.0"
    bind WindowProof to provider "example/inline-window-proof" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    for (name, module) in [
        (
            "window-proof",
            include_str!("../fixtures/byte-input-requirement/contract.truss"),
        ),
        (
            "inline-window-proof",
            "implementation Inline of WindowProof { function ready() -> Bool { true } }",
        ),
    ] {
        let release = package.join(format!("packages/example/{name}/1.0.0"));
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"example/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(release.join("module.truss"), module).unwrap();
    }
    let source = include_str!("../fixtures/byte-input-requirement/main.truss");
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let invoke = |compiler: &Path, action: &str, more: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .args(more)
            .output()
            .unwrap()
    };
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(invoke(compiler, "build", &[]));
        succeed(invoke(compiler, "check", &["--replay-only"]));
        succeed(
            Command::new(package.join("build/aarch64-apple-darwin/prefix-of-equal"))
                .output()
                .unwrap(),
        );

        for (original, changed, geometry) in [
            (
                "prefix_of_equal(&text, 1,",
                "prefix_of_equal(&text, 2,",
                false,
            ),
            ("buffer[0] = 0", "buffer[1] = 0", false),
            ("&text, text.len,", "&text, text.len + 1,", true),
        ] {
            let invalid = source.replace(original, changed);
            assert_ne!(invalid, source);
            fs::write(&entry, invalid).unwrap();
            let rejected = invoke(compiler, "check", &["--diagnostic-format=json"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(
                !rejected.status.success()
                    && (diagnostic.contains("proof.call-precondition")
                        || geometry && diagnostic.contains("same_bytes window may exceed")),
                "{} accepted or misdiagnosed {changed}: {rejected:?}",
                compiler.display()
            );
        }
        fs::write(&entry, source).unwrap();
    }

    let receipt = fixture.0.join("byte-input.proof");
    let receipt_path = receipt.to_str().unwrap();
    succeed(invoke(bootstrap, "prove-caller", &["-o", receipt_path]));
    let pin = truss::digest::sha256(&fs::read(&receipt).unwrap()).to_string();
    succeed(invoke(
        bootstrap,
        "check-caller",
        &["--caller-evidence", receipt_path, "--caller-pin", &pin],
    ));
}

#[test]
fn both_compilers_check_the_first_byte_mismatch() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("matching-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "matching-prefix" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function common_prefix(source: &Slice<UInt8>, pattern: &Slice<UInt8>) -> UnsignedWord
    imports B = Bytes effects { read(source), read(pattern) }
    requires pattern.len <= source.len
    ensures result <= pattern.len and same_bytes(source, 0, pattern, 0, result)
    terminates
{
    B.matching_prefix(source, 0, pattern)
}
function main() -> UInt8 {
    if common_prefix(&"left", &"lend") == 2 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, action: &str, more: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .args(more)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(invoke(compiler, "build", &[]));
        succeed(invoke(compiler, "check", &["--replay-only"]));
        succeed(
            Command::new(package.join("build/aarch64-apple-darwin/matching-prefix"))
                .output()
                .unwrap(),
        );
    }

    let fresh = fresh_provider(&fixture, "memory/bytes/inline");
    let provider = fresh.join("inline_bytes.truss");
    let source = fs::read_to_string(&provider).unwrap();
    let weakened = source.replace(
        "source[offset + index] != pattern[index]",
        "source[offset + index] > pattern[index]",
    );
    assert_ne!(source, weakened);
    for compiler in compilers {
        fs::write(&provider, &source).unwrap();
        succeed(check_provider_source(compiler, &fresh));
        fs::write(&provider, &weakened).unwrap();
        let expected = [
            "proof.loop-invariant-back",
            "could not derive a required package.proof witness",
        ];
        assert_rejected(&check_provider_source(compiler, &fresh), &expected);
    }
}

const APPLICATION: &str = r#"
record Cursor { marker: UInt8, ready: Bool }

function mark(cursor: &mutable Cursor) -> ()
    effects { write(cursor) }
    ensures cursor.marker == 17 and cursor.ready
    terminates
{
    cursor.marker = 17
    cursor.ready = true
}

function overwrite(destination: &mutable Slice<UInt8>) -> () effects { write(destination) }
    requires destination.len >= 1
    terminates
{
    destination[0] = 25
}

function split_copy(backing: &mutable Slice<UInt8>) -> ()
    imports Byte = Bytes effects { read(backing), write(backing) }
    requires backing.len >= 4
    ensures same_bytes(backing, 0, old(backing), 1, 1)
    terminates
{
    let split: UnsignedWord = 1
    let second: UnsignedWord = 2
    let end: UnsignedWord = 4
    let mutable cursor = Cursor { marker: 0, ready: false }
    Byte.copy(&mutable backing[0..split], 0, &backing[split..second], 0, 1);
    mark(&mutable cursor);
    proof { assert cursor.marker == 17 and cursor.ready }
    overwrite(&mutable backing[second..end]);
}

function direct_copy(destination: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> ()
    effects { write(destination), read(source) }
    requires destination.len >= 1 and source.len >= 1
    ensures same_bytes(source, 0, destination, 0, 1)
    terminates
{
    destination[0] = source[0]
}

function main() -> UInt8 {
    let mutable data: [UInt8; 4] = [13, 57, 29, 31]
    split_copy(&mutable data)
    if data[0] == 57 and data[1] == 57 and data[2] == 25 and data[3] == 31 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_preserve_disjoint_byte_ranges_and_reject_stale_facts() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("byte-ranges");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-ranges" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = package.join("main.truss");
    fs::write(&source, APPLICATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let run = |compiler: &Path, command: &str, args: &[&OsStr]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(command)
            .args(args)
            .output()
            .unwrap()
    };
    let artifacts = package.join("build");
    let image = artifacts.join("aarch64-apple-darwin/byte-ranges");
    for compiler in [c0, stage_one.as_path()] {
        succeed(run(compiler, "build", &[]));
        succeed(run(compiler, "check", &["--replay-only".as_ref()]));
        succeed(Command::new(&image).output().unwrap());
        fs::remove_dir_all(&artifacts).unwrap();
    }

    let mutated = APPLICATION.replace(
        "overwrite(&mutable backing[second..end])",
        "overwrite(&mutable backing[0..split])",
    );
    assert_ne!(mutated, APPLICATION);
    fs::write(source, mutated).unwrap();
    for compiler in [c0, stage_one.as_path()] {
        let output = run(compiler, "check", &[]);
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && diagnostic.contains("source verification"),
            "{diagnostic}"
        );
    }
}

#[test]
fn both_compilers_use_covered_byte_windows_for_indexed_comparisons() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("byte-window-points");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-window-points" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = package.join("main.truss");
    let base = r#"
function observes_copy(data: &mutable Slice<UInt8>, at: UInt64, key: &Slice<UInt8>, index: UInt64, refresh: Bool)
    -> Bool imports B = Bytes effects { read(data), write(data), read(key) }
    requires at > 0 and at <= data.len and key.len <= data.len - at
        and to_natural(index) + 1 < key.len
    terminates
{
    if key[index] != 't' { return false }
    if refresh {
        let copied = B.copy(data, at, key, 0, key.len)
        if copied.ok {
            data[0] = UInt8(7)
            proof { assert data[at + index] == key[index] }
            proof { assert data[at + index] == 't' }
            return true
        }
    }
    false
}

function complete_prefix(data: &Slice<UInt8>, at: UInt64, key: &Slice<UInt8>) -> Bool
    imports B = Bytes effects { read(data), read(key) }
    requires at <= data.len and key.len <= data.len - at
    terminates
{
    if B.starts_with(data, at, key) {
        let prefix = B.matching_prefix(data, at, key)
        if prefix < key.len {
            proof { assert data[at + prefix] == key[prefix] }
            proof { assert false }
            return false
        }
        return true
    }
    false
}

function main() -> UInt8 {
    let mutable data: [UInt8; 5] = [0; 5]
    if observes_copy(&mutable data, 1, &"xtz", 1, true) and complete_prefix(&data, 1, &"xtz")
        and data[0] == 7 and data[2] == 't' { 0 } else { 1 }
}
"#;
    fs::write(&source, base).unwrap();
    let run = |compiler: &Path, action, options: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action)
                .args(options),
        )
    };
    succeed(run(c0, "lock", &[]));
    let compilers = [c0, stage_one.as_path()];
    for compiler in compilers {
        succeed(run(compiler, "build", &[]));
        succeed(run(compiler, "check", &["--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-window-points"),
        )));
    }

    for (before, after) in [
        ("data[0] = UInt8(7)", "data[at + index] = UInt8(7)"),
        (
            "proof { assert data[at + index] == 't' }",
            "data[at + index] = 'u'\n            proof { assert data[at + index] == 't' }",
        ),
        (
            "assert data[at + index] == key[index]",
            "assert data[at + index] == key[index + 1]",
        ),
        (
            "    false\n}\n\nfunction complete_prefix",
            "    proof { assert data[at + index] == key[index] }\n    false\n}\n\nfunction complete_prefix",
        ),
    ] {
        assert_eq!(base.matches(before).count(), 1);
        fs::write(&source, base.replace(before, after)).unwrap();
        for compiler in compilers {
            let rejected = run(compiler, "check", &["--diagnostic-format=json"]);
            assert!(
                !rejected.status.success()
                    && String::from_utf8_lossy(&rejected.stderr)
                        .contains("\"code\":\"proof.assertion\""),
                "{rejected:?}"
            );
        }
    }
}

#[test]
fn both_compilers_transport_bytes_through_a_checked_storage_frame() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-storage-frame");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-storage-frame" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/byte-storage-frame/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-storage-frame"),
        )));

        for (before, after) in [
            (
                "input, start + 1, length - 1)",
                "input, start + 2, length - 1)",
            ),
            ("    changed[0] = 83", "    changed[1] = 83"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
        let unproved_write = r#"
function overwrite(bytes: &mutable Slice<UInt8>) -> () effects { write(bytes) }
    requires bytes.len > 1
    terminates
{
    bytes[1] = 83
}
"#;
        let stale = source.replace("    changed[0] = 83", "    overwrite(&mutable changed)");
        fs::write(&entry, format!("{unproved_write}{stale}")).unwrap();
        assert_rejected(&invoke(&["check"]), &["source verification failed"]);

        let unrelated = r#"
function same_lane(owner: Storage<Int8>) -> Storage<Int8>
    ensures same_bytes(result, 0, old(owner), 0, old(owner.len))
    terminates
{
    owner
}
function main() -> UInt8 { 0 }
"#;
        fs::write(&entry, unrelated).unwrap();
        assert_rejected(
            &invoke(&["check"]),
            &[
                "same_bytes requires byte sequences",
                "malformed or unsupported proof expression",
            ],
        );
    }
}

#[test]
fn both_compilers_extend_a_transported_byte_range_by_one_proved_point() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-storage-append");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-storage-append" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/byte-storage-append/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-storage-append"),
        )));

        let append = "        box = append_box(box, input[i])";
        assert_eq!(source.matches(append).count(), 1);
        for replacement in [
            "        box = append_box(box, input[0])",
            r#"        let next = append_box(box, input[i])
        let mutable bytes = next.bytes
        bytes[i] = 0
        box = Box { other: next.other, bytes: bytes }"#,
        ] {
            fs::write(&entry, source.replace(append, replacement)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
    }
}

#[test]
fn both_compilers_check_a_byte_range_that_may_be_empty() {
    let fixture = Fixture::new();
    let package = fixture.0.join("conditional-byte-range");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "conditional-byte-range" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/conditional-byte-range/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/conditional-byte-range"),
        )));
        let offered = "maybe_append(owner, input[0], keep)";
        assert_eq!(source.matches(offered).count(), 1);
        fs::write(
            &entry,
            source.replace(offered, "maybe_append(owner, 0, keep)"),
        )
        .unwrap();
        assert_rejected(&invoke(&["check"]), &["source verification failed"]);
    }
}

#[test]
fn both_compilers_join_adjacent_checked_byte_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-window-join");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-window-join" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = include_str!("../fixtures/byte-window-join/main.truss");
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-window-join"),
        )));
        for (before, after) in [
            (
                "input, split, input.len - split);",
                "input, 0, input.len - split);",
            ),
            ("    copied\n}", "    true\n}"),
            (
                "    copied\n}",
                "    if split > 0 { storage[0] = 0 }\n    copied\n}",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let result = invoke(&["check"]);
            assert_rejected(&result, &["source verification failed"]);
            assert!(!String::from_utf8_lossy(&result.stderr).contains("budget"));
        }
    }
}

#[test]
fn both_compilers_compose_aligned_byte_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("byte-window-transitivity");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-window-transitivity" {}"#,
    )
    .unwrap();
    let source = include_str!("../fixtures/byte-window-transitivity/main.truss");
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-window-transitivity"),
        )));
        for (before, after) in [
            (
                "same_bytes(copied, 2, source, 0, 3)",
                "same_bytes(copied, 2, source, 1, 3)",
            ),
            (
                "    copy_bytes(&mutable copied[2..5],",
                "    middle[1] = 99\n    copy_bytes(&mutable copied[2..5],",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let result = invoke(&["check"]);
            assert_rejected(&result, &["source verification failed"]);
            assert!(!String::from_utf8_lossy(&result.stderr).contains("budget"));
        }
    }
}

#[test]
fn both_compilers_check_equal_fingerprint_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("fingerprint-native-windows");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "fingerprint-native-windows" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = concat!(
        include_str!("../fixtures/fingerprint-windows/fingerprint.truss"),
        "\n",
        include_str!("../fixtures/fingerprint-windows/main.truss")
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, &source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/fingerprint-native-windows"),
        )));
        for (before, after) in [
            (
                "b = wrapping_multiply(b_mixed, 1099511628211)",
                "b = wrapping_multiply(b_mixed, 1099511628213)",
            ),
            (
                "let y = right[right_start + index]",
                "let y = right[right_start]",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let rejected = invoke(&["check"]);
            assert_rejected(&rejected, &["source verification failed"]);
            assert!(!String::from_utf8_lossy(&rejected.stderr).contains("budget"));
        }
    }
}

#[test]
fn both_compilers_compose_independent_fingerprint_calls() {
    let fixture = Fixture::new();
    let package = fixture.0.join("fingerprint-independent-windows");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "fingerprint-independent-windows" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = concat!(
        include_str!("../fixtures/fingerprint-windows/fingerprint.truss"),
        "\n",
        include_str!("../fixtures/fingerprint-windows/independent.truss")
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, &source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(package.join(
            "build/aarch64-apple-darwin/fingerprint-independent-windows",
        ))));
        for (before, after, obligation) in [
            (
                ")), 1099511628211)",
                ")), 1099511628213)",
                "loop invariant is not preserved",
            ),
            (
                "UInt64(key[index])",
                "UInt64(key[0])",
                "loop invariant is not preserved",
            ),
            (
                "fingerprint(&right[right_start..right_start + length])",
                "fingerprint(&right[0..length])",
                "assertion",
            ),
            ("copied[0] = 88", "copied[3] = 88", "assertion"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let rejected = invoke(&["check"]);
            assert_rejected(&rejected, &["source verification failed", obligation]);
            assert!(!String::from_utf8_lossy(&rejected.stderr).contains("budget"));
        }
    }
}

#[test]
fn both_compilers_check_repeated_bytes_through_a_literal_frame() {
    let fixture = Fixture::new();
    let package = fixture.0.join("literal-byte-frame");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"literal-byte-frame\" {}\n",
    )
    .unwrap();
    let source = r#"
function publish_trailer(bytes: &mutable Slice<UInt8>, at: UInt64) -> ()
    effects { write(bytes) }
    requires 0 < at and at < bytes.len
    ensures same_bytes(bytes, 0, old(bytes), 0, at)
    terminates
{
    proof { assert same_bytes(bytes, 0, old(bytes), 0, at) }
    bytes[at] = 37
}
function keep_prefix(bytes: &mutable Slice<UInt8>, at: UInt64) -> ()
    effects { write(bytes) }
    requires 0 < at and at < bytes.len
    requires forall(index, at, bytes[index] == 19)
    ensures forall(index, at, bytes[index] == 19)
    terminates
{
    publish_trailer(bytes, at)
    proof { assert forall(index, at, bytes[index] == 19) }
}
function main() -> UInt8 {
    let mutable bytes: [UInt8; 128] = [19; 128]
    proof { assert forall(index, bytes.len, bytes[index] == 19) }
    bytes[0] = 37
    proof { assert forall(index, 127, bytes[1 + index] == 19) }
    keep_prefix(&mutable bytes[1..128], 126)
    if bytes[0] == 37 and bytes[126] == 19 and bytes[127] == 37 { 0 } else { 1 }
}
"#;
    let mutations = [
        source.replace("[19; 128]", "[18; 128]"),
        source.replace("bytes[0] = 37", "bytes[1] = 37"),
        source
            .replace(
                "same_bytes(bytes, 0, old(bytes), 0, at)",
                "same_bytes(bytes, 0, old(bytes), 0, at - 1)",
            )
            .replace("bytes[at] = 37", "bytes[at - 1] = 37"),
    ];
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage = fixture.stage_one();
    for tool in [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()] {
        let invoke = |command: &str, options: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg(command)
                    .args(options),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke("build", &[]));
        succeed(invoke("check", &["--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/literal-byte-frame"),
        )));
        for changed in &mutations {
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            let rejected = invoke("check", &["--diagnostic-format=json"]);
            assert_rejected(&rejected, &["proof.assertion"]);
        }
    }
}

#[test]
fn both_compilers_check_versioned_escaped_prefixes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("escaped-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"escaped-prefix\" {}\n",
    )
    .unwrap();
    let source = include_str!("../fixtures/escaped-prefix/main.truss");
    let entry = package.join("main.truss");
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/escaped-prefix"),
        )));
        for (changed, diagnostics) in [
            (
                include_str!("../fixtures/escaped-prefix/wrong-phase.truss"),
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                include_str!("../fixtures/escaped-prefix/wrong-input.truss"),
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                include_str!("../fixtures/escaped-prefix/stale-after-write.truss"),
                &["proof.call-precondition"][..],
            ),
            (
                include_str!("../fixtures/escaped-prefix/outside-empty-window.truss"),
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                include_str!("../fixtures/escaped-prefix/inside-escape-pair.truss"),
                &["proof.postcondition", "proof.unestablished"][..],
            ),
        ] {
            fs::write(&entry, changed).unwrap();
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(&run(&["check", "--diagnostic-format=json"]), diagnostics);
        }
    }
}

#[test]
fn both_compilers_check_complete_pattern_conflicts_in_the_current_window() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("byte-pattern-conflict");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"byte-pattern-conflict\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let controls = [
        include_str!("../fixtures/byte-pattern-conflict/outside.truss.in"),
        include_str!("../fixtures/byte-pattern-conflict/stale.truss.in"),
        include_str!("../fixtures/byte-pattern-conflict/partial.truss.in"),
        include_str!("../fixtures/byte-pattern-conflict/other-address.truss.in"),
    ];
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(
            &entry,
            include_str!("../fixtures/byte-pattern-conflict/main.truss"),
        )
        .unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-pattern-conflict"),
        )));
        for changed in controls {
            fs::write(&entry, changed).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
            assert!(!run(&["check", "--replay-only"]).status.success());
        }
    }
}

#[test]
fn both_compilers_transport_byte_prefixes_across_shifted_windows() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("shifted-byte-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"shifted-byte-prefix\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function join(input: &mutable Slice<UInt8>, offered: &Slice<UInt8>, start: UInt64,
    center: UInt64, origin: UInt64, count: UInt64, excluded: UInt8) -> ()
    effects { read(input), write(input), read(offered) }
    requires start <= center and 1 < count
    requires to_natural(center) + count + 1 <= input.len
    requires to_natural(origin) + count <= offered.len
    requires same_bytes(offered, origin, input, center, count)
    requires forall(i, center - start, input[start + i] != excluded)
    requires forall(i, count, offered[origin + i] != excluded)
    ensures forall(i, to_natural(center) + count - start, input[start + i] != excluded)
    terminates
{
    let interior = center + 1
    proof {
        assert forall(i, count - 1, input[interior + i] != excluded)
        assert forall(i, count, input[center + i] != excluded)
        assert forall(i, to_natural(center) + count - start, input[start + i] != excluded)
    }
}

function main() -> UInt8 { 0 }
"#;
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        fs::write(
            &entry,
            source.replace(
                "same_bytes(offered, origin, input, center, count)",
                "same_bytes(input, center, offered, origin, count)",
            ),
        )
        .unwrap();
        succeed(run(&["check"]));
        for changed in [
            source.replace("let interior = center + 1", "let interior = center + 2"),
            source.replace("input, center, count)", "input, center, count - 1)"),
            source.replace(
                "    let interior",
                "    input[center] = excluded\n    let interior",
            ),
        ] {
            fs::write(&entry, changed).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
            assert!(!run(&["check", "--replay-only"]).status.success());
        }
    }
}

#[test]
fn both_compilers_join_exact_captured_byte_ranges() {
    let source = include_str!("../fixtures/byte-sequence/refill.truss");
    let (body, _) = source.split_once("\nfunction main()").unwrap();
    let checked = format!("{body}\nfunction main() -> UInt8 {{ 0 }}\n");
    let extent = "    requires prior <= captured_length(history)";
    let assertion = "        assert same_sequence(";
    let observed = "prior, pending.len),\n            byte_window(pending, 0, pending.len))";
    assert_eq!(checked.matches(observed).count(), 1);
    assert_eq!(checked.matches(assertion).count(), 1);
    let unrelated = checked
        .replace(
            "pending: &Slice<UInt8>, prior",
            "pending: &Slice<UInt8>, unrelated: &Slice<UInt8>, prior",
        )
        .replace(
            "read(input), read(pending)",
            "read(input), read(pending), read(unrelated)",
        )
        .replace(
            extent,
            &format!("{extent}\n    requires unrelated.len == pending.len"),
        )
        .replace(
            observed,
            "prior, pending.len),\n            byte_window(unrelated, 0, pending.len))",
        );
    let nonempty = checked.replace(extent, &format!("{extent}\n    requires pending.len > 0"));
    let shifted = nonempty.replace(
        "prior, pending.len),\n            byte_window(pending, 0, pending.len))",
        "prior, pending.len - 1),\n            byte_window(pending, 1, pending.len - 1))",
    );
    let changed = nonempty
        .replace("pending: &Slice<UInt8>", "pending: &mutable Slice<UInt8>")
        .replace(
            "read(input), read(pending)",
            "read(input), read(pending), write(pending)",
        )
        .replace(
            assertion,
            &format!("    }}\n    pending[0] = 255\n    proof {{\n{assertion}"),
        );

    let fixture = Fixture::new();
    let package = fixture.0.join("byte-range-join");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"byte-range-join\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let stage_one = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-range-join"),
        )));
        for edited in [&unrelated, &shifted, &changed] {
            fs::write(&entry, edited).unwrap();
            succeed(run(&["lock"]));
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
        }
    }
}

#[test]
fn both_compilers_replay_published_escaped_prefixes() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let compilers = [c0, c1.as_path()];
    let package = fixture.0.join("prefix-client");
    let store = package.join("packages/test");
    let contract = store.join("prefix/1.0.0");
    let provider = store.join("inline-prefix/1.0.0");
    for release in [&contract, &provider] {
        fs::create_dir_all(release).unwrap();
    }
    let source = include_str!("../fixtures/escaped-prefix/main.truss");
    let (signature, rest) = source.split_once("\n{\n").unwrap();
    let (body, main) = rest.split_once("\nfunction main()").unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/prefix\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("prefix.truss"),
        format!("contract Prefix {{\n{signature}\n}}\n"),
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/inline-prefix\" {\n    requires Prefix from \"test/prefix\" version \"1.0.0\"\n}\n",
    )
    .unwrap();
    let implementation = provider.join("inline.truss");
    let original = format!(
        "implementation InlinePrefix of Prefix {{\n    function prefix(input: &Slice<UInt8>) -> () {{\n{body}\n}}\n"
    );
    fs::write(&implementation, &original).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"prefix-client\" {\n    requires Prefix from \"test/prefix\" version \"1.0.0\"\n    bind Prefix to provider \"test/inline-prefix\" version \"1.0.0\"\n}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        format!(
            "function main(){}",
            main.replace("effects {}", "imports P = Prefix")
                .replace("prefix(&input)", "P.prefix(&input)")
        ),
    )
    .unwrap();
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(directory)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    let local_contract = provider.join("packages/test/prefix/1.0.0");
    fs::create_dir_all(&local_contract).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "prefix.truss",
    ] {
        fs::copy(contract.join(name), local_contract.join(name)).unwrap();
    }
    succeed(run(c0, &provider, &["lock"]));
    let proof = provider.join("package.proof");
    for author in compilers {
        succeed(run(author, &provider, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(run(reader, &provider, &["proof", "check"]));
            succeed(run(reader, &provider, &["check", "--replay-only"]));
            succeed(run(reader, &package, &["lock"]));
            succeed(run(reader, &package, &["run"]));
            assert_eq!(fs::read(&proof).unwrap(), artifact);
        }
        fs::remove_file(&proof).unwrap();
    }
    succeed(run(c0, &provider, &["proof", "update"]));
    let published = fs::read(&proof).unwrap();
    let clipped = original.replace(
        "assert escaped_prefix(input, 0, 2, 34, 92)",
        "assert escaped_prefix(input, 1, 2, 34, 92)",
    );
    assert_ne!(clipped, original);
    fs::write(&implementation, clipped).unwrap();
    for reader in compilers {
        assert_rejected(
            &run(reader, &provider, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_adjacent_immutable_byte_ranges() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let compilers = [c0, c1.as_path()];
    let owner = fixture.0.join("range-owner");
    let contract = owner.join("packages/test/adjacent/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/adjacent\" {}\n",
    )
    .unwrap();
    let requirements = r#"contract Adjacent {
    function check(input: &Slice<UInt8>, at: UnsignedWord) -> () effects { read(input) }
        requires at + 6 <= input.len
        requires input[at] == 56 and input[at + 3] == 57
        requires forall(i, 2, input[(at + 1) + i] > 31)
        requires forall(i, 2, input[(at + 1) + i] < 64)
        requires forall(i, 2, input[(at + 4) + i] > 31)
        ensures forall(i, 6, input[at + i] >= 32)
        terminates
    function empty(input: &Slice<UInt8>, first: UnsignedWord, end: UnsignedWord) -> ()
        effects { read(input) }
        requires end <= first
        ensures forall(i, to_natural(end) - first, input[input.len + 1 + i] == 17)
        terminates
}
"#;
    let source = contract.join("adjacent.truss");
    fs::write(&source, requirements).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"test/inline-adjacent\" { requires Adjacent from \"test/adjacent\" version \"1.0.0\" }\n",
    ).unwrap();
    fs::write(
        owner.join("inline_adjacent.truss"),
        r#"implementation InlineAdjacent of Adjacent {
    function check(input: &Slice<UInt8>, at: UnsignedWord) -> () {}
    function empty(input: &Slice<UInt8>, first: UnsignedWord, end: UnsignedWord) -> () {}
}
"#,
    )
    .unwrap();
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(directory)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    succeed(run(c0, &owner, &["lock"]));
    let evidence = owner.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &owner, &["proof", "update"]));
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
        }
        fs::remove_file(&evidence).unwrap();
    }
    for invalid in [
        requirements.replace("input[(at + 4) + i]", "input[(at + 3) + i]"),
        requirements.replace("requires end <= first", "requires end >= first"),
    ] {
        assert_ne!(invalid, requirements);
        fs::write(&source, invalid).unwrap();
        succeed(run(c0, &contract, &["lock"]));
        succeed(run(c0, &contract, &["proof", "update"]));
        succeed(run(c0, &owner, &["lock"]));
        for reader in compilers {
            assert_rejected(
                &run(reader, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!evidence.exists());
        }
    }
}

#[test]
fn both_compilers_replay_published_radix_fold_pairs() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let compilers = [c0, c1.as_path()];
    let owner = fixture.0.join("fold-owner");
    let contract = owner.join("packages/test/hex-pair/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/hex-pair\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("pair.truss"),
        r#"contract HexPair {
    function pack(input: &Slice<UInt8>) -> UInt32 effects { read(input) }
        requires input.len >= 2
        requires input[0] >= 65 and input[0] <= 70 and input[1] >= 65 and input[1] <= 70
        ensures radix_fold_pair(input, 0, 1, 1, 16, ascii_hex, 16, 10, 0, result)
        terminates
    function relay(input: &Slice<UInt8>) -> UInt32 effects { read(input) }
        requires input.len >= 2
        requires input[0] >= 65 and input[0] <= 70 and input[1] >= 65 and input[1] <= 70
        ensures radix_fold_pair(input, 0, 1, 1, 16, ascii_hex, 16, 10, 0, result)
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"test/inline-hex-pair\" {\n    requires HexPair from \"test/hex-pair\" version \"1.0.0\"\n}\n",
    )
    .unwrap();
    let original = r#"implementation InlineHexPair of HexPair {
    function pack(input: &Slice<UInt8>) -> UInt32 {
        let first = UInt32(input[0]) - 55
        let second = UInt32(input[1]) - 55
        proof {
            assert radix_fold(input, 0, 1, 0, 16, ascii_hex, first)
            assert radix_fold(input, 1, 2, 0, 16, ascii_hex, second)
        }
        (first - 10) * 16 + second
    }
    function relay(input: &Slice<UInt8>) -> UInt32 {
        pack(input)
    }
}
"#;
    let body = owner.join("pair.truss");
    fs::write(&body, original).unwrap();
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(directory)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    succeed(run(c0, &owner, &["lock"]));
    let proof = owner.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &owner, &["proof", "update"]));
        let before = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
            succeed(run(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), before);
        }
        fs::remove_file(&proof).unwrap();
    }
    succeed(run(c0, &owner, &["proof", "update"]));
    let published = fs::read(&proof).unwrap();
    for (before, after) in [
        ("* 16 + second", "* 15 + second"),
        ("pack(input)", "pack(input) + 1"),
    ] {
        let changed = original.replace(before, after);
        assert_ne!(changed, original);
        fs::write(&body, changed).unwrap();
        for reader in compilers {
            assert_rejected(
                &run(reader, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

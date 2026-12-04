use super::*;

const SOURCE: &str = include_str!("../fixtures/package-proof/replace.truss");
const MANIFEST: &str = include_str!("../fixtures/package-proof/package.truss");
const LOCK: &str = include_str!("../fixtures/package-proof/package.lock");
const EVIDENCE: &[u8] = include_bytes!("../fixtures/package-proof/package.proof");
pub(super) const TEXT_PROOF_HEADER: &str = "truss-proof-v1\n";

fn proof_text(bytes: &[u8]) -> &str {
    let contents = std::str::from_utf8(bytes).expect("text package evidence");
    assert!(contents.starts_with(TEXT_PROOF_HEADER));
    contents
}

fn proof_records(bytes: &[u8]) -> impl Iterator<Item = &str> {
    proof_text(bytes)
        .strip_suffix('\n')
        .expect("final proof newline")
        .split("\n\n")
        .skip(1)
}

pub(super) fn proof_claim_count(bytes: &[u8]) -> u32 {
    proof_records(bytes)
        .filter(|record| record.starts_with("claim "))
        .count()
        .try_into()
        .unwrap()
}

fn proof_witness_count(bytes: &[u8]) -> u32 {
    proof_records(bytes)
        .filter(|record| record.starts_with("witness "))
        .count()
        .try_into()
        .unwrap()
}

fn proof_inventory(bytes: &[u8]) -> (u32, u32) {
    (proof_claim_count(bytes), proof_witness_count(bytes))
}

fn proof_from_records<'a>(records: impl IntoIterator<Item = &'a str>) -> String {
    let mut proof = TEXT_PROOF_HEADER.to_owned();
    for record in records {
        proof.push('\n');
        proof.push_str(record);
        proof.push('\n');
    }
    proof
}

#[test]
fn both_compilers_write_and_replay_text_package_proofs() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let copy_source = |release: &str, file: &str, destination: &Path| {
        fs::create_dir_all(destination).unwrap();
        for name in ["package.truss", file] {
            fs::copy(library.join(release).join(name), destination.join(name)).unwrap();
        }
    };
    let run = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };

    let logic_text = include_str!("../../../library/memory/bytes/package.proof");
    let affine_text = include_str!("../../../library/io/byte-transfer/inline/package.proof");

    let logic = fixture.0.join("bytes");
    let affine = fixture.0.join("inline-byte-transfer");
    let contract_path = "packages/truss/io/byte-transfer/1.0.0";
    let provider_release = "io/byte-transfer/inline";
    copy_source("memory/bytes", "bytes.truss", &logic);
    copy_source(provider_release, "inline_byte_transfer.truss", &affine);
    let client = fixture.0.join("client");
    for owner in [&affine, &client] {
        let contract = owner.join(contract_path);
        copy_source("io/byte-transfer", "byte_transfer.truss", &contract);
        fs::write(contract.join("package.proof"), TEXT_PROOF_HEADER).unwrap();
    }
    for (root, expected) in [(&logic, logic_text), (&affine, affine_text)] {
        succeed(run(bootstrap, root, &["lock"]));
        let proof = root.join("package.proof");
        for writer in compilers {
            succeed(run(writer, root, &["proof", "update"]));
            let generated = fs::read(&proof).unwrap();
            assert_eq!(proof_inventory(&generated), (1, 1));
            if root == &logic {
                // This logic witness has one straightforward derivation.
                assert_eq!(proof_text(&generated), expected);
            }
            for reader in compilers {
                succeed(run(reader, root, &["proof", "check"]));
            }
            fs::remove_file(&proof).unwrap();
        }
        fs::write(&proof, expected).unwrap();
        for reader in compilers {
            succeed(run(reader, root, &["proof", "check"]));
            succeed(run(reader, root, &["proof", "update"]));
            assert_eq!(fs::read_to_string(&proof).unwrap(), expected);
        }
        for reader in compilers {
            fs::write(&proof, format!("{expected}\n")).unwrap();
            assert_rejected(&run(reader, root, &["proof", "check"]), &["package.proof"]);
            succeed(run(reader, root, &["proof", "update"]));
            succeed(run(reader, root, &["proof", "check"]));
        }
    }
    let contract = affine.join(contract_path);
    succeed(run(bootstrap, &contract, &["lock"]));
    let contract_proof = contract.join("package.proof");
    for reader in compilers {
        succeed(run(reader, &contract, &["check"]));
        succeed(run(reader, &contract, &["check", "--replay-only"]));
    }
    // Neither the retired disk format nor the self-hosted replay buffer is a
    // valid package.proof, even for an empty declaration inventory.
    for invalid in [b"TRUSPKG1\0\0\0\0\0\0\0\0", b"TRUSINT1\0\0\0\0\0\0\0\0"] {
        fs::write(&contract_proof, invalid).unwrap();
        for reader in compilers {
            for args in [
                &["check"][..],
                &["check", "--replay-only"],
                &["proof", "check"],
            ] {
                assert_rejected(&run(reader, &contract, args), &["package.proof"]);
            }
        }
    }

    let provider = client.join("packages/truss/io/byte-transfer/inline/1.0.0");
    copy_source(provider_release, "inline_byte_transfer.truss", &provider);
    let imported = provider.join("package.proof");
    fs::write(&imported, affine_text).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/text-proof-client" {
    requires ByteTransfer from "truss/io/byte-transfer" version "1.0.0"
    bind ByteTransfer to provider "truss/io/byte-transfer/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports B = ByteTransfer {
    if B.acknowledge_prefix(5, 10, 2, true) == 7 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    for reader in compilers {
        succeed(run(reader, &client, &["check"]));
    }

    // The final row no longer uses the negated goal. The replacement witness
    // has its own correct block digest and a current consumer pin.
    let bad = affine_text
        .replace("combine 1 * @2 + 1 * @3", "combine 1 * @2 + 1 * @2")
        .replace(
            "07f3c95c8f5058ff6954866f669a489447e00822348864dd6ced0386893f542c",
            "143834992b9eff8e4a24e435e7f0a3f9b7644f355a5c3ddf605ee41acc8fc11a",
        );
    fs::write(&imported, bad).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    assert_rejected(
        &run(bootstrap, &client, &["check"]),
        &[
            "package.proof",
            "affine certificate does not derive a contradiction",
        ],
    );
    assert_rejected(&run(&self_hosted, &client, &["check"]), &["package.proof"]);
}

#[test]
fn both_compilers_publish_and_replay_the_frame_provider() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, self_hosted.as_path()];
    let root = &fixture.0;
    let contract = root.join("packages/net/frame-length/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        include_str!("../../../programs/frame-check/packages/net/frame-length/1.0.0/package.truss"),
    )
    .unwrap();
    let contract_file = contract.join("frame_length.truss");
    let contract_source = include_str!(
        "../../../programs/frame-check/packages/net/frame-length/1.0.0/frame_length.truss"
    );
    fs::write(
        root.join("package.truss"),
        r#"package "net/big-endian-frame-length" {
    requires FrameLength from "net/frame-length" version "1.0.0"
}
"#,
    )
    .unwrap();
    let provider_file = root.join("big_endian.truss");
    let provider = include_str!(
        "../../../programs/frame-check/packages/net/big-endian-frame-length/1.0.0/big_endian.truss"
    );
    fs::write(&provider_file, provider).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    let proof_file = root.join("package.proof");
    let multiple_errors = contract_source
        .replace("TruncatedHeader }", "TruncatedHeader, InvalidHeader }")
        .replace("Error(TruncatedHeader)", "Error(TruncatedHeader())");
    for source in [contract_source, &multiple_errors] {
        fs::write(&contract_file, source).unwrap();
        succeed(run(bootstrap, &["lock", "--offline"]));
        for writer in compilers {
            succeed(run(writer, &["proof", "update"]));
            assert_eq!(proof_inventory(&fs::read(&proof_file).unwrap()), (1, 1));
            for reader in compilers {
                succeed(run(reader, &["proof", "check"]));
            }
            fs::remove_file(&proof_file).unwrap();
        }
    }
    for (before, after) in [
        ("Success(high * 256 + low)", "Success(high * 255 + low)"),
        ("return Error(TruncatedHeader)", "return Success(0)"),
        (
            "return Error(TruncatedHeader)",
            "return Error(InvalidHeader)",
        ),
    ] {
        let invalid = provider.replace(before, after);
        assert_ne!(invalid, provider);
        fs::write(&provider_file, invalid).unwrap();
        for writer in compilers {
            assert_rejected(&run(writer, &["proof", "update"]), &["package.proof"]);
        }
    }
}

#[test]
fn package_proof_replays_the_checked_in_snapshot() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = &fixture.0;
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    let entry = package.join("replace.truss");
    fs::write(&entry, SOURCE).unwrap();
    let command =
        |args: &[&str]| bounded_output(Command::new(bootstrap).current_dir(package).args(args));
    succeed(command(&["lock"]));
    assert_eq!(
        fs::read_to_string(package.join("package.lock")).unwrap(),
        LOCK
    );
    let proof = package.join("package.proof");
    assert_rejected(&command(&["proof", "check"]), &["package.proof"]);
    succeed(command(&["proof", "update"]));
    let bytes = fs::read(&proof).unwrap();
    proof_text(&bytes);
    assert_eq!(bytes, EVIDENCE);
    succeed(command(&["proof", "check"]));
    let report = String::from_utf8(succeed(command(&["proof", "inspect"]))).unwrap();
    assert!(
        report.contains("main") && report.contains("replace"),
        "{report}"
    );
    succeed(command(&["build", "--replay-only"]));
    succeed(command(&["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), bytes);

    let mut corrupt = bytes.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(&proof, corrupt).unwrap();
    assert_rejected(&command(&["proof", "check"]), &["package.proof"]);
    fs::write(&proof, &bytes).unwrap();

    fs::write(
        &entry,
        SOURCE.replace("main() -> UInt8 { 0 }", "main() -> UInt8 { 1 }"),
    )
    .unwrap();
    assert_rejected(&command(&["proof", "check"]), &["package.proof", "stale"]);
    fs::write(
        &entry,
        SOURCE.replace("words[other] = value", "words[place] = value"),
    )
    .unwrap();
    assert_rejected(&command(&["proof", "update"]), &["package.proof", "frame"]);
    assert_eq!(fs::read(&proof).unwrap(), bytes);
}

#[test]
fn both_compilers_replay_ordinary_application_roots() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let package = fixture.0.join("application");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "application" {
    requires Process from "truss/system/process" version "1.0.0"
    bind Process to provider "truss/system/process/system" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = r#"
const CHOICE: UInt64 = 1
record Index { offset: UInt64 }

function read_at(bytes: &Slice<UInt8>, index: Index) -> UInt8 effects { read(bytes) } {
    bytes[index.offset]
}

function prefixed() -> Bool imports B = Bytes { B.starts_with(&"Truss", 0, &"Tr") }

function main() -> UInt8 imports P = Process effects { host_io } {
    if P.argument_count() == 0 { return 1 }
    if read_at(&"wxyz", Index { offset: CHOICE }) != 'x' { return 2 }
    if prefixed() == false { return 3 }
    0
}
"#;
    let body = package.join("main.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let proof = package.join("package.proof");
    let mut published = Vec::new();
    for writer in compilers {
        succeed(command(writer, &["lock"]));
        succeed(command(writer, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&artifact), (3, 0));
        if published.is_empty() {
            published = artifact;
        } else {
            assert_eq!(artifact, published);
        }
        for reader in compilers {
            succeed(command(reader, &["proof", "check"]));
            succeed(command(reader, &["build", "--replay-only", "-o", "native"]));
            succeed(bounded_output(&mut Command::new(package.join("native"))));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &published).unwrap();
    for extra in [
        "function impossible() -> Bool ensures result { false }",
        "function failed_call() -> UInt64 imports B = Bytes { B.matching_prefix(&\"a\", 1, &\"a\") }",
    ] {
        fs::write(&body, format!("{source}\n{extra}\n")).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &["proof", "check"]), &["package.proof"]);
            assert_rejected(&command(compiler, &["proof", "update"]), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_owned_region_primitives() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/regions/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/regions\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("regions.truss"),
        r#"contract Regions {
    function reserve(capacity: UInt64) -> ByteRegion effects { host_io }
        ensures result.len == capacity or result.len == 0
    function release(owner: ByteRegion) -> () effects { host_io }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/native-regions" {
    requires Regions from "example/regions" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = r#"implementation NativeRegions of Regions {
    external function map(capacity: UInt64) -> ByteRegion effects { host_io } = "memory_map"
    external function unmap(owner: ByteRegion) -> () effects { host_io } = "memory_unmap"

    function reserve(capacity: UInt64) -> ByteRegion {
        let first = map(capacity)
        let surviving = map(capacity)
        unmap(first)
        surviving
    }

    function release(owner: ByteRegion) -> () { unmap(owner) }
}
"#;
    let body = author.join("native_regions.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let proof = author.join("package.proof");
    let mut published = Vec::new();
    for writer in compilers {
        succeed(command(writer, &contract, &["lock"]));
        succeed(command(writer, &contract, &["proof", "update"]));
        succeed(command(writer, &author, &["lock"]));
        succeed(command(writer, &author, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&artifact), (2, 0));
        if published.is_empty() {
            published = artifact;
        } else {
            assert_eq!(artifact, published);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &published).unwrap();

    let client = fixture.0.join("region-client");
    for (source, coordinate, filename) in [
        (contract.as_path(), "regions", "regions.truss"),
        (author.as_path(), "native-regions", "native_regions.truss"),
    ] {
        let imported = client
            .join("packages/example")
            .join(coordinate)
            .join("1.0.0");
        fs::create_dir_all(&imported).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", filename] {
            fs::copy(source.join(name), imported.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "region-client" {
    requires Regions from "example/regions" version "1.0.0"
    bind Regions to provider "example/native-regions" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports R = Regions effects { host_io } {
    let empty = R.reserve(0)
    let zero = empty.len
    R.release(empty)
    let mapped = R.reserve(64)
    let length = mapped.len
    R.release(mapped)
    if zero == 0 and length == 64 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        succeed(command(compiler, &client, &["lock"]));
        succeed(command(
            compiler,
            &client,
            &["build", "--replay-only", "-o", "native"],
        ));
        succeed(bounded_output(&mut Command::new(client.join("native"))));
    }

    fs::write(
        &body,
        source.replace("let surviving = map(capacity)", "let surviving = map(32)"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    fs::write(&body, source.replace("unmap(first)", "unmap(surviving)")).unwrap();
    for compiler in compilers {
        let rejected = command(compiler, &author, &["proof", "update"]);
        assert!(!rejected.status.success(), "reused a released owner");
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_publish_and_check_the_same_package_proof() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("replace");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("replace.truss"), SOURCE).unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &["lock"]));
    let path = package.join("package.proof");
    succeed(command(bootstrap, &["proof", "update"]));
    let rust = fs::read(&path).unwrap();
    succeed(command(&self_hosted, &["proof", "check"]));
    fs::remove_file(&path).unwrap();
    succeed(command(&self_hosted, &["proof", "update"]));
    let truss = fs::read(&path).unwrap();
    assert_eq!(rust, truss);
    succeed(command(bootstrap, &["proof", "check"]));
    for compiler in [bootstrap, self_hosted.as_path()] {
        succeed(command(compiler, &["build", "--replay-only"]));
    }

    // Changing source while retaining well-formed evidence must fail both readers.
    fs::write(
        package.join("replace.truss"),
        SOURCE.replace("{ 0 }", "{ 1 }"),
    )
    .unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(&command(compiler, &["proof", "check"]), &["package.proof"]);
        assert_eq!(fs::read(&path).unwrap(), truss);
    }

    fs::write(package.join("replace.truss"), SOURCE).unwrap();
    let external = fixture.0.join("outside.proof");
    fs::rename(&path, &external).unwrap();
    std::os::unix::fs::symlink(&external, &path).unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        for action in ["check", "update"] {
            assert_rejected(&command(compiler, &["proof", action]), &["package.proof"]);
        }
        assert_eq!(fs::read_link(&path).unwrap(), external);
        assert_eq!(fs::read(&external).unwrap(), truss);
    }
}

#[test]
fn package_proof_writers_wait_for_the_same_directory_lock() {
    use std::{sync::mpsc, thread, time::Duration};

    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let root = fixture.0.join("author");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("package.truss"), MANIFEST).unwrap();
    fs::write(root.join("replace.truss"), SOURCE).unwrap();
    succeed(bounded_output(
        Command::new(bootstrap).current_dir(&root).arg("lock"),
    ));
    let proof = root.join("package.proof");
    let directory = fs::File::open(&root).unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        directory.lock().unwrap();
        let locked = thread::scope(|scope| {
            let (send, receive) = mpsc::channel();
            let root = &root;
            scope.spawn(move || {
                let output = bounded_output(
                    Command::new(compiler)
                        .current_dir(root)
                        .args(["proof", "update"]),
                );
                send.send(output).unwrap();
            });
            let before_unlock = receive.recv_timeout(Duration::from_millis(300));
            let waited =
                !proof.exists() && matches!(before_unlock, Err(mpsc::RecvTimeoutError::Timeout));
            directory.unlock().unwrap();
            let output = before_unlock.unwrap_or_else(|_| receive.recv().unwrap());
            succeed(output);
            waited
        });
        assert!(
            locked,
            "{} did not wait for the writer lock",
            compiler.display()
        );
        assert_eq!(fs::read(&proof).unwrap(), EVIDENCE);
        fs::remove_file(&proof).unwrap();
    }
}

#[test]
fn both_compilers_import_a_published_provider_from_its_own_package() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let app = fixture.0.join("app");
    let author = fixture.0.join("author");
    let contract_author = fixture.0.join("contract-author");
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/checked-store");
    let contract = "packages/example/word-store/1.0.0";
    let provider_path = "packages/example/inline-store/1.0.0";
    let provider = app.join(provider_path);
    fs::create_dir(&contract_author).unwrap();
    let published_contract = example.join(contract);
    for file in ["package.truss", "word_store.truss"] {
        fs::copy(published_contract.join(file), contract_author.join(file)).unwrap();
    }
    for package in [&app, &author] {
        let directory = package.join(contract);
        fs::create_dir_all(&directory).unwrap();
        for file in ["package.truss", "word_store.truss", "package.proof"] {
            fs::copy(published_contract.join(file), directory.join(file)).unwrap();
        }
    }
    for file in ["package.truss", "main.truss"] {
        fs::copy(example.join(file), app.join(file)).unwrap();
    }
    fs::create_dir_all(&provider).unwrap();
    for file in ["package.truss", "inline_store.truss"] {
        let source = example.join(provider_path).join(file);
        fs::copy(&source, author.join(file)).unwrap();
        fs::copy(&source, provider.join(file)).unwrap();
    }

    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    let contract_proof = contract_author.join("package.proof");
    let canonical_contract = fs::read(published_contract.join("package.proof")).unwrap();
    assert_eq!(canonical_contract, TEXT_PROOF_HEADER.as_bytes());
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(command(writer, &contract_author, &["lock"]));
        assert_eq!(
            fs::read(contract_author.join("package.lock")).unwrap(),
            fs::read(published_contract.join("package.lock")).unwrap()
        );
        succeed(command(writer, &contract_author, &["proof", "update"]));
        assert_eq!(fs::read(&contract_proof).unwrap(), canonical_contract);
        succeed(command(reader, &contract_author, &["proof", "check"]));
        fs::remove_file(&contract_proof).unwrap();
    }
    fs::write(&contract_proof, &canonical_contract).unwrap();
    let contract_source = contract_author.join("word_store.truss");
    let original = fs::read_to_string(&contract_source).unwrap();
    for (expression, invalid) in [
        ("place < other", "result < other"),
        ("old(words[place])", "old(result)"),
        ("old(snapshot(words))", "old(snapshot(value))"),
    ] {
        fs::write(&contract_source, original.replacen(expression, invalid, 1)).unwrap();
        for compiler in compilers {
            let refused = command(compiler, &contract_author, &["proof", "update"]);
            assert!(!refused.status.success(), "{invalid}: {refused:?}");
            assert_eq!(fs::read(&contract_proof).unwrap(), canonical_contract);
        }
    }
    succeed(command(bootstrap, &author, &["lock"]));
    assert_eq!(
        fs::read(author.join("package.lock")).unwrap(),
        fs::read(example.join(provider_path).join("package.lock")).unwrap()
    );
    succeed(command(bootstrap, &author, &["check"]));
    succeed(command(bootstrap, &app, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &app, &["check"]), &["package.proof"]);
    }
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let author_proof = author.join("package.proof");
    let bootstrap_proof = fs::read(&author_proof).unwrap();
    assert_eq!(
        bootstrap_proof,
        fs::read(example.join(provider_path).join("package.proof")).unwrap()
    );
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&author_proof).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&author_proof).unwrap(), bootstrap_proof);
    succeed(command(bootstrap, &author, &["proof", "check"]));
    for compiler in compilers {
        succeed(command(compiler, &author, &["check", "--replay-only"]));
    }

    let proof = provider.join("package.proof");
    fs::copy(author_proof, &proof).unwrap();
    succeed(command(&self_hosted, &app, &["lock"]));
    assert_eq!(
        fs::read(app.join("package.lock")).unwrap(),
        fs::read(example.join("package.lock")).unwrap()
    );
    let local_receipt = app.join("build/aarch64-apple-darwin/.proof-cache");
    for compiler in compilers {
        assert!(!local_receipt.exists());
        succeed(command(compiler, &app, &["check", "--replay-only"]));
        succeed(command(compiler, &app, &["build", "--replay-only"]));
        assert!(!local_receipt.exists());
        succeed(command(compiler, &app, &["run"]));
    }
    let work = command(bootstrap, &app, &["check", "--proof-work-stats"]);
    let counts = String::from_utf8_lossy(&work.stderr);
    assert!(
        counts.contains("package-proof example/inline-store@1.0.0:Store replayed"),
        "{counts}"
    );
    assert!(
        counts.contains("provider example/inline-store@1.0.0:Store replayed=0 searched=0"),
        "{counts}"
    );
    succeed(work);

    let valid = fs::read(&proof).unwrap();
    let caller = app.join("main.truss");
    let edited = fs::read_to_string(&caller).unwrap().replace("11", "13");
    fs::write(&caller, edited).unwrap();
    for compiler in compilers {
        succeed(command(compiler, &app, &["run"]));
    }
    assert_eq!(fs::read(&proof).unwrap(), valid);

    fs::remove_file(&proof).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &app, &["check"]),
            &["missing locked evidence", "package.lock"],
        );
    }
    let mut tampered = valid.clone();
    *tampered.last_mut().unwrap() ^= 1;
    fs::write(&proof, &tampered).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &app, &["check"]),
            &["pin mismatch", "package.lock"],
        );
    }
    succeed(command(bootstrap, &app, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &app, &["check"]), &["package.proof"]);
    }
    assert_eq!(fs::read(&proof).unwrap(), tampered);
}

#[test]
fn both_compilers_require_every_operation_of_each_published_provider() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let app = fixture.0.join("client");
    fs::create_dir_all(&app).unwrap();
    let example =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/checked-store/packages/example");
    let interface = fs::read_to_string(example.join("word-store/1.0.0/word_store.truss")).unwrap();
    let realization =
        fs::read_to_string(example.join("inline-store/1.0.0/inline_store.truss")).unwrap();
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    let mut manifest = String::from("package \"client\" {\n");
    let mut proofs = Vec::new();
    for (suffix, operation_count, author_compiler) in
        [("Left", 3, bootstrap), ("Right", 1, self_hosted.as_path())]
    {
        let provider_name = format!("example/provider-{suffix}");
        let contract_name = format!("example/contract-{suffix}");
        let binding = format!("{suffix}Store");
        let author = fixture.0.join(suffix);
        let imports =
            format!("    requires {binding} from \"{contract_name}\" version \"1.0.0\"\n");
        manifest.push_str(&imports);
        manifest.push_str(&format!(
            "    bind {binding} to provider \"{provider_name}\" version \"1.0.0\"\n"
        ));

        for importer in [&app, &author] {
            let directory = importer.join("packages").join(&contract_name).join("1.0.0");
            fs::create_dir_all(&directory).unwrap();
            fs::write(
                directory.join("package.truss"),
                format!("package \"{contract_name}\" {{}}"),
            )
            .unwrap();
            let operations = interface
                .split_once("{\n")
                .unwrap()
                .1
                .strip_suffix("}\n")
                .unwrap();
            let contents = (0..operation_count)
                .map(|index| operations.replace("replace(", &format!("replace{index}(")))
                .collect::<String>();
            fs::write(
                directory.join("interface.truss"),
                format!("contract {binding} {{\n{contents}}}"),
            )
            .unwrap();
        }

        let operations = realization
            .split_once("{\n")
            .unwrap()
            .1
            .strip_suffix("}\n")
            .unwrap();
        let contents = (0..operation_count)
            .map(|index| operations.replace("replace(", &format!("replace{index}(")))
            .collect::<String>();
        fs::write(
            author.join("implementation.truss"),
            format!("implementation Inline{suffix} of {binding} {{\n{contents}}}"),
        )
        .unwrap();
        fs::write(
            author.join("package.truss"),
            format!("package \"{provider_name}\" {{\n{imports}}}"),
        )
        .unwrap();
        succeed(command(author_compiler, &author, &["lock"]));
        succeed(command(author_compiler, &author, &["proof", "update"]));
        for compiler in [bootstrap, self_hosted.as_path()] {
            succeed(command(compiler, &author, &["proof", "check"]));
        }
        let bytes = fs::read(author.join("package.proof")).unwrap();
        assert_eq!(proof_claim_count(&bytes), operation_count);
        assert_eq!(proof_witness_count(&bytes), 2);

        let directory = app.join("packages").join(&provider_name).join("1.0.0");
        fs::create_dir_all(&directory).unwrap();
        for file in ["package.truss", "implementation.truss", "package.proof"] {
            fs::copy(author.join(file), directory.join(file)).unwrap();
        }
        proofs.push((directory.join("package.proof"), bytes));
    }
    manifest.push_str("}\n");
    fs::write(app.join("package.truss"), manifest).unwrap();
    fs::write(
        app.join("main.truss"),
        r#"function main() -> UInt8
    imports L = LeftStore, R = RightStore
{
    let mutable words: [UInt64; 2] = [3, 7]
    let previous = L.replace0(&mutable words, 0, 1, 11)
    let replaced = R.replace0(&mutable words, 0, 1, 13)
    if previous == 3 and replaced == 3 and words[1] == 13 { 0 } else { 1 }
}"#,
    )
    .unwrap();
    succeed(command(bootstrap, &app, &["lock"]));
    for compiler in [bootstrap, self_hosted.as_path()] {
        succeed(command(compiler, &app, &["run"]));
    }
    for (path, bytes) in proofs {
        let incomplete = if proof_claim_count(&bytes) > 1 {
            // All operations use the same witness blocks. Removing the first
            // declaration leaves a structurally valid file with missing coverage.
            proof_from_records(proof_records(&bytes).skip(1))
        } else {
            TEXT_PROOF_HEADER.to_owned()
        };
        fs::write(&path, incomplete).unwrap();
        succeed(command(bootstrap, &app, &["lock"]));
        for compiler in [bootstrap, self_hosted.as_path()] {
            assert_rejected(&command(compiler, &app, &["check"]), &["package.proof"]);
        }
        fs::write(path, bytes).unwrap();
    }
}

#[test]
fn both_compilers_check_the_allocation_template_before_any_type_is_selected() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let provider = fixture.0.join("provider");
    let client = fixture.0.join("client");
    let example =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/package-proof-allocation");
    let contract = "packages/example/storage-allocation/1.0.0";
    let realization = "packages/example/inline-allocation/1.0.0";
    let interface =
        fs::read_to_string(example.join(contract).join("storage_allocation.truss")).unwrap();
    for package in [&provider, &client] {
        let directory = package.join(contract);
        fs::create_dir_all(&directory).unwrap();
        fs::copy(
            example.join(contract).join("package.truss"),
            directory.join("package.truss"),
        )
        .unwrap();
        fs::write(directory.join("storage_allocation.truss"), &interface).unwrap();
    }
    let provider_source = example.join(realization);
    fs::copy(
        provider_source.join("package.truss"),
        provider.join("package.truss"),
    )
    .unwrap();
    let source = fs::read_to_string(provider_source.join("inline_allocation.truss")).unwrap();
    let path = provider.join("inline_allocation.truss");
    fs::write(&path, &source).unwrap();
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    succeed(command(bootstrap, &provider, &["lock"]));
    assert_eq!(
        fs::read(provider.join("package.lock")).unwrap(),
        fs::read(provider_source.join("package.lock")).unwrap()
    );
    succeed(command(bootstrap, &provider, &["proof", "update"]));
    let proof = provider.join("package.proof");
    let valid = fs::read(&proof).unwrap();
    assert_eq!(
        valid,
        fs::read(provider_source.join("package.proof")).unwrap()
    );
    assert_eq!(proof_inventory(&valid), (1, 0));
    succeed(command(&self_hosted, &provider, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(&self_hosted, &provider, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), valid);
    succeed(command(bootstrap, &provider, &["proof", "check"]));
    for invalid_source in [
        source.replace("allocate<T>(requested)", "allocate<T>(0)"),
        source.replace("allocate<T>(requested)", "allocate<UInt8>(requested)"),
        format!(
            "{}\n    private function unchecked(value: UInt8) -> UInt8 {{ value + 1 }}\n}}",
            source.trim_end().strip_suffix('}').unwrap()
        ),
    ] {
        assert_ne!(invalid_source, source);
        fs::write(&path, invalid_source).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &["package.proof"],
            );
        }
        assert_eq!(fs::read(&proof).unwrap(), valid);
    }
    fs::write(&path, &source).unwrap();
    let contract_source = provider.join(contract).join("storage_allocation.truss");
    for invalid_contract in [
        interface.replace("storage.len == 0", "storage.len == 1"),
        interface.replace("allocation_rejected(reason)", "false"),
    ] {
        fs::write(&contract_source, invalid_contract).unwrap();
        succeed(command(bootstrap, &provider, &["lock"]));
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &["package.proof"],
            );
        }
        assert_eq!(fs::read(&proof).unwrap(), valid);
    }
    fs::write(&contract_source, interface).unwrap();
    succeed(command(bootstrap, &provider, &["lock"]));
    succeed(command(bootstrap, &provider, &["proof", "check"]));

    let staged = client.join(realization);
    fs::create_dir_all(&staged).unwrap();
    for file in ["package.truss", "inline_allocation.truss", "package.proof"] {
        fs::copy(provider.join(file), staged.join(file)).unwrap();
    }
    for file in ["package.truss", "main.truss"] {
        fs::copy(example.join(file), client.join(file)).unwrap();
    }
    succeed(command(&self_hosted, &client, &["lock"]));
    assert_eq!(
        fs::read(client.join("package.lock")).unwrap(),
        fs::read(example.join("package.lock")).unwrap()
    );
    let checked = command(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(String::from_utf8_lossy(&checked.stderr).contains(
        "provider example/inline-allocation@1.0.0:AllocateStorage replayed=0 searched=0"
    ));
    succeed(checked);
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    let image = fixture.0.join("allocation");
    let image_path = image.to_str().unwrap();
    succeed(command(&self_hosted, &client, &["build", "-o", image_path]));
    let report = String::from_utf8(succeed(command(
        bootstrap,
        &client,
        &["verify", "--heap", "--image", image_path],
    )))
    .unwrap();
    assert!(report.contains("1 mapped, 1 released, exit 0"), "{report}");
    assert!(report.contains("0 mapped, 0 released, exit 1"), "{report}");
}

#[test]
fn both_compilers_check_published_contracts() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let clock_source = library.join("system/clock");
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    let empty_proof = TEXT_PROOF_HEADER.as_bytes();
    for (package, file) in [
        ("system/clock", "clock.truss"),
        ("system/process", "process.truss"),
        ("network/dns", "dns.truss"),
        ("network/ip-address", "ip_address.truss"),
        ("encoding/byte-order", "byte_order.truss"),
        ("encoding/journal-frame", "journal_frame.truss"),
        ("encoding/numbers", "numbers.truss"),
        ("encoding/utf8", "utf8.truss"),
        ("encoding/json", "json.truss"),
        ("io/files", "files.truss"),
        ("collections/scalar-keys", "scalar_keys.truss"),
        ("collections/owning-set", "owning_set.truss"),
        ("collections/vec", "vec.truss"),
    ] {
        let source = library.join(package);
        let author = fixture.0.join(package);
        fs::create_dir_all(&author).unwrap();
        for name in ["package.truss", file] {
            fs::copy(source.join(name), author.join(name)).unwrap();
        }
        succeed(command(bootstrap, &author, &["lock"]));
        let lock = fs::read(author.join("package.lock")).unwrap();
        assert_eq!(lock, fs::read(source.join("package.lock")).unwrap());
        succeed(command(&self_hosted, &author, &["lock"]));
        assert_eq!(fs::read(author.join("package.lock")).unwrap(), lock);
        let proof = author.join("package.proof");
        let published = fs::read(source.join("package.proof")).unwrap();
        if package == "encoding/utf8" {
            assert_eq!(proof_claim_count(&published), 8);
            assert!(proof_text(&published).contains("claim lemma Utf8.append_covered_byte"));
        } else {
            assert_eq!(published, empty_proof);
        }
        for compiler in compilers {
            succeed(command(compiler, &author, &["check"]));
            assert!(!proof.exists());
            assert_rejected(
                &command(compiler, &author, &["check", "--replay-only"]),
                &["package.proof"],
            );
        }
        for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
            succeed(command(writer, &author, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), published);
            succeed(command(reader, &author, &["proof", "check"]));
            succeed(command(reader, &author, &["check", "--replay-only"]));
            fs::remove_file(&proof).unwrap();
        }
    }
    for (slug, name, original_text, invalid) in [
        (
            "collections/scalar-keys",
            "scalar_keys.truss",
            "equal<Key: Integer>",
            "equal<Missing: Integer>",
        ),
        (
            "collections/scalar-keys",
            "scalar_keys.truss",
            "ensures if result",
            "ensures if first",
        ),
        (
            "collections/scalar-keys",
            "scalar_keys.truss",
            "-> Bool",
            "-> Option<Key>",
        ),
        ("collections/owning-set", "owning_set.truss", " / 8", " / 0"),
        (
            "collections/vec",
            "vec.truss",
            "failure.incoming",
            "failure.missing",
        ),
        (
            "collections/vec",
            "vec.truss",
            "incoming: Element,",
            "incoming: PushFailure<Bool>,",
        ),
        (
            "encoding/journal-frame",
            "journal_frame.truss",
            "to_natural(header[0]) * 16777216",
            "payload_length(header) * 16777216",
        ),
        (
            "encoding/numbers",
            "numbers.truss",
            "if value < 10 { width == 1 }",
            "if value < 10 { width }",
        ),
    ] {
        let package = fixture.0.join(slug);
        let source = package.join(name);
        let original = fs::read_to_string(&source).unwrap();
        let modified = original.replacen(original_text, invalid, 1);
        assert_ne!(original, modified);
        let proof = package.join("package.proof");
        fs::write(&proof, empty_proof).unwrap();
        fs::write(&source, modified).unwrap();
        for compiler in compilers {
            let refused = command(compiler, &package, &["proof", "update"]);
            assert!(!refused.status.success(), "{invalid}: {refused:?}");
            assert_eq!(fs::read(&proof).unwrap(), empty_proof);
        }
        fs::write(source, original).unwrap();
    }
    let files = fixture.0.join("io/files");
    let files_path = files.join("files.truss");
    let files_proof = files.join("package.proof");
    let file_declarations = fs::read_to_string(&files_path).unwrap();
    fs::write(&files_proof, empty_proof).unwrap();
    for (present, invalid) in [
        ("opaque resource type File", "opaque owned type File"),
        ("-> File effects", "-> Result<File, UInt8> effects"),
        (
            "function open_error(file: &File) -> UInt32 effects { read(file) }",
            "function open_error(file: &File) -> UInt32 effects { read(file) }\n        ensures result <= file.private_field",
        ),
    ] {
        let source = file_declarations.replacen(present, invalid, 1);
        assert_ne!(source, file_declarations);
        fs::write(&files_path, source).unwrap();
        for compiler in compilers {
            let refused = command(compiler, &files, &["proof", "update"]);
            assert!(!refused.status.success(), "{invalid}: {refused:?}");
            assert_eq!(fs::read(&files_proof).unwrap(), empty_proof);
        }
    }
    let clock = fixture.0.join("system/clock");
    let clock_code = fs::read_to_string(clock.join("clock.truss")).unwrap();
    let proof = clock.join("package.proof");
    fs::write(&proof, format!("{TEXT_PROOF_HEADER}\n")).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &clock, &["check"]), &["package.proof"]);
    }
    fs::write(&proof, empty_proof).unwrap();
    for (present, changed) in [
        ("ClockReading effects", "MissingType effects"),
        ("Reading(UnsignedWord)", "Reading(MissingPayload)"),
        ("effects { host_io }", "effects { host_io, host_io }"),
        (
            "effects { host_io }",
            "effects { host_io } ensures unknown == 0",
        ),
    ] {
        fs::write(
            clock.join("clock.truss"),
            clock_code.replacen(present, changed, 1),
        )
        .unwrap();
        for compiler in compilers {
            let refused = command(compiler, &clock, &["proof", "update"]);
            assert!(!refused.status.success(), "{refused:?}");
            assert_eq!(fs::read(&proof).unwrap(), empty_proof);
        }
    }

    let client = fixture.0.join("client");
    let contract = client.join("packages/truss/system/clock/1.0.0");
    let provider = client.join("packages/truss/system/clock/system/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for name in ["package.truss", "clock.truss", "package.proof"] {
        fs::copy(clock_source.join(name), contract.join(name)).unwrap();
    }
    let imported = contract.join("package.proof");
    compiler_package::copy_published_package(
        &library.join("system/clock/system"),
        &provider,
        Some("macos"),
    );
    fs::write(
        client.join("package.truss"),
        r#"package "clock-replay" {
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports Time = Clock effects { host_io } {
    match Time.monotonic_nanoseconds() {
        Reading(value) => if value > 0 { 0 } else { 1 },
        ClockUnavailable => 0,
    }
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check"]));
        succeed(command(compiler, &client, &["run"]));
    }
    fs::remove_file(&imported).unwrap();
    for compiler in compilers {
        let refused = command(compiler, &client, &["check"]);
        assert!(!refused.status.success(), "{refused:?}");
    }
    fs::write(&imported, format!("{TEXT_PROOF_HEADER}\n")).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
    // The malformed file is still malformed after an exact lock regeneration.
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }

    fs::write(&imported, empty_proof).unwrap();
    fs::write(
        contract.join("clock.truss"),
        format!(
            "{clock_code}\ncontract Unused {{ function goal() -> UInt8 ensures missing == 1 }}\n"
        ),
    )
    .unwrap();
    // Reconstruct all declarations even when the consumer selects only Clock.
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_publish_and_replay_the_public_byte_lemma() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/bytes");
    let author = fixture.0.join("author");
    let proof = author.join("package.proof");
    fs::create_dir(&author).unwrap();
    for file in ["package.truss", "bytes.truss"] {
        fs::copy(library.join(file), author.join(file)).unwrap();
    }
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(root)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    succeed(command(bootstrap, &author, &["lock"]));
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let evidence = fs::read(&proof).unwrap();
    assert_eq!(evidence, fs::read(library.join("package.proof")).unwrap());
    assert_eq!(
        fs::read(author.join("package.lock")).unwrap(),
        fs::read(library.join("package.lock")).unwrap()
    );
    assert_eq!(proof_inventory(&evidence), (1, 1));
    assert!(
        proof_records(&evidence)
            .next()
            .unwrap()
            .starts_with("claim lemma Bytes.absent_byte_at {")
    );
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), evidence);
    succeed(command(bootstrap, &author, &["proof", "check"]));
    for compiler in compilers {
        succeed(command(compiler, &author, &["check", "--replay-only"]));
    }

    let client = fixture.0.join("client");
    for (slug, source, declaration) in [
        ("memory/bytes", author.clone(), "bytes.truss"),
        (
            "memory/bytes/inline",
            library.join("inline"),
            "inline_bytes.truss",
        ),
    ] {
        let release = client.join(format!("packages/truss/{slug}/1.0.0"));
        fs::create_dir_all(&release).unwrap();
        for file in ["package.truss", declaration, "package.proof"] {
            fs::copy(source.join(file), release.join(file)).unwrap();
        }
    }
    let imported = client.join("packages/truss/memory/bytes/1.0.0/package.proof");
    fs::write(
        client.join("package.truss"),
        r#"package "byte-lemma-consumer" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function use_lemma(source: &Slice<UInt8>, key: UInt8, witness: UInt64)
    -> UInt8 imports B = Bytes effects { read(source) }
    requires B.byte_absent(source, key)
    requires witness < source.len
    ensures source[witness] != key
    terminates
{
    proof { apply B.absent_byte_at(source, key, witness) }
    0
}
function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
    let second = fixture.0.join("second");
    for release in ["memory/bytes", "memory/bytes/inline"] {
        let relative = format!("packages/truss/{release}/1.0.0");
        let destination = second.join(&relative);
        fs::create_dir_all(&destination).unwrap();
        for entry in fs::read_dir(client.join(relative)).unwrap() {
            let entry = entry.unwrap();
            fs::copy(entry.path(), destination.join(entry.file_name())).unwrap();
        }
    }
    for file in ["package.truss", "main.truss"] {
        fs::copy(client.join(file), second.join(file)).unwrap();
    }
    succeed(command(bootstrap, &second, &["lock"]));
    for compiler in compilers {
        let batch = ["batch", "check", "--package-work-stats", "client", "second"];
        let report = command(compiler, &fixture.0, &batch);
        assert!(report.status.success(), "{report:?}");
        let report = String::from_utf8_lossy(&report.stderr);
        assert!(
            report.contains("contract-proof-work replayed=1 reused=0 client")
                && report.contains("contract-proof-work replayed=0 reused=1 second"),
            "{report}"
        );
    }
    let mut corrupt = evidence.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(
        second.join("packages/truss/memory/bytes/1.0.0/package.proof"),
        corrupt,
    )
    .unwrap();
    succeed(command(bootstrap, &second, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(
                compiler,
                &fixture.0,
                &["batch", "check", "client", "second"],
            ),
            &["package.proof"],
        );
    }

    // A source-only lemma with the same member name still needs verification.
    for (name, declarations) in [
        (
            "other",
            "contract Other { function identity() -> UInt8 model lemma absent_byte_at() { ensures false proof { assert false } } }",
        ),
        (
            "inline-other",
            "implementation InlineOther of Other { function identity() -> UInt8 { 0 } }",
        ),
    ] {
        let directory = client.join(format!("packages/example/{name}/1.0.0"));
        fs::create_dir_all(&directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            format!("package \"example/{name}\" {{}}"),
        )
        .unwrap();
        fs::write(directory.join("other.truss"), declarations).unwrap();
    }
    let manifest = client.join("package.truss");
    let original = fs::read_to_string(&manifest).unwrap();
    fs::write(
        &manifest,
        original.replace(
            "\n}",
            r#"
    requires Other from "example/other" version "1.0.0"
    bind Other to provider "example/inline-other" version "1.0.0"
}"#,
        ),
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &client, &["check"]),
            &["assert", "proof", "postcondition"],
        );
    }
    fs::write(manifest, original).unwrap();

    fs::write(&imported, TEXT_PROOF_HEADER).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }

    let body = author.join("bytes.truss");
    let source = fs::read_to_string(&body).unwrap();
    for (present, replacement) in [
        (
            "requires witness < source.len",
            "requires witness <= source.len",
        ),
        (
            "source[index] != key, witness)",
            "source[index] != key, witness + 1)",
        ),
        (
            "ensures source[witness] != key",
            "ensures source[witness] == key",
        ),
    ] {
        let variant = source.replacen(present, replacement, 1);
        assert_ne!(variant, source);
        fs::write(&body, variant).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_replay_a_complete_provider_helper_graph() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let requirement = r#"    requires Select from "example/select" version "1.0.0"
"#;
    for root in [&author, &client] {
        let contract = root.join("packages/example/select/1.0.0");
        fs::create_dir_all(&contract).unwrap();
        fs::write(
            contract.join("package.truss"),
            "package \"example/select\" {}\n",
        )
        .unwrap();
        fs::write(
            contract.join("select.truss"),
            "contract Select { function choose(value: UInt8) -> UInt8 }\n",
        )
        .unwrap();
    }
    let manifest = format!("package \"example/select-inline\" {{\n{requirement}}}\n");
    fs::write(author.join("package.truss"), &manifest).unwrap();
    let source = r#"implementation InlineSelect of Select {
    function choose(value: UInt8) -> UInt8 { decide(value) }
    private function decide(value: UInt8) -> UInt8 { if value > 0 { zero() } else { 1 } }
    private function zero() -> UInt8 { 0 }
    private function zz_unused() -> UInt8 { 1 }
}

"#;
    let body = author.join("inline.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let canonical = fs::read(&proof).unwrap();
    assert_eq!(proof_inventory(&canonical), (4, 0));
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), canonical);
    succeed(command(bootstrap, &author, &["proof", "check"]));

    let provider = client.join("packages/example/select-inline/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    fs::write(provider.join("package.truss"), manifest).unwrap();
    fs::write(provider.join("inline.truss"), source).unwrap();
    let imported = provider.join("package.proof");
    fs::write(&imported, &canonical).unwrap();
    fs::write(client.join("package.truss"), format!("package \"use-select\" {{\n{requirement}    bind Select to provider \"example/select-inline\" version \"1.0.0\"\n}}\n")).unwrap();
    fs::write(
        client.join("main.truss"),
        "function main() -> UInt8 imports S = Select { S.choose(1) }\n",
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    // Exercise an authoring graph that contains a published provider and a
    // source dependency whose certificate exists only in local proof work.
    for (package, code) in [
        (
            "step",
            "contract Step { function next(value: UInt8) -> UInt8 requires value < 255 ensures result > value terminates }",
        ),
        (
            "inline-step",
            "implementation InlineStep of Step { function next(value: UInt8) -> UInt8 { value + 1 } }",
        ),
    ] {
        let root = client.join("packages/example").join(package).join("1.0.0");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("package.truss"),
            format!("package \"example/{package}\" {{}}\n"),
        )
        .unwrap();
        fs::write(root.join("step.truss"), code).unwrap();
    }
    let manifest = client.join("package.truss");
    let mixed = format!(
        "{}\n    requires Step from \"example/step\" version \"1.0.0\"\n    bind Step to provider \"example/inline-step\" version \"1.0.0\"\n}}\n",
        fs::read_to_string(&manifest)
            .unwrap()
            .trim_end()
            .strip_suffix('}')
            .unwrap()
    );
    fs::write(manifest, mixed).unwrap();
    fs::write(
        client.join("main.truss"),
        "function main() -> UInt8 imports S = Select, Local = Step {\n    if Local.next(1) == 2 { S.choose(1) } else { 1 }\n}\n",
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    succeed(command(bootstrap, &client, &["check"]));
    let checked = command(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&checked.stderr);
    assert!(
        stats.contains("example/select-inline@1.0.0:Select replayed=0 searched=0"),
        "{stats}"
    );
    assert!(
        stats.lines().any(
            |line| line.contains("example/inline-step@1.0.0:Step replayed=")
                && line.ends_with(" searched=0")
                && !line.contains("replayed=0 ")
        ),
        "{stats}"
    );
    succeed(checked);

    let receipt = client.join("build/aarch64-apple-darwin/.proof-cache");
    for compiler in compilers {
        if receipt.exists() {
            fs::remove_file(&receipt).unwrap();
        }
        succeed(command(compiler, &client, &["build"]));
        assert!(fs::metadata(&receipt).unwrap().len() > 16);
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["build", "--replay-only"]));
    }

    // Dropping the final unused helper leaves a canonical, incomplete envelope.
    let mut records = proof_records(&canonical);
    for kind in ["operation", "support", "support", "support"] {
        assert!(
            records
                .next()
                .unwrap()
                .starts_with(&format!("claim {kind} "))
        );
    }
    let incomplete = proof_from_records(proof_records(&canonical).take(3));
    fs::write(&imported, incomplete).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }

    let cycle = source.replace("zero() -> UInt8 { 0 }", "zero() -> UInt8 { decide(1) }");
    assert_ne!(cycle, source);
    fs::write(body, cycle).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), canonical);
    }
}

#[test]
fn both_compilers_apply_checked_affine_helper_contracts() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/step/1.0.0");
    let client = fixture.0.join("client");
    let requirement = "    requires Step from \"example/step\" version \"1.0.0\"\n";
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/step\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("step.truss"),
        r#"contract Step {
    function advance(value: UInt8, limit: UInt8) -> UInt8
        requires to_natural(value) + 1 < limit
        ensures result == to_natural(old(value)) + 2
        terminates
}"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        format!("package \"example/step-inline\" {{\n{requirement}}}"),
    )
    .unwrap();
    let source = r#"implementation InlineStep of Step {
    function advance(value: UInt8, limit: UInt8) -> UInt8 {
        let next = increment(value, limit)
        increment(next, limit)
    }
    private function increment(input: UInt8, bound: UInt8) -> UInt8
        requires input < bound
        ensures result == to_natural(old(input)) + 1 and result <= bound
        terminates
    {
        input + 1
    }
}"#;
    let body = author.join("inline.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let canonical = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&canonical), 2);
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), canonical);
    succeed(command(bootstrap, &author, &["proof", "check"]));

    let imported_contract = client.join("packages/example/step/1.0.0");
    let imported_provider = client.join("packages/example/step-inline/1.0.0");
    fs::create_dir_all(&imported_contract).unwrap();
    fs::create_dir_all(&imported_provider).unwrap();
    for file in ["package.truss", "step.truss"] {
        fs::copy(contract.join(file), imported_contract.join(file)).unwrap();
    }
    for file in ["package.truss", "inline.truss", "package.proof"] {
        fs::copy(author.join(file), imported_provider.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        format!("package \"use-step\" {{\n{requirement}    bind Step to provider \"example/step-inline\" version \"1.0.0\"\n}}"),
    ).unwrap();
    fs::write(
        client.join("main.truss"),
        "function main() -> UInt8 imports S = Step { if S.advance(5, 10) == 7 { 0 } else { 1 } }\n",
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    let checked = command(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&checked.stderr);
    assert!(
        stats.contains("package-proof example/step-inline@1.0.0:Step replayed")
            && stats.contains("example/step-inline@1.0.0:Step replayed=0 searched=0"),
        "{stats}"
    );
    succeed(checked);
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
    succeed(command(&self_hosted, &client, &["build"]));
    let snapshot = fs::read(client.join("build/aarch64-apple-darwin/.proof-snapshot")).unwrap();
    assert_eq!(&snapshot[..8], b"TRUSSP07");
    assert_eq!(snapshot.len(), 104);

    for invalid in [
        source.replace("increment(next, limit)", "increment(next, next)"),
        source.replace(
            "result == to_natural(old(input)) + 1 and result <= bound",
            "result <= bound",
        ),
        source.replace("input + 1\n", "input\n"),
    ] {
        assert_ne!(invalid, source);
        fs::write(&body, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), canonical);
        }
    }
}

#[test]
fn both_compilers_publish_affine_control_flow_for_byte_transfer() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/io/byte-transfer");
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let dependency = "packages/truss/io/byte-transfer/1.0.0";
    for root in [&author, &client] {
        let contract = root.join(dependency);
        fs::create_dir_all(&contract).unwrap();
        for name in ["package.truss", "byte_transfer.truss", "package.proof"] {
            fs::copy(library.join(name), contract.join(name)).unwrap();
        }
    }
    let release = library.join("inline");
    let manifest = r#"package "truss/io/byte-transfer/inline" {
    requires ByteTransfer from "truss/io/byte-transfer" version "1.0.0"
}
"#;
    fs::write(author.join("package.truss"), manifest).unwrap();
    let filename = "inline_byte_transfer.truss";
    let source = fs::read_to_string(release.join(filename)).unwrap();
    let body = author.join(filename);
    fs::write(&body, &source).unwrap();
    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    let published = fs::read(release.join("package.proof")).unwrap();
    for (producer, consumer) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(command(producer, &author, &["proof", "update"]));
        succeed(command(consumer, &author, &["proof", "check"]));
        let bytes = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&bytes), proof_inventory(&published));
        fs::remove_file(&proof).unwrap();
    }

    fs::write(&proof, &published).unwrap();
    for invalid in [
        source.replace("or count > end - first", ""),
        source.replace("{ return first }", "{ return count }"),
    ] {
        assert_ne!(invalid, source);
        fs::write(&body, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }

    let provider = client.join("packages/truss/io/byte-transfer/inline/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    fs::write(provider.join("package.truss"), manifest).unwrap();
    fs::write(provider.join(filename), source).unwrap();
    let imported = provider.join("package.proof");
    fs::write(&imported, &published).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "byte-consumer" {
    requires ByteTransfer from "truss/io/byte-transfer" version "1.0.0"
    bind ByteTransfer to provider "truss/io/byte-transfer/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports B = ByteTransfer {
    let first = 18446744073709551611
    let end = 18446744073709551615
    let advance = B.acknowledge_prefix(first, end, 3, true)
    let overrun = B.acknowledge_prefix(first, end, 5, true)
    let stopped = B.acknowledge_prefix(first, end, 2, false)
    if advance == 18446744073709551614 and overrun == first and stopped == first { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    // Another valid affine block still fails replay for this judgment.
    let other = fs::read(library.join("../../collections/sort/inline/package.proof")).unwrap();
    let other_witness = proof_records(&other)
        .find(|record| record.starts_with("witness affine "))
        .unwrap();
    let replacement_id = other_witness.split_whitespace().nth(2).unwrap();
    let claim = proof_records(&published).next().unwrap();
    let original_id = claim
        .lines()
        .find_map(|line| line.strip_prefix("  root "))
        .unwrap();
    let claim = claim.replace(original_id, replacement_id);
    let swapped = proof_from_records([claim.as_str(), other_witness]);
    fs::write(imported, swapped).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_replay_published_record_keys() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/record-keys");
    let author = fixture.0.join("author");
    let contract = author.join("packages/truss/collections/record-keys/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    for name in ["package.truss", "record_keys.truss", "package.proof"] {
        fs::copy(library.join(name), contract.join(name)).unwrap();
    }
    let release = library.join("packed");
    let filename = "packed_record_keys.truss";
    for name in ["package.truss", "package.lock", "package.proof", filename] {
        fs::copy(release.join(name), author.join(name)).unwrap();
    }
    let command = |compiler: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(arguments),
        )
    };
    let proof = author.join("package.proof");
    let published = fs::read(&proof).unwrap();
    for compiler in compilers {
        succeed(command(compiler, &["proof", "check"]));
        fs::remove_file(&proof).unwrap();
        succeed(command(compiler, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    let body = author.join(filename);
    let source = fs::read_to_string(&body).unwrap();
    for (invalid, diagnostic) in [
        (
            source.replace(
                "4294967296 + UInt64(key.code)",
                "4294967296 + UInt64(key.domain)",
            ),
            "package.proof",
        ),
        (
            source.replace("identity(key)", "hash(key)"),
            "checked recursion measure",
        ),
    ] {
        assert_ne!(invalid, source);
        fs::write(&body, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &["proof", "update"]), &[diagnostic]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_published_inline_vec() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/vec");
    let release = library.join("inline");
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let dependency = "packages/truss/collections/vec/1.0.0";
    for root in [&author, &client] {
        let contract = root.join(dependency);
        fs::create_dir_all(&contract).unwrap();
        for name in ["package.truss", "vec.truss", "package.proof"] {
            fs::copy(library.join(name), contract.join(name)).unwrap();
        }
    }
    let provider = client.join("packages/truss/collections/vec/inline/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    for name in ["package.truss", "package.proof", "inline_vec.truss"] {
        for root in [&author, &provider] {
            fs::copy(release.join(name), root.join(name)).unwrap();
        }
    }
    fs::copy(release.join("package.lock"), author.join("package.lock")).unwrap();
    for name in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(
            library.join("tests/grow-push").join(name),
            client.join(name),
        )
        .unwrap();
    }

    let command = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(arguments),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, &author, &["proof", "check"]));
        succeed(command(compiler, &client, &["build"]));
        succeed(command(compiler, &client, &["run"]));
        succeed(command(compiler, &client, &["check", "--replay-only"]));
    }
    let stats = command(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(stats.status.success());
    let stats = String::from_utf8(stats.stderr).unwrap();
    assert!(
        stats.contains("package-proof truss/collections/vec/inline@1.0.0:Vec replayed"),
        "{stats}"
    );
    assert!(
        stats.contains("provider truss/collections/vec/inline@1.0.0:Vec replayed=0 searched=0"),
        "{stats}"
    );

    // The failure arm cannot refer to an element after transferring it,
    // even when the contract makes the arm unreachable.
    let body = author.join("inline_vec.truss");
    let source = fs::read_to_string(&body).unwrap();
    let invalid = source.replace(
        "original: ready, incoming: value, reason: SizeOverflow",
        "original: ready, incoming: incoming, reason: SizeOverflow",
    );
    assert_ne!(invalid, source);
    fs::write(body, invalid).unwrap();
    let proof = author.join("package.proof");
    let original = fs::read(&proof).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), original);
    }
}

#[test]
fn both_compilers_replay_exact_provider_through_repeated_bindings() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    let choice = "requires Choice from \"example/choice\" version \"1.0.0\"";
    let relay = "requires Relay from \"example/relay\" version \"1.0.0\"";
    let standard = "bind Choice to provider \"example/inline-choice\" version \"1.0.0\"";
    let other = "bind Choice to provider \"example/other-choice\" version \"1.0.0\"";
    let make = |coord: &str, edges: &str, source: &str| {
        let dir = fixture.0.join(coord);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("package.truss"),
            format!("package \"{coord}\" {{\n{edges}\n}}\n"),
        )
        .unwrap();
        fs::write(dir.join("source.truss"), source).unwrap();
        dir
    };
    let install = |source: &Path, dest: &Path, coord: &str| {
        let dir = dest.join("packages").join(coord).join("1.0.0");
        fs::create_dir_all(&dir).unwrap();
        for file in [
            "package.truss",
            "source.truss",
            "package.lock",
            "package.proof",
        ] {
            fs::copy(source.join(file), dir.join(file)).unwrap();
        }
        dir
    };
    let publish = |dir: &Path| {
        succeed(command(bootstrap, dir, &["lock"]));
        succeed(command(bootstrap, dir, &["proof", "update"]));
    };
    let signature = r#"function choose(value: UInt8) -> UInt8
        requires value < 10
        ensures result <= 11
        terminates"#;
    let interface = make(
        "example/choice",
        "",
        &format!("contract Choice {{ {signature} }}"),
    );
    let relay_interface = make(
        "example/relay",
        "",
        &format!("contract Relay {{ {signature} }}"),
    );
    publish(&interface);
    publish(&relay_interface);
    let implement = |coord: &str, name: &str, increment: u8| {
        let body = format!(
            "implementation {name} of Choice {{\n\
             function choose(value: UInt8) -> UInt8 {{\n\
             if value == 0 {{ return {increment} }}\n\
             value + {increment}\n}}\n}}\n"
        );
        let dir = make(coord, choice, &body);
        install(&interface, &dir, "example/choice");
        publish(&dir);
        dir
    };
    let inline = implement("example/inline-choice", "InlineChoice", 1);
    let alternate = implement("example/other-choice", "OtherChoice", 2);
    let middle = make(
        "example/inline-relay",
        &format!("{relay}\n{choice}\n{standard}"),
        "implementation InlineRelay of Relay {\n\
         function choose(value: UInt8) -> UInt8 imports C = Choice { C.choose(value) }\n}\n",
    );
    install(&interface, &middle, "example/choice");
    install(&relay_interface, &middle, "example/relay");
    install(&inline, &middle, "example/inline-choice");
    publish(&middle);

    let run = |binding: &str, expected: u8| {
        let coord = format!("caller-{expected}");
        let client = make(
            &coord,
            &format!(
                "{relay}\n{choice}\n{binding}\n\
                 bind Relay to provider \"example/inline-relay\" version \"1.0.0\""
            ),
            &format!(
                "function main() -> UInt8 imports C = Choice, R = Relay {{\n\
                 if C.choose(0) != {expected} {{ return 1 }}\n\
                 if R.choose(0) != 1 {{ return 2 }}\n0\n}}\n"
            ),
        );
        install(&interface, &client, "example/choice");
        install(&relay_interface, &client, "example/relay");
        let selected = install(&inline, &client, "example/inline-choice");
        if binding == other {
            install(&alternate, &client, "example/other-choice");
        }
        install(&middle, &client, "example/inline-relay");
        succeed(command(bootstrap, &client, &["lock"]));
        for compiler in compilers {
            succeed(command(compiler, &client, &["run"]));
        }
        (client, selected.join("package.proof"))
    };
    let (client, inline_proof) = run(standard, 1);
    let (different, _) = run(other, 2);
    let replacement = different.join("packages/example/other-choice/1.0.0/package.proof");
    fs::copy(&inline_proof, replacement).unwrap();
    succeed(command(bootstrap, &different, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &different, &["check"]),
            &["package.proof"],
        );
    }
    let mut corrupt = fs::read(&inline_proof).unwrap();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(inline_proof, corrupt).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_replay_initialized_suffixes_across_writes() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/test/initialized/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/initialized\" {}\n",
    )
    .unwrap();
    let contract = r#"contract Initialized {
    function fill(output: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> ()
        effects { read(output), write(output), read(source) }
        requires output.len == 16 and source.len <= 8
        requires forall(index, output.len, output[index] == 0)
        ensures same_bytes(output, 0, source, 0, source.len)
            and output[source.len] == 128
            and forall(index, 12 - source.len - 1, output[source.len + 1 + index] == 0)
        terminates
    function local(source: &Slice<UInt8>) -> UInt8
        effects { read(source) }
        requires source.len <= 8
        ensures result == 0
        terminates
}
"#;
    fs::write(interface.join("initialized.truss"), contract).unwrap();
    let manifest = r#"package "test/inline-initialized" {
    requires Initialized from "test/initialized" version "1.0.0"
}
"#;
    fs::write(author.join("package.truss"), manifest).unwrap();
    let implementation = r#"implementation InlineInitialized of Initialized {
    function fill(output: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> () {
        let mutable at: UInt64 = 0
        while at < source.len
            invariant at <= source.len
            invariant same_bytes(output, 0, source, 0, at)
            invariant forall(index, output.len - at, output[at + index] == 0)
            decreases source.len - at
        {
            output[at] = source[at]
            at = at + 1
        }
        output[source.len] = 128
        proof {
            assert forall(index, 12 - source.len - 1, output[source.len + 1 + index] == 0)
        }
        trailer(&mutable output[12..16])
    }

    private function trailer(bytes: &mutable Slice<UInt8>) -> ()
        effects { write(bytes) }
        requires bytes.len == 4
        terminates
    { bytes[0] = 255 }

    function local(source: &Slice<UInt8>) -> UInt8 {
        let mutable output: [UInt8; 16] = [0; 16]
        fill(&mutable output, source)
        0
    }
}
"#;
    let source = author.join("inline_initialized.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof_path = author.join("package.proof");
    let mut canonical = None;
    for writer in compilers {
        succeed(command(writer, &author, &["lock"]));
        succeed(command(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&proof_path).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        assert_eq!(proof_claim_count(&evidence), 3);
        if let Some(expected) = &canonical {
            assert_eq!(&evidence, expected);
        }
        canonical = Some(evidence);
        fs::remove_file(&proof_path).unwrap();
    }
    let evidence = canonical.unwrap();
    fs::write(&proof_path, &evidence).unwrap();

    let client = fixture.0.join("client");
    for (package, from, name) in [
        ("initialized", &interface, "initialized.truss"),
        ("inline-initialized", &author, "inline_initialized.truss"),
    ] {
        let target = client.join("packages/test").join(package).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [name, "package.truss", "package.lock", "package.proof"] {
            fs::copy(from.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/app" {
    requires Initialized from "test/initialized" version "1.0.0"
    bind Initialized to provider "test/inline-initialized" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports I = Initialized {
    let message = "abc"
    let mutable result: [UInt8; 16] = [0; 16]
    I.fill(&mutable result, &message)
    if result[0] != 'a' or result[2] != 'c' or result[3] != 128 { return 1 }
    if result[4] != 0 or result[11] != 0 or result[12] != 255 { return 2 }
    I.local(&message)
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for reader in compilers {
        succeed(command(reader, &client, &["run"]));
    }
    for (before, after, operation) in [
        (
            "output[at] = source[at]",
            "output[at + 1] = source[at]",
            "fill",
        ),
        ("output[12..16]", "output[11..15]", "fill"),
        ("[0; 16]", "[1; 16]", "local"),
    ] {
        assert!(implementation.contains(before));
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for writer in compilers {
            assert_rejected(
                &command(writer, &author, &["proof", "update"]),
                &["package.proof", operation],
            );
            assert_eq!(fs::read(&proof_path).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_replay_published_byte_map() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let release =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/byte-map/linear");
    let author = fixture.0.join("byte-map-author");
    fs::create_dir(&author).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "linear_byte_map.truss",
    ] {
        fs::copy(release.join(file), author.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&author);
    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    let proof = author.join("package.proof");
    let evidence = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&evidence), 18);
    for compiler in compilers {
        succeed(command(compiler, "check"));
    }
    for writer in compilers {
        fs::remove_file(&proof).unwrap();
        succeed(command(writer, "update"));
        for checker in compilers {
            succeed(command(checker, "check"));
        }
    }
    fs::write(&proof, &evidence).unwrap();
    let body = author.join("linear_byte_map.truss");
    let source = fs::read_to_string(&body).unwrap();
    let before = "let bytes = ready.arena";
    assert_eq!(source.matches(before).count(), 1);
    let changed =
        "let mutable bytes = ready.arena\n        if bytes.len > 0 { bytes[0] = UInt8(0) }";
    fs::write(&body, source.replace(before, changed)).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, "update"), &["put"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
}

#[test]
fn both_compilers_replay_opaque_storage_lookup() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("opaque-storage-lookup");
    let contract = author.join("packages/example/owning-map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/owning-map\" {}\n",
    )
    .unwrap();
    fs::write(author.join("package.truss"),
        "package \"example/linear-owning-map\" { requires OwningMap from \"example/owning-map\" version \"1.0.0\" }\n",
    ).unwrap();
    let interface = include_str!("../../../library/collections/owning-map/owning_map.truss");
    let (_, declarations) = interface.split_once("contract OwningMap {").unwrap();
    let (models, _) = declarations
        .split_once("    model predicate under_limit")
        .unwrap();
    let (_, model_lemmas) = declarations
        .split_once("    model lemma empty_is_missing")
        .unwrap();
    let (empty_lemma, _) = model_lemmas
        .split_once("    model lemma excludes_binding")
        .unwrap();
    let (_, functions) = declarations.split_once("    function empty(").unwrap();
    let (functions, _) = functions.split_once("    function put(").unwrap();
    let (_, close_signature) = declarations.split_once("    function close(").unwrap();
    fs::write(contract.join("contract.truss"), format!(
        "contract OwningMap {{{models}    model lemma empty_is_missing{empty_lemma}    function empty({functions}    function close({close_signature}"
    )).unwrap();
    let provider =
        include_str!("../../../library/collections/owning-map/linear/linear_owning_map.truss");
    let (definitions, _) = provider
        .split_once("    model predicate under_limit")
        .unwrap();
    let (_, model_lemmas) = provider
        .split_once("    model lemma empty_is_missing")
        .unwrap();
    let (empty_lemma, _) = model_lemmas
        .split_once("    model lemma excludes_binding")
        .unwrap();
    let (_, routines) = provider.split_once("    function empty(").unwrap();
    let (routines, _) = routines
        .split_once("    private function prepend(")
        .unwrap();
    let (_, close) = provider.split_once("    function close(").unwrap();
    let source = format!(
        "{definitions}    model lemma empty_is_missing{empty_lemma}    function empty({routines}    function close({close}"
    );
    let body = author.join("provider.truss");
    fs::write(&body, &source).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    let consumer = fixture.0.join("consumer");
    let store = consumer.join("packages/example");
    let imported_contract = store.join("owning-map/1.0.0");
    let imported_provider = store.join("linear-owning-map/1.0.0");
    fs::create_dir_all(&imported_contract).unwrap();
    fs::create_dir_all(&imported_provider).unwrap();
    for name in [
        "contract.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(contract.join(name), imported_contract.join(name)).unwrap();
    }
    for name in ["provider.truss", "package.truss", "package.lock"] {
        fs::copy(author.join(name), imported_provider.join(name)).unwrap();
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/consumer" {
    requires OwningMap from "example/owning-map" version "1.0.0"
    bind OwningMap to provider "example/linear-owning-map" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports M = OwningMap effects { host_io } {
    match M.empty() {
        Success(table) => {
            let key: UInt64 = 9
            proof {
                apply M.empty_is_missing(table, key)
                assert M.missing(table, key)
            }
            let answer = M.lookup(&table, key)
            M.close(table)
            match answer { Some(_) => 1, None => 0 }
        },
        Error(_) => 2,
    }
}
"#,
    )
    .unwrap();
    let consumer_proof = imported_provider.join("package.proof");
    let image = fixture.0.join("consumer-image");
    let mut authored = Vec::new();
    for writer in compilers {
        if proof.is_file() {
            fs::remove_file(&proof).unwrap();
        }
        succeed(run(writer, &author, &["proof", "update"]));
        authored.push(fs::read(&proof).unwrap());
        fs::copy(&proof, &consumer_proof).unwrap();
        succeed(run(bootstrap, &consumer, &["lock"]));
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
            succeed(run(reader, &author, &["check", "--replay-only"]));
            succeed(run(
                reader,
                &consumer,
                &["build", "--replay-only", "-o", image.to_str().unwrap()],
            ));
            succeed(bounded_output(&mut Command::new(&image)));
        }
    }
    assert_eq!(authored[0], authored[1]);
    let evidence = &authored[0];

    // This fixture emits one lemma root. Remove the complete lemma entry
    // and its block, so readers receive a well-formed incomplete inventory.
    assert_eq!(proof_witness_count(evidence), 1);
    let lemma = proof_records(evidence).next().unwrap();
    assert!(
        lemma
            .lines()
            .next()
            .unwrap()
            .ends_with(".empty_is_missing {")
    );
    assert_eq!(
        lemma
            .lines()
            .filter(|line| line.starts_with("  root "))
            .count(),
        1
    );
    let omitted = proof_from_records(proof_records(evidence).skip(1).filter(|record| {
        if !record.starts_with("claim ") {
            return false;
        }
        assert!(!record.lines().any(|line| line.starts_with("  root ")));
        true
    }));
    let mut corrupt = evidence.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    for rejected in [omitted.into_bytes(), corrupt] {
        fs::write(&proof, &rejected).unwrap();
        fs::write(&consumer_proof, &rejected).unwrap();
        succeed(run(bootstrap, &consumer, &["lock"]));
        for reader in compilers {
            assert_rejected(
                &run(reader, &author, &["proof", "check"]),
                &["package.proof"],
            );
            assert_rejected(
                &run(reader, &consumer, &["check", "--replay-only"]),
                &["package.proof", "evidence"],
            );
        }
    }
    fs::write(&proof, evidence).unwrap();
    for (declaration, from, to) in [
        (
            "empty_is_missing",
            "assert prove_forall(i, table.rows.len, table.rows[i].key != key, true)",
            "assert true",
        ),
        (
            "empty",
            "table.buckets, table.rows.len)",
            "table.buckets, 1)",
        ),
        ("lookup", "hit.value, hit.index)", "hit.value, 0)"),
        (
            "lookup",
            "                Some(hit.value)\n",
            "                None\n",
        ),
        ("close", "        release_storage(table.buckets)\n", ""),
        (
            "close",
            "release_storage(table.buckets)",
            "release_storage(table.rows)",
        ),
    ] {
        let mutant = source.replacen(from, to, 1);
        assert_ne!(mutant, source);
        fs::write(&body, mutant).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &[
                    declaration,
                    "owned resource",
                    "owner",
                    "moved",
                    "after a move",
                ],
            );
            assert_eq!(&fs::read(&proof).unwrap(), evidence);
        }
    }

    // The complete model is independent of the executable put and remove
    // bodies. Check all six exact declarations with the same three operations.
    let (interface_models, _) = declarations.split_once("    function empty(").unwrap();
    let (provider_models, _) = provider.split_once("    function empty(").unwrap();
    let interface = format!(
        "contract OwningMap {{{interface_models}    function empty({functions}    function close({close_signature}"
    );
    let provider =
        format!("{provider_models}    function empty({routines}    function close({close}");
    let contract_body = contract.join("contract.truss");
    fs::write(&contract_body, &interface).unwrap();
    fs::write(&body, provider).unwrap();
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));

    let mut evidence = Vec::new();
    for writer in compilers {
        fs::remove_file(&proof).unwrap();
        succeed(run(writer, &author, &["proof", "update"]));
        let published = fs::read(&proof).unwrap();
        if evidence.is_empty() {
            evidence = published;
        } else {
            assert_eq!(evidence, published);
        }
        for reader in compilers {
            let report =
                String::from_utf8(succeed(run(reader, &author, &["proof", "inspect"]))).unwrap();
            for lemma in [
                "empty_is_missing",
                "excludes_binding",
                "unique_value",
                "preserved",
                "preserved_absence",
                "kept_other",
            ] {
                assert!(
                    report.contains(&format!("LinearOwningMap.{lemma}")),
                    "{report}"
                );
            }
            succeed(run(reader, &author, &["check", "--replay-only"]));
        }
    }

    let weakened = interface.replace(
        "requires valid(table) and has(table, key, first)",
        "requires has(table, key, first)",
    );
    assert_ne!(interface, weakened);
    fs::write(&contract_body, weakened).unwrap();
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    for reader in compilers {
        assert_rejected(
            &run(reader, &author, &["proof", "update"]),
            &["unique_value"],
        );
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
}

#[test]
fn both_compilers_replay_published_owning_maps() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage = fixture.stage_one();
    let compilers = [bootstrap, stage.as_path()];
    let collections = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    let copy_release = |relative: &str, target: &Path, member: &str| {
        fs::create_dir_all(target).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", member] {
            fs::copy(collections.join(relative).join(name), target.join(name)).unwrap();
        }
    };
    for kind in ["linear", "hash"] {
        let author = fixture.0.join(kind);
        let member = format!("{kind}_owning_map.truss");
        copy_release(&format!("owning-map/{kind}"), &author, &member);
        for (relative, package, member) in [
            ("owning-map", "collections/owning-map", "owning_map.truss"),
            ("vec", "collections/vec", "vec.truss"),
            ("vec/inline", "collections/vec/inline", "inline_vec.truss"),
        ] {
            let target = author.join("packages/truss").join(package).join("1.0.0");
            copy_release(relative, &target, member);
        }
        let run = |compiler: &Path, args: &[&str]| {
            bounded_output(Command::new(compiler).current_dir(&author).args(args))
        };
        let proof = author.join("package.proof");
        let published = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(run(reader, &["check", "--replay-only"]));
        }
        for writer in compilers {
            fs::remove_file(&proof).unwrap();
            succeed(run(writer, &["proof", "update"]));
            for reader in compilers {
                succeed(run(reader, &["check", "--replay-only"]));
            }
        }
        fs::write(&proof, &published).unwrap();
        let body = author.join(&member);
        let source = fs::read_to_string(&body).unwrap();
        let mut variants = vec![(
            "remove",
            "current[found.index] = current[last]",
            "current[found.index] = current[found.index]",
        )];
        if kind == "hash" {
            variants.push((
                "put",
                "current[prior] = MapRow { key: key, value: value }",
                "current[prior] = MapRow { key: key, value: previous }",
            ));
        }
        for (declaration, before, after) in variants {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&body, source.replace(before, after)).unwrap();
            succeed(run(bootstrap, &["lock"]));
            for writer in compilers {
                assert_rejected(&run(writer, &["proof", "update"]), &[declaration]);
                assert_eq!(fs::read(&proof).unwrap(), published);
            }
        }
        if kind == "hash" {
            continue;
        }
        let original = "proof { assert chain_index(current, bucket_index, current.len) }";
        let checked = source.replace(
            original,
            r#"proof {
                        assert chain_index(current, bucket_index, current.len)
                        assert forall(h, bucket_index.len, bucket_index[h].head <= current.len)
                        assert forall(r, current.len, bucket_index[r].next <= r)
                    }"#,
        );
        assert_ne!(source, checked);
        fs::write(&body, &checked).unwrap();
        succeed(run(bootstrap, &["lock"]));
        fs::remove_file(&proof).unwrap();
        succeed(run(bootstrap, &["proof", "update"]));
        succeed(run(stage.as_path(), &["proof", "check"]));
        let evidence = fs::read(&proof).unwrap();
        let tightened = checked.replace(
            "bucket_index[h].head <= current.len",
            "bucket_index[h].head <= current.len - 1",
        );
        assert_ne!(checked, tightened);
        fs::write(&body, tightened).unwrap();
        succeed(run(bootstrap, &["lock"]));
        for writer in compilers {
            assert_rejected(&run(writer, &["proof", "update"]), &["put"]);
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_replay_bucket_chain_operations() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("chain-author");
    let contract = author.join("packages/example/lookup/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/lookup\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("lookup.truss"),
        "contract Lookup { function constant() -> UInt64 ensures result == 0 terminates }\n",
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        "package \"example/local-lookup\" { requires Lookup from \"example/lookup\" version \"1.0.0\" }\n",
    ).unwrap();
    let library =
        include_str!("../../../library/collections/owning-map/linear/linear_owning_map.truss");
    let (_, helpers) = library.split_once("    private function locate(").unwrap();
    let (helpers, _) = helpers.split_once("    function lookup(table:").unwrap();
    let (_, prepend) = library.split_once("    private function prepend(").unwrap();
    let (prepend, _) = prepend
        .split_once("    private function empty_index(")
        .unwrap();
    let (_, empty) = library
        .split_once("    private function empty_index(")
        .unwrap();
    let (empty, _) = empty.split_once("    const MAX_ROWS:").unwrap();
    let hash = include_str!("../../../library/collections/owning-map/hash/hash_owning_map.truss");
    let (_, indexed) = hash
        .split_once("    private function locate_indexed(")
        .unwrap();
    let (indexed, _) = indexed
        .split_once("    private function locate_unindexed(")
        .unwrap();
    let source = format!(
        r#"implementation LocalLookup of Lookup {{
    private record MapRow {{ key: UInt64, value: UInt64 }}
    private record MapBucket {{ head: UInt64, next: UInt64 }}
    private record MapHit {{ index: UInt64, value: UInt64 }}
    function constant() -> UInt64 {{ 0 }}
    private function extent(rows: &Slice<MapRow>, buckets: &Slice<MapBucket>) -> UInt64
        effects {{ read(rows), read(buckets) }}
        requires chain_index_or_empty(rows, buckets, rows.len)
        ensures result == rows.len
        terminates
    {{ rows.len }}
    private function forward(rows: &Slice<MapRow>, buckets: &Slice<MapBucket>) -> UInt64
        effects {{ read(rows), read(buckets) }}
        requires chain_index_or_empty(rows, buckets, rows.len)
        ensures result == rows.len
        terminates
    {{ extent(rows, buckets) }}
    private function locate({helpers}
    private function locate_indexed({indexed}
    private function prepend({prepend}
    private function empty_index({empty}
}}
"#
    );
    let body = author.join("provider.truss");
    fs::write(&body, &source).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(args),
        )
    };
    succeed(run(bootstrap, &["lock"]));
    let proof = author.join("package.proof");
    for writer in compilers {
        if proof.is_file() {
            fs::remove_file(&proof).unwrap();
        }
        succeed(run(writer, &["proof", "update"]));
        for checker in compilers {
            succeed(run(checker, &["proof", "check"]));
        }
    }
    let evidence = fs::read(&proof).unwrap();
    let changed = source.replace(
        "    { extent(rows, buckets) }",
        "    { extent(rows, buckets) + 1 }",
    );
    assert_ne!(source, changed);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["forward"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    let (before, forward) = source.split_once("    private function forward(").unwrap();
    let changed = forward.replacen(
        "requires chain_index_or_empty(rows, buckets, rows.len)",
        "requires chain_index_or_empty(rows, buckets, 0)",
        1,
    );
    assert_ne!(forward, changed);
    fs::write(
        &body,
        format!("{before}    private function forward({changed}"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["forward"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    let changed = source.replace("let next = slots[home].head", "let next = UInt64(0)");
    assert_ne!(source, changed);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["prepend"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    let changed = source.replace("while current.len != 0", "while current.len > 1");
    assert_ne!(source, changed);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["empty_index"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    let changed = source.replace(
        "slots[index] = MapBucket { head: 0, next: 0 }",
        "slots[index] = MapBucket { head: 1, next: 0 }",
    );
    assert_ne!(source, changed);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["rebuild"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    let changed = source.replace("link = buckets[index].next", "link = buckets[index].head");
    assert_ne!(source, changed);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["locate_indexed"]);
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
}

#[test]
fn both_compilers_replay_published_darwin_dns() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let release = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/network/dns/system");
    let author = fixture.0.join("author");
    compiler_package::copy_published_package(&release, &author, Some("macos"));
    compiler_package::copy_dependencies(&author);
    let proof = author.join("macos/package.proof");
    let published = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&published), 4);
    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, "check"));
    }
    let body = author.join("macos/darwin_dns.truss");
    let source = fs::read_to_string(&body).unwrap();
    for (correct, invalid, declaration) in [
        ("output[index] = 0", "output[index] = 1", "copy_name"),
        ("[UInt8; 4] = [0; 4]", "[UInt8; 5] = [0; 5]", "resolve_ipv4"),
    ] {
        assert_eq!(source.matches(correct).count(), 1);
        fs::write(&body, source.replace(correct, invalid)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, "update"), &[declaration]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_published_http_one_client() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let client = fixture.0.join("response-protocol");
    fs::create_dir_all(&client).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "main.truss",
        "corpus.truss",
    ] {
        fs::copy(
            library
                .join("network/http/client/http-one/tests/response-protocol")
                .join(name),
            client.join(name),
        )
        .unwrap();
    }
    for (coordinate, release, source) in [
        (
            "network/http/client/http-one",
            "network/http/client/http-one",
            "http_client.truss",
        ),
        (
            "network/http/client/http-one/http-one-client",
            "network/http/client/http-one/http-one-client",
            "http_one_client.truss",
        ),
        ("network/http", "network/http", "http.truss"),
        (
            "network/http/http-one",
            "network/http/http-one",
            "http_one.truss",
        ),
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let location = client.join("packages/truss").join(coordinate).join("1.0.0");
        fs::create_dir_all(&location).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(library.join(release).join(name), location.join(name)).unwrap();
        }
    }
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&client)
                .args(args),
        )
    };
    let work = run(bootstrap, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&work.stderr).into_owned();
    succeed(work);
    assert!(stats.contains(
        "package-proof truss/network/http/client/http-one/http-one-client@1.0.0:HttpClient replayed"
    ));
    assert!(stats.contains(
        "provider truss/network/http/client/http-one/http-one-client@1.0.0:HttpClient replayed=0 searched=0"
    ));
    for compiler in compilers {
        succeed(run(compiler, &["build"]));
        succeed(bounded_output(&mut Command::new(client.join(
            "build/aarch64-apple-darwin/http-client-response-protocol-test",
        ))));
    }
    let proof = client
        .join("packages/truss/network/http/client/http-one/http-one-client/1.0.0/package.proof");
    let approved = fs::read(&proof).unwrap();
    let mut corrupt = approved.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(&proof, corrupt).unwrap();
    succeed(run(bootstrap, &["lock"]));
    for compiler in compilers {
        assert_rejected(&run(compiler, &["check"]), &["package.proof"]);
    }
    fs::write(&proof, approved).unwrap();
    succeed(run(bootstrap, &["lock"]));
    fs::remove_file(&proof).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_replay_published_http_one() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let client = fixture.0.join("protocol");
    fs::create_dir_all(&client).unwrap();
    for name in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(
            library.join("network/http/tests/protocol").join(name),
            client.join(name),
        )
        .unwrap();
    }
    for (coordinate, release, source) in [
        ("network/http", "network/http", "http.truss"),
        (
            "network/http/http-one",
            "network/http/http-one",
            "http_one.truss",
        ),
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let location = client.join("packages/truss").join(coordinate).join("1.0.0");
        fs::create_dir_all(&location).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(library.join(release).join(name), location.join(name)).unwrap();
        }
    }
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&client)
                .args(args),
        )
    };
    let work = run(bootstrap, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&work.stderr).into_owned();
    succeed(work);
    assert!(stats.contains("package-proof truss/network/http/http-one@1.0.0:Http replayed"));
    assert!(
        stats.contains("provider truss/network/http/http-one@1.0.0:Http replayed=0 searched=0")
    );
    for compiler in compilers {
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/http-protocol-tests"),
        )));
    }
    let proof = client.join("packages/truss/network/http/http-one/1.0.0/package.proof");
    let approved = fs::read(&proof).unwrap();
    let mut corrupt = approved.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(&proof, corrupt).unwrap();
    succeed(run(bootstrap, &["lock"]));
    for compiler in compilers {
        assert_rejected(&run(compiler, &["check"]), &["package.proof"]);
    }
    fs::write(&proof, approved).unwrap();
    succeed(run(bootstrap, &["lock"]));
    fs::remove_file(&proof).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_replay_published_inline_json() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/encoding/json");
    let release = library.join("inline");
    let author = fixture.0.join("author");
    fs::create_dir(&author).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_json.truss",
    ] {
        fs::copy(release.join(file), author.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&author);
    let evidence = author.join("package.proof");
    let published = fs::read(&evidence).unwrap();
    assert_eq!(proof_claim_count(&published), 118);

    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, "check"));
        succeed(command(compiler, "update"));
        assert_eq!(fs::read(&evidence).unwrap(), published);
    }
    let body = author.join("inline_json.truss");
    let source = fs::read_to_string(&body).unwrap();
    let offset = source.find("function read_unescaped_ascii(").unwrap();
    let invalid_body = source[offset..].replacen("scalar: UInt32(content[offset])", "scalar: 0", 1);
    assert_ne!(&source[offset..], invalid_body);
    fs::write(body, format!("{}{invalid_body}", &source[..offset])).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, "update"), &["read_unescaped_ascii"]);
        assert_eq!(fs::read(&evidence).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_bounded_scalar_provider_evidence() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let coordinate = "packages/example/bounded-cast/1.0.0";
    // The Integer domain contains both negative signed values and unsigned
    // values above Int64's maximum. Each cast needs its own contract guard.
    let declaration = r#"contract BoundedCast {
    function word<Key: Integer>(key: Key) -> UInt64
        requires key >= 0
        ensures result == key
        terminates
    function signed<Key: Integer>(key: Key) -> Int64
        requires key <= 9223372036854775807
        ensures result == key
        terminates
}
"#;
    let implementation = r#"implementation InlineCast of BoundedCast {
    function word<T: Integer>(value: T) -> UInt64 { UInt64(value) }
    function signed<T: Integer>(value: T) -> Int64 { Int64(value) }
}
"#;
    let manifest = r#"package "example/inline-cast" {
    requires BoundedCast from "example/bounded-cast" version "1.0.0"
}
"#;
    for root in [&author, &client] {
        let dependency = root.join(coordinate);
        fs::create_dir_all(&dependency).unwrap();
        fs::write(
            dependency.join("package.truss"),
            "package \"example/bounded-cast\" {}\n",
        )
        .unwrap();
        fs::write(dependency.join("cast.truss"), declaration).unwrap();
    }
    fs::write(author.join("package.truss"), manifest).unwrap();
    let body = author.join("inline_cast.truss");
    fs::write(&body, implementation).unwrap();
    let provider = client.join("packages/example/inline-cast/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    fs::write(provider.join("package.truss"), manifest).unwrap();
    fs::write(provider.join("inline_cast.truss"), implementation).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "cast-client" {
    requires BoundedCast from "example/bounded-cast" version "1.0.0"
    bind BoundedCast to provider "example/inline-cast" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports Cast = BoundedCast {
    if Cast.word<UInt64>(18446744073709551615) != 18446744073709551615 { return 1 }
    if Cast.signed<Int64>(-9223372036854775808) != -9223372036854775808 { return 2 }
    if Cast.word<Int8>(127) != 127 or Cast.signed<UInt8>(255) != 255 { return 3 }
    0
}
"#,
    )
    .unwrap();
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    let evidence = author.join("package.proof");
    for writer in compilers {
        succeed(command(writer, &author, &["lock"]));
        succeed(command(writer, &author, &["proof", "update"]));
        let published = fs::read(&evidence).unwrap();
        assert_eq!(proof_claim_count(&published), 2);
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
            succeed(command(reader, &author, &["proof", "update"]));
            assert_eq!(fs::read(&evidence).unwrap(), published);
        }
        fs::copy(&evidence, provider.join("package.proof")).unwrap();
        fs::remove_file(&evidence).unwrap();
    }
    for compiler in compilers {
        succeed(command(compiler, &client, &["lock"]));
        succeed(command(compiler, &client, &["build"]));
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }

    let relay = fixture.0.join("relay");
    let relay_interface = relay.join("packages/example/cast-relay/1.0.0");
    let relay_contract = relay_interface.join("relay.truss");
    let relay_provider = relay.join("packages/example/inline-cast/1.0.0");
    fs::create_dir_all(&relay_interface).unwrap();
    fs::create_dir_all(&relay_provider).unwrap();
    fs::create_dir_all(relay.join(coordinate)).unwrap();
    for filename in ["package.truss", "cast.truss"] {
        fs::copy(
            client.join(coordinate).join(filename),
            relay.join(coordinate).join(filename),
        )
        .unwrap();
    }
    for filename in ["package.truss", "inline_cast.truss", "package.proof"] {
        fs::copy(provider.join(filename), relay_provider.join(filename)).unwrap();
    }
    fs::write(
        relay_interface.join("package.truss"),
        "package \"example/cast-relay\" {}\n",
    )
    .unwrap();
    let forwarding = r#"contract CastRelay {
    function signed(value: UInt64) -> Int64
        requires value < 1000
        ensures result == to_natural(value) + 1
        terminates
}
"#;
    fs::write(&relay_contract, forwarding).unwrap();
    fs::write(
        relay.join("package.truss"),
        r#"package "example/inline-cast-relay" {
    requires CastRelay from "example/cast-relay" version "1.0.0"
    requires BoundedCast from "example/bounded-cast" version "1.0.0"
    bind BoundedCast to provider "example/inline-cast" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        relay.join("inline_relay.truss"),
        r#"implementation InlineCastRelay of CastRelay {
    function signed(value: UInt64) -> Int64 imports C = BoundedCast { C.signed<UInt64>(value) + 1 }
}
"#,
    )
    .unwrap();
    let relay_proof = relay.join("package.proof");
    let mut approved_relay = None;
    for writer in compilers {
        succeed(command(writer, &relay, &["lock"]));
        succeed(command(writer, &relay, &["proof", "update"]));
        let bytes = fs::read(&relay_proof).unwrap();
        assert_eq!(proof_claim_count(&bytes), 1);
        for reader in compilers {
            succeed(command(reader, &relay, &["proof", "check"]));
            succeed(command(reader, &relay, &["check", "--replay-only"]));
        }
        approved_relay = Some(bytes);
        fs::remove_file(&relay_proof).unwrap();
    }
    let approved_relay = approved_relay.unwrap();
    fs::write(&relay_proof, &approved_relay).unwrap();
    fs::write(
        &relay_contract,
        forwarding.replace("        requires value < 1000\n", ""),
    )
    .unwrap();
    for compiler in compilers {
        succeed(command(compiler, &relay, &["lock"]));
        assert_rejected(&command(compiler, &relay, &["proof", "update"]), &["proof"]);
        assert_eq!(fs::read(&relay_proof).unwrap(), approved_relay);
    }
    fs::write(&relay_contract, forwarding).unwrap();
    let relay_dependency = relay_provider.join("package.proof");
    let mut damaged = fs::read(&relay_dependency).unwrap();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(relay_dependency, damaged).unwrap();
    succeed(command(bootstrap, &relay, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &relay, &["proof", "check"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&relay_proof).unwrap(), approved_relay);
    }

    let contract = author.join(coordinate).join("cast.truss");
    for guard in [
        "        requires key >= 0\n",
        "        requires key <= 9223372036854775807\n",
    ] {
        fs::write(&contract, declaration.replace(guard, "")).unwrap();
        for compiler in compilers {
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!evidence.exists());
        }
    }
    fs::write(&contract, declaration).unwrap();
    fs::write(
        &body,
        implementation.replace(
            "{ UInt64(value) }",
            "{ if value == 128 { return 128 } UInt64(value) }",
        ),
    )
    .unwrap();
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
    }
}

#[test]
fn both_compilers_replay_a_write_with_a_disjoint_record_input() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("record-copy");
    let contract = package.join("packages/check/record-copy/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"check/record-copy\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("record_copy.truss"),
        r#"record Row { value: UInt64, index: UInt64 }
contract RecordCopy {
    function ready() -> Bool
}
"#,
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "check/inline-copy" {
    requires RecordCopy from "check/record-copy" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = r#"implementation CopyRows of RecordCopy {
    function ready() -> Bool { true }

    private function copy_input(table: &mutable Slice<Row>, input: &Slice<Row>)
        -> () effects { read(table), write(table), read(input) }
        requires table.len > 0 and input.len > 0
        ensures table[0].index == input[0].index
        terminates
    {
        table[0] = input[0]
    }

    private function read_copied(table: &mutable Slice<Row>, input: &Slice<Row>)
        -> UInt64 effects { read(table), write(table), read(input) }
        requires table.len > 0 and input.len > 0
        ensures result == input[0].index
        terminates
    {
        copy_input(table, input)
        table[0].index
    }
}
"#;
    let body = package.join("copy_rows.truss");
    fs::write(&body, source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(at)
                .args(args),
        )
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &package, &["lock"]));
    let evidence = package.join("package.proof");
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &package, &["proof", "update"]));
        succeed(invoke(reader, &package, &["proof", "check"]));
        fs::remove_file(&evidence).unwrap();
    }

    fs::write(
        &body,
        source.replace("result == input[0].index", "result == 0"),
    )
    .unwrap();
    for (compiler, diagnostic) in [
        (compilers[0], "could not prove an affine source obligation"),
        (
            compilers[1],
            "could not derive a required package.proof witness",
        ),
    ] {
        assert_rejected(
            &invoke(compiler, &package, &["proof", "update"]),
            &[diagnostic],
        );
        assert!(!evidence.exists());
    }
}

#[test]
fn both_compilers_replay_affine_loop_safety_without_a_rank() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("scan");
    let contract = package.join("packages/check/first-zero/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"check/first-zero\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"
package "check/scan" { requires FirstZero from "check/first-zero" version "1.0.0" }
"#,
    )
    .unwrap();
    let declaration = r#"
contract FirstZero {
    function find(input: &Slice<UInt8>) -> UnsignedWord effects { read(input) }
        ensures result <= input.len
}
"#;
    let source = r#"
implementation Scan of FirstZero {
    function find(input: &Slice<UInt8>) -> UnsignedWord {
        let mutable at: UnsignedWord = 0
        while at < input.len invariant at <= input.len {
            if input[at] == 0 { return at }
            at = at + 1
        }
        at
    }
}
"#;
    let interface = contract.join("first_zero.truss");
    let body = package.join("scan.truss");
    fs::write(&interface, declaration).unwrap();
    fs::write(&body, source).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let evidence = package.join("package.proof");
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(run(writer, &["lock"]));
        succeed(run(writer, &["proof", "update"]));
        succeed(run(reader, &["proof", "check"]));
        fs::remove_file(&evidence).unwrap();
    }
    fs::write(&body, source.replace("input[at]", "input[at + 1]")).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
    }
    fs::write(&body, source).unwrap();
    fs::write(
        &interface,
        declaration.replace("result <= input.len", "result <= input.len terminates"),
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
        assert!(!evidence.exists());
    }
}

#[test]
fn both_compilers_replay_checked_readonly_subviews() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("view");
    let contract = package.join("packages/example/read-window/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/read-window\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("read_window.truss"), r#"
contract ReadWindow {
    function point(input: &Slice<UInt8>, index: UnsignedWord) -> UInt8 effects { read(input) }
        requires index < input.len
        ensures result == input[index]
        terminates
    function shift_word(input: &Slice<UInt16>, count: UnsignedWord) -> UInt16 effects { read(input) }
        requires input.len > 0 and count < 16
        ensures result <= 65535
        terminates
    function observed_pair(input: &Slice<UInt8>, offset: UnsignedWord) -> Bool effects { read(input) }
        requires offset <= input.len and 2 <= input.len - offset
        ensures if result { forall(index, 2, input[offset + index] >= 128) } else { true }
        terminates
}
"#).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"
package "example/inline-read-window" {
    requires ReadWindow from "example/read-window" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = r#"
implementation InlineReadWindow of ReadWindow {
    private function front(input: &Slice<UInt8>) -> UInt8 effects { read(input) }
        requires input.len > 0
        ensures result == input[0]
        terminates
    { input[0] }
    function point(input: &Slice<UInt8>, index: UnsignedWord) -> UInt8 {
        front(&input[index..input.len])
    }
    function shift_word(input: &Slice<UInt16>, count: UnsignedWord) -> UInt16 {
        bitwise_or(shift_left(input[0], count), 15)
    }
    function observed_pair(input: &Slice<UInt8>, offset: UnsignedWord) -> Bool {
        if input[offset] < 194 { return false }
        input[offset + 1] >= 128
    }
}
"#;
    let body = package.join("inline_read_window.truss");
    fs::write(&body, source).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let evidence = package.join("package.proof");
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(run(writer, &["lock"]));
        succeed(run(writer, &["proof", "update"]));
        succeed(run(reader, &["proof", "check"]));
        fs::remove_file(&evidence).unwrap();
    }
    for (present, invalid) in [
        ("index..input.len", "0..input.len"),
        ("index..input.len", "index..index"),
        (
            "shift_left(input[0], count)",
            "shift_left(input[0], count + 1)",
        ),
        ("input[offset + 1] >= 128", "input[offset] >= 128"),
    ] {
        fs::write(&body, source.replace(present, invalid)).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &["lock"]));
            let rejected = run(compiler, &["proof", "update"]);
            assert_rejected(&rejected, &["package.proof"]);
            if compiler == self_hosted.as_path() {
                let declaration = match present {
                    "index..input.len" => "point",
                    "input[offset + 1] >= 128" => "observed_pair",
                    _ => "shift_word",
                };
                let failure = String::from_utf8_lossy(&rejected.stderr);
                assert!(
                    failure.contains("inline_read_window.truss:") && failure.contains(declaration),
                    "{failure}"
                );
            }
            assert!(!evidence.exists());
        }
    }
}

#[test]
fn both_compilers_replay_checked_unsigned_division() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };

    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/word-map");
    let shipped = fixture.0.join("word-map");
    let dependency = shipped.join("packages/truss/collections/word-map/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "word_map.truss",
    ] {
        fs::copy(library.join(name), dependency.join(name)).unwrap();
    }
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_word_map.truss",
    ] {
        fs::copy(library.join("inline").join(name), shipped.join(name)).unwrap();
    }
    for compiler in compilers {
        succeed(command(compiler, &shipped, &["proof", "check"]));
    }

    // A dynamic remainder needs a positive divisor and a sound narrowing
    // range. A one-sided bound cannot replace the paired equality at radix 10.
    let declaration = r#"contract Division {
    function rem(n: UInt64, divisor: UInt64) -> UInt8
        requires divisor > 0 and divisor <= 256
        ensures result < divisor and result <= n
        terminates
    function quo(n: UInt32, divisor: UInt32) -> UInt32
        requires divisor > 0
        ensures result <= n
        terminates
    function decimal(n: UInt64, divisor: UInt64) -> UInt64
        requires divisor == 10
        ensures result <= 1844674407370955161
        terminates
}
"#;
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/division/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/division\" {}\n",
    )
    .unwrap();
    let clauses = contract.join("division.truss");
    fs::write(&clauses, declaration).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-division" {
    requires Division from "example/division" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("inline_division.truss"),
        r#"implementation InlineDivision of Division {
    function rem(n: UInt64, d: UInt64) -> UInt8 { UInt8(n modulo d) }
    function quo(n: UInt32, d: UInt32) -> UInt32 { n / d }
    function decimal(n: UInt64, d: UInt64) -> UInt64 { n / d }
}
"#,
    )
    .unwrap();
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(command(writer, &author, &["lock"]));
        succeed(command(writer, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&bytes), 3);
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
            succeed(command(reader, &author, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
        fs::remove_file(&proof).unwrap();
    }
    for (before, after) in [
        (
            "divisor > 0 and divisor <= 256",
            "divisor >= 0 and divisor <= 256",
        ),
        ("divisor <= 256", "divisor <= 257"),
        (
            "result < divisor and result <= n",
            "result < divisor and result < n",
        ),
        ("divisor == 10", "divisor > 0 and divisor <= 10"),
    ] {
        fs::write(&clauses, declaration.replace(before, after)).unwrap();
        for compiler in compilers {
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!proof.exists());
        }
    }
}

#[test]
fn both_compilers_replay_branching_requirements() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage = fixture.stage_one();
    let compilers = [bootstrap, stage.as_path()];
    let author = &fixture.0;
    let contract = author.join("packages/test/frontier/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/frontier\" {}\n",
    )
    .unwrap();
    let parameters =
        "a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, h: UInt8";
    let requirement = ('a'..='h')
        .map(|name| format!("({name} < 10 or {name} > 20)"))
        .collect::<Vec<_>>()
        .join(" and ");
    fs::write(
        contract.join("frontier.truss"),
        format!("contract Frontier {{\n    function check({parameters}) -> ()\n        requires {requirement}\n        ensures true\n        terminates\n}}\n"),
    ).unwrap();
    fs::write(
        author.join("package.truss"),
        "package \"test/inline-frontier\" { requires Frontier from \"test/frontier\" version \"1.0.0\" }\n",
    ).unwrap();
    fs::write(
        author.join("inline_frontier.truss"),
        format!("implementation InlineFrontier of Frontier {{ function check({parameters}) -> () {{}} }}\n"),
    ).unwrap();
    let command = |compiler: &Path, cwd: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(cwd)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, author, &["lock"]));
    for writer in compilers {
        succeed(command(writer, author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, author, &["proof", "check"]));
        }
        fs::remove_file(author.join("package.proof")).unwrap();
    }
}

#[test]
fn both_compilers_replay_nominal_tags_inside_tagged_payloads() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage = fixture.stage_one();
    let compilers = [bootstrap, stage.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let coordinate = "packages/example/history/1.0.0";
    let contract = author.join(coordinate);
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/history\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("history.truss"),
        r#"enum Marker { Early, Complete, Rejected }
record Terminal { kind: Marker, value: UInt8 }
record History { terminal: Terminal, index: UInt8 }
enum Outcome { Accepted(History, UInt8), Deferred(History, Bool) }

contract CheckHistory {
    function sample(ok: Bool, value: UInt8) -> UInt8
        requires value <= 250
        ensures result <= 251
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        "package \"example/inline-history\" { requires CheckHistory from \"example/history\" version \"1.0.0\" }\n",
    )
    .unwrap();
    let source = r#"implementation InlineHistory of CheckHistory {
    private function finish(ok: Bool, value: UInt8) -> Outcome
        ensures match result {
            Accepted(history, index) => history.terminal.value <= value and history.index == index,
            Deferred(history, retry) => history.terminal.value <= value,
        }
        terminates
    {
        if ok {
            let event = Terminal { kind: Complete, value: value }
            return Accepted(History { terminal: event, index: value }, value)
        }
        let event = Terminal { kind: Rejected, value: value }
        Deferred(History { terminal: event, index: value }, false)
    }

    private function read(outcome: Outcome) -> UInt8
        ensures result <= 1
        terminates
    {
        match outcome {
            Accepted(history, _) => if history.terminal.kind == Complete { 1 } else { 0 },
            Deferred(history, _) => if history.terminal.kind == Rejected { 1 } else { 0 },
        }
    }

    function sample(ok: Bool, value: UInt8) -> UInt8 {
        let outcome = finish(ok, value)
        let relative = read(outcome)
        match outcome {
            Accepted(history, _) => history.terminal.value + relative,
            Deferred(history, _) => history.terminal.value,
        }
    }
}
"#;
    let body = author.join("provider.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, cwd: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(cwd)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut published = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&bytes), 3);
        assert!(proof_witness_count(&bytes) > 0);
        if published.is_empty() {
            published = bytes;
        } else {
            assert_eq!(bytes, published);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &published).unwrap();

    let imported_contract = client.join(coordinate);
    let imported_provider = client.join("packages/example/inline-history/1.0.0");
    fs::create_dir_all(&imported_contract).unwrap();
    fs::create_dir_all(&imported_provider).unwrap();
    for name in ["package.truss", "package.lock", "package.proof"] {
        fs::copy(contract.join(name), imported_contract.join(name)).unwrap();
        fs::copy(author.join(name), imported_provider.join(name)).unwrap();
    }
    fs::copy(
        contract.join("history.truss"),
        imported_contract.join("history.truss"),
    )
    .unwrap();
    fs::copy(&body, imported_provider.join("provider.truss")).unwrap();

    fs::write(
        client.join("package.truss"),
        r#"package "example/history-client" {
    requires CheckHistory from "example/history" version "1.0.0"
    bind CheckHistory to provider "example/inline-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports Check = CheckHistory {
    if Check.sample(true, 250) == 251 and Check.sample(false, 250) == 250 { return 0 }
    1
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }

    let invalid = source.replace(
        "history.terminal.value + relative",
        "history.terminal.value + 255",
    );
    assert_ne!(source, invalid);
    fs::write(&body, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_bound_nested_tagged_payloads() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage = fixture.stage_one();
    let compilers = [bootstrap, stage.as_path()];
    let owner = &fixture.0;
    let contract = owner.join("packages/example/nested-tag/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/nested-tag\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("nested_tag.truss"),
        r#"enum Reason { Pending, Signal(UInt8) }
enum Outcome { Accepted(UInt8), Failed(Reason) }

contract NestedTag {
    function sample(mode: UInt8, code: UInt8) -> UInt8
        ensures result <= 2
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-nested-tag\" { requires NestedTag from \"example/nested-tag\" version \"1.0.0\" }\n",
    )
    .unwrap();
    let source = r#"implementation InlineNestedTag of NestedTag {
    private function event(mode: UInt8, code: UInt8) -> Outcome terminates {
        if mode == 0 { return Accepted(code) }
        if mode == 1 { return Failed(Pending) }
        Failed(Signal(code))
    }

    function sample(mode: UInt8, code: UInt8) -> UInt8 {
        match event(mode, code) {
            Accepted(_) => 0,
            Failed(reason) => match reason {
                Pending => 1,
                Signal(value) => if value == 255 { 2 } else { 0 },
            },
        }
    }
}
"#;
    let provider = owner.join("inline_nested_tag.truss");
    fs::write(&provider, source).unwrap();
    let command = |compiler: &Path, cwd: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(cwd)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock", "--offline"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, owner, &["lock", "--offline"]));
    let proof = owner.join("package.proof");
    let mut accepted = None;
    for writer in compilers {
        succeed(command(writer, owner, &["proof", "update"]));
        let receipt = fs::read(&proof).unwrap();
        if let Some(previous) = &accepted {
            assert_eq!(previous, &receipt);
        }
        accepted = Some(receipt);
        for reader in compilers {
            succeed(command(reader, owner, &["proof", "check"]));
        }
    }

    let invalid = source.replace("if value == 255 { 2 }", "if value == 255 { 3 }");
    assert_ne!(source, invalid);
    fs::write(&provider, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, owner, &["proof", "update"]), &["sample"]);
        assert_eq!(Some(fs::read(&proof).unwrap()), accepted);
    }
}

#[test]
fn both_compilers_replay_mutable_entry_frames() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage = fixture.stage_one();
    let compilers = [bootstrap, stage.as_path()];
    let author = &fixture.0;
    let contract = author.join("packages/example/entry-frame/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/entry-frame\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("frame.truss"),
        r#"record Counter { cursor: UnsignedWord, untouched: UnsignedWord }
contract EntryFrame {
    function fill(output: &mutable Slice<UInt8>, cut: UInt64) -> () effects { write(output) }
        requires cut < output.len
        ensures same_bytes(output, cut, old(output), cut, output.len - cut)
        terminates
    function suffix(output: &mutable Slice<UInt8>, cut: UInt64) -> () effects { write(output) }
        requires cut > 0 and cut < output.len
        ensures same_bytes(output, 0, old(output), 0, cut)
        terminates
    function local_cursor(limit: UInt8) -> UnsignedWord
        ensures result == to_natural(limit) + 1
        terminates
    function relay(input: &mutable Slice<UInt8>, perform: Bool) -> () effects { read(input), write(input) }
        requires input.len > 0
        ensures if perform { input[0] == 17 } else { unchanged(input) }
        terminates
    function replace(input: &mutable Slice<UInt8>, replacement: UInt8) -> UInt8 effects { read(input), write(input) }
        requires input.len > 0
        ensures result == old(input[0]) and input[0] == replacement
        terminates

    function copy_pair(source: &Slice<UInt8>, stack: &mutable Slice<UInt8>, output: &mutable Slice<UInt8>, publish: Bool) -> UInt8
        effects { read(source), read(stack), write(stack), read(output), write(output) }
        requires 0 < source.len and source.len <= stack.len and source.len <= output.len
        ensures same_bytes(stack, 0, old(source), 0, source.len)
            and (if publish { result == 1 and same_bytes(output, 0, old(source), 0, source.len) }
                else { result == 0 and unchanged(output) })
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-entry-frame" {
    requires EntryFrame from "example/entry-frame" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = r#"implementation InlineEntryFrame of EntryFrame {
    function fill(output: &mutable Slice<UInt8>, cut: UInt64) -> () {
        let mutable at = cut
        while at > 0
            invariant at <= cut and same_bytes(output, cut, old(output), cut, output.len - cut)
            decreases at
        {
            at = at - 1
            output[at] = 9
        }
    }
    function suffix(output: &mutable Slice<UInt8>, cut: UInt64) -> () { output[cut] = 7 }
    private function step(counter: &mutable Counter) -> () effects { read(counter), write(counter) }
        requires counter.cursor < 18446744073709551615
        ensures counter.cursor == to_natural(old(counter.cursor)) + 1 and counter.untouched == old(counter.untouched)
        terminates
    { counter.cursor = counter.cursor + 1 }
    function local_cursor(limit: UInt8) -> UnsignedWord {
        let mutable counter = Counter { cursor: 1, untouched: 7 }
        let mutable done: UInt8 = 0
        while done < limit
            invariant done <= limit and counter.cursor == to_natural(done) + 1 and counter.untouched == 7
            decreases to_natural(limit) - to_natural(done)
        {
            step(&mutable counter)
            done = done + 1
        }
        counter.cursor
    }
    private function maybe(input: &mutable Slice<UInt8>, perform: Bool) -> () effects { read(input), write(input) }
        requires input.len > 0
        ensures if perform { input[0] == 17 } else { unchanged(input) }
        terminates
    {
        if perform { input[0] = 17 }
    }
    function relay(input: &mutable Slice<UInt8>, perform: Bool) -> () { maybe(input, perform) }
    private function overwrite(input: &mutable Slice<UInt8>, replacement: UInt8) -> () effects { read(input), write(input) }
        requires input.len > 0
        ensures input[0] == replacement
        terminates
    { input[0] = replacement }
    function replace(input: &mutable Slice<UInt8>, replacement: UInt8) -> UInt8 {
        let before = input[0]
        overwrite(input, replacement)
        before
    }

    private function prepare(source: &Slice<UInt8>, stack: &mutable Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
        effects { read(source), read(stack), write(stack), read(output) }
        requires source.len <= stack.len and source.len <= output.len
        ensures same_bytes(stack, 0, old(source), 0, source.len) and unchanged(output)
        terminates
    {
        let mutable at: UInt64 = 0
        while at < source.len
            invariant at <= source.len and same_bytes(stack, 0, old(source), 0, at)
            decreases source.len - at
        {
            stack[at] = source[at]
            at = at + 1
        }
    }

    private function emit(source: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
        effects { read(source), read(output), write(output) }
        requires source.len <= output.len
        ensures same_bytes(output, 0, old(source), 0, source.len)
        terminates
    {
        let mutable at: UInt64 = 0
        while at < source.len
            invariant at <= source.len and same_bytes(output, 0, old(source), 0, at)
            decreases source.len - at
        {
            output[at] = source[at]
            at = at + 1
        }
    }

    private function transmit(source: &Slice<UInt8>, stack: &mutable Slice<UInt8>, output: &mutable Slice<UInt8>, publish: Bool) -> ()
        effects { read(source), read(stack), write(stack), read(output), write(output) }
        requires source.len <= stack.len and source.len <= output.len
        ensures same_bytes(stack, 0, old(source), 0, source.len)
            and (if publish { same_bytes(output, 0, old(source), 0, source.len) } else { unchanged(output) })
        terminates
    {
        prepare(source, stack, output);
        if publish { emit(source, output) };
    }

    function copy_pair(source: &Slice<UInt8>, stack: &mutable Slice<UInt8>, output: &mutable Slice<UInt8>, publish: Bool) -> UInt8
    {
        transmit(source, stack, output, publish);
        if publish { 1 } else { 0 }
    }
}
"#;
    let body = author.join("inline_entry_frame.truss");
    fs::write(&body, source).unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(author)
                .args(args),
        )
    };
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(command(writer, &["lock"]));
        succeed(command(writer, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &["proof", "check"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    // Both stores still fit the preconditions. Their indices now intersect
    // a window claimed to equal its function-entry snapshot.
    for (before, after) in [
        ("output[at] = 9", "output[cut] = 9"),
        ("output[cut] = 7", "output[cut - 1] = 7"),
        ("maybe(input, perform)", "maybe(input, true)"),
        ("        before\n", "        replacement\n"),
        (
            "if publish { emit(source, output) };",
            "emit(source, output);",
        ),
        (
            "step(&mutable counter)",
            "step(&mutable counter); step(&mutable counter)",
        ),
    ] {
        fs::write(&body, source.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &["proof", "update"]), &["package.proof"]);
            assert!(!proof.exists());
        }
    }
    let invalid = source
        .replace(
            "write(stack), read(output) }",
            "write(stack), read(output), write(output) }",
        )
        .replace(
            "stack[at] = source[at]",
            "stack[at] = source[at]\n            output[at] = 0",
        );
    assert_ne!(source, invalid);
    fs::write(&body, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &["proof", "update"]), &["package.proof"]);
        assert!(!proof.exists());
    }
}

#[test]
fn both_compilers_replay_published_memory_reader() {
    replay_published_reader(
        "io/reader/memory",
        "memory_reader.truss",
        None,
        (
            "        ReadStep { count: count, ended: false, status: ReadProgress, error: 0 }",
            "        output[0] = 0\n        ReadStep { count: count, ended: false, status: ReadProgress, error: 0 }",
        ),
    );
}

#[test]
fn both_compilers_replay_published_darwin_reader() {
    replay_published_reader(
        "io/reader/system",
        "darwin_reader.truss",
        Some("macos"),
        ("]) == false {", "]) == true {"),
    );
}

fn replay_published_reader(
    release: &str,
    body: &str,
    variant: Option<&str>,
    (before, after): (&str, &str),
) {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("reader");
    compiler_package::copy_published_package(&library.join(release), &author, variant);
    compiler_package::copy_dependencies(&author);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(args),
        )
    };
    let selected = author.join(variant.unwrap_or(""));
    let proof = selected.join("package.proof");
    let published = fs::read(&proof).unwrap();
    let source = selected.join(body);
    for compiler in compilers {
        succeed(run(compiler, &["proof", "check"]));
        succeed(run(compiler, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    let original = fs::read_to_string(&source).unwrap();
    let changed = original.replace(before, after);
    assert_ne!(changed, original);
    fs::write(&source, changed).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_check_generic_transfer_support_before_specialization() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let dependency = "packages/example/dispose/1.0.0";
    let declaration = "contract Dispose {\n    function close<T>(owner: Storage<T>) -> () effects { host_io }\n        requires owner.len == 0\n}\n";
    for root in [&author, &client] {
        let directory = root.join(dependency);
        fs::create_dir_all(&directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/dispose\" {}\n",
        )
        .unwrap();
        fs::write(directory.join("dispose.truss"), declaration).unwrap();
    }
    let manifest = r#"package "example/dispose-inline" {
    requires Dispose from "example/dispose" version "1.0.0"
}
"#;
    let implementation = r#"implementation InlineDispose of Dispose {
    function close<Item>(value: Storage<Item>) -> () {
        match release_empty_storage(value) {
            None => {},
            Some(retained) => close<Item>(retained),
        }
    }

    private function move_to<T>(source: Storage<T>, destination: Storage<T>) -> Storage<T>
        effects { host_io }
        requires destination.len == 0 and destination.capacity >= source.len
        ensures same_elements(result, old(source)) and result.capacity == old(destination.capacity)
    {
        let mutable input = source
        let mutable output = destination
        let transferred = transfer_initialized(input, output)
        proof { assert transferred }
        close<T>(input)
        output
    }
}
"#;
    fs::write(author.join("package.truss"), manifest).unwrap();
    fs::write(author.join("dispose_inline.truss"), implementation).unwrap();
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &author, &["lock"]));
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let evidence = author.join("package.proof");
    let approved = fs::read(&evidence).unwrap();
    assert_eq!(proof_inventory(&approved), (2, 1));
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&evidence).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&evidence).unwrap(), approved);
    succeed(command(bootstrap, &author, &["proof", "check"]));

    let provider = client.join("packages/example/dispose-inline/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    for name in ["package.truss", "dispose_inline.truss", "package.proof"] {
        fs::copy(author.join(name), provider.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "release-client" {
    requires Dispose from "example/dispose" version "1.0.0"
    bind Dispose to provider "example/dispose-inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"record Packet { bytes: ByteRegion }

function main() -> UInt8 imports D = Dispose effects { host_io } {
    let slots = match allocate<Packet>(2) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    D.close<Packet>(slots)
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    let body = author.join("dispose_inline.truss");
    for invalid in [
        implementation.replace(
            "destination.capacity >= source.len",
            "destination.capacity >= 0",
        ),
        implementation.replace(
            "transfer_initialized(input, output)",
            "transfer_initialized(input, input)",
        ),
        implementation.replace("close<T>(input)", "close<T>(output)"),
    ] {
        assert_ne!(invalid, implementation);
        fs::write(&body, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&evidence).unwrap(), approved);
        }
    }
    let direct = implementation
        .replace("close<T>(input)", "release_storage(input)")
        .replace(
            "and result.capacity == old(destination.capacity)",
            "and (result.len == old(source.len) and result.capacity == old(destination.capacity))",
        );
    fs::write(&body, &direct).unwrap();
    fs::remove_file(&evidence).unwrap();
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let direct_evidence = fs::read(&evidence).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "check"]));
    fs::remove_file(&evidence).unwrap();
    succeed(command(&self_hosted, &author, &["proof", "update"]));
    assert_eq!(fs::read(&evidence).unwrap(), direct_evidence);
    succeed(command(bootstrap, &author, &["proof", "check"]));
    for invalid in [
        direct.replace("old(source.len)", "old(destination.len)"),
        direct.replace("release_storage(input)", "release_storage(output)"),
    ] {
        fs::write(&body, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&evidence).unwrap(), direct_evidence);
        }
    }
    fs::write(body, implementation).unwrap();
    fs::write(&evidence, &approved).unwrap();

    // The recursively written retained branch is reachable without the premise.
    fs::write(
        author.join(dependency).join("dispose.truss"),
        declaration.replace("requires owner.len == 0", ""),
    )
    .unwrap();
    succeed(command(bootstrap, &author, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&evidence).unwrap(), approved);
    }
}
#[test]
fn both_compilers_replay_header_literals_and_local_record_updates() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let compilers = [c0, c1.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/header/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/header\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("header.truss"),
        r#"record Fields { body_length: UInt64, length: UInt8, valid: Bool }

contract Header {
    function classify(input: &Slice<UInt8>) -> UInt8 effects { read(input) } terminates
    function update(previous: Fields, width: UInt64, saturated: Bool) -> Fields
        ensures result.body_length == width and result.valid == previous.valid
            and if saturated { result.length == 2 } else { result.length == 1 }
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/header-fields" {
    requires Header from "example/header" version "1.0.0"
}
"#,
    )
    .unwrap();

    let http = include_str!("../../../library/network/http/http-one/http_one.truss");
    let support = |name: &str, next: &str| {
        let (_, after) = http.split_once(name).unwrap();
        let (body, _) = after.split_once(next).unwrap();
        format!("{name}{body}")
    };
    let implementation = format!(
        "{}{}{}{}{}",
        r#"implementation HeaderFields of Header {
    function classify(input: &Slice<UInt8>) -> UInt8 {
        header_name(input, 0, input.len)
    }
    function update(previous: Fields, width: UInt64, saturated: Bool) -> Fields {
        let mutable state = previous
        state.body_length = width
        state.length = if saturated { 2 } else { 1 }
        state
    }
"#,
        support(
            "    private function lower(",
            "    private function equal_span("
        ),
        support(
            "    private function equal_span(",
            "    private function method_token_end("
        ),
        support(
            "    private function header_name(",
            "    private function empty_fields("
        ),
        "}\n"
    );
    let source = author.join("header_fields.truss");
    fs::write(&source, &implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let artifact = author.join("package.proof");
    succeed(run(c0, &author, &["lock"]));
    succeed(run(c0, &author, &["proof", "update"]));
    let evidence = fs::read(&artifact).unwrap();
    succeed(run(&c1, &author, &["proof", "check"]));
    fs::remove_file(&artifact).unwrap();
    succeed(run(&c1, &author, &["proof", "update"]));
    assert_eq!(fs::read(&artifact).unwrap(), evidence);
    succeed(run(c0, &author, &["proof", "check"]));

    let client = fixture.0.join("client");
    for (package, name, members) in [
        (&contract, "header", &["package.truss", "header.truss"][..]),
        (
            &author,
            "header-fields",
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "header_fields.truss",
            ][..],
        ),
    ] {
        let dependency = client.join("packages/example").join(name).join("1.0.0");
        fs::create_dir_all(&dependency).unwrap();
        for member in members {
            fs::copy(package.join(member), dependency.join(member)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "header-fields" {
    requires Header from "example/header" version "1.0.0"
    bind Header to provider "example/header-fields" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function main() -> UInt8 imports H = Header {
    if H.classify(&"TRANSFER-ENCODING") != 3 { return 1 }
    if H.classify(&"host") != 1 or H.classify(&"connection") != 4 { return 2 }
    let previous = H.Fields { body_length: 17, length: 5, valid: true }
    let next = H.update(previous, 63, false)
    if next.body_length != 63 or next.length != 1 or next.valid == false { return 3 }
    let saturating = H.update(next, 99, true)
    if saturating.body_length != 99 or saturating.length != 2 or saturating.valid == false { 4 } else { 0 }
}
"#).unwrap();
    succeed(run(c0, &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/header-fields"),
        )));
    }
    for (before, after) in [
        (
            "header_name(input, 0, input.len)",
            "header_name(input, input.len, 0)",
        ),
        (
            "state.body_length = width",
            "state.body_length = previous.body_length",
        ),
        (
            "state.length = if saturated { 2 } else { 1 }",
            "state.length = if saturated { 1 } else { 2 }",
        ),
        (
            "state.length = if saturated { 2 } else { 1 }",
            "state.length = if saturated { 2 } else { 1 }\n        state.valid = false",
        ),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replacen(before, after, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_replay_absence_across_http_byte_windows() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/framing/1.0.0");
    fs::create_dir_all(&contract).unwrap();

    let http = include_str!("../../../library/network/http/http.truss");
    let result = http
        .lines()
        .find(|line| line.starts_with("record FramingStep "))
        .unwrap();
    let original = include_str!("../../../library/network/http/http-one/http_one.truss");
    let (signature, body) = original
        .split_once("    private function scan_first_head(")
        .unwrap()
        .1
        .split_once("    private function append_first_head_fragment(")
        .unwrap()
        .0
        .split_once("\n    {\n")
        .unwrap();
    let parameters = signature.split_once("        effects {").unwrap().0;
    fs::write(
        contract.join("package.truss"),
        "package \"example/framing\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("framing.truss"),
        format!(
            r#"{result}

contract Framing {{
    function scan_first_head({signature}
    function stamp(storage: &mutable Slice<UInt8>) -> () effects {{ read(storage), write(storage) }}
        requires 3 <= storage.len
        requires byte_pattern_absent(byte_window(storage, 0, 1), 9)
        ensures byte_pattern_absent(byte_window(storage, 0, 1), 9)
        terminates
}}
"#
        ),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/http-scan" {
    requires Framing from "example/framing" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = format!(
        r#"implementation HttpScan of Framing {{
    function scan_first_head({parameters}    {{
{body}
    function stamp(storage: &mutable Slice<UInt8>) -> () {{
        storage[2] = 9
    }}
}}
"#
    );
    let source = author.join("scan.truss");
    fs::write(&source, &implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let artifact = author.join("package.proof");
    succeed(run(bootstrap, &author, &["lock"]));
    succeed(run(bootstrap, &author, &["proof", "update"]));
    let evidence = fs::read(&artifact).unwrap();
    succeed(run(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&artifact).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&artifact).unwrap(), evidence);
    succeed(run(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("client");
    let dependency = client.join("packages/example/framing/1.0.0");
    let provider = client.join("packages/example/http-scan/1.0.0");
    for (from, to, names) in [
        (
            &contract,
            &dependency,
            &["package.truss", "framing.truss"][..],
        ),
        (
            &author,
            &provider,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "scan.truss",
            ][..],
        ),
    ] {
        fs::create_dir_all(to).unwrap();
        for name in names {
            fs::copy(from.join(name), to.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "first-head-test" {
    requires Framing from "example/framing" version "1.0.0"
    bind Framing to provider "example/http-scan" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports H = Framing {
    let delimiter: [UInt8; 4] = ['\r', '\n', '\r', '\n']
    let prefix: [UInt8; 5] = ['x', 'x', 'x', '\r', '\n']
    let first = H.scan_first_head(&"", &prefix, &delimiter, 0)
    if first.complete or first.consumed != 5 { return 1 }
    let matched = H.scan_first_head(&prefix, &"\r\nREADAHEAD", &delimiter, first.consumed)
    if matched.complete == false or matched.consumed != 2 { return 2 }
    let one = H.scan_first_head(&"\r\n\r", &"\nmore", &delimiter, 3)
    if one.complete == false or one.consumed != 1 { return 3 }
    let three = H.scan_first_head(&"\r", &"\n\r\nrest", &delimiter, 1)
    if three.complete == false or three.consumed != 3 { return 4 }
    0
}
"#,
    )
    .unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let checked = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&checked.stderr).into_owned();
    succeed(checked);
    assert!(stats.contains("package-proof example/http-scan@1.0.0:Framing replayed"));
    assert!(stats.contains("provider example/http-scan@1.0.0:Framing replayed=0 searched=0"));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/first-head-test"),
        )));
    }

    for (correct, broken) in [
        ("if input[consumed] == '\\n' {", "if false {"),
        ("storage[2] = 9", "storage[0] = 9"),
    ] {
        assert_eq!(implementation.matches(correct).count(), 1);
        fs::write(&source, implementation.replacen(correct, broken, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_replay_mutable_http_framing() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/framing/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let copy_release = |source: &Path, target: &Path| {
        fs::create_dir_all(target).unwrap();
        for member in fs::read_dir(source).unwrap() {
            let member = member.unwrap();
            if member.file_type().unwrap().is_file() {
                fs::copy(member.path(), target.join(member.file_name())).unwrap();
            }
        }
    };
    let dependencies = [
        ("memory/bytes", "memory/bytes"),
        ("memory/bytes/inline", "memory/bytes/inline"),
    ];
    for (coordinate, release) in dependencies {
        copy_release(
            &library.join(release),
            &author.join("packages/truss").join(coordinate).join("1.0.0"),
        );
    }

    let http = include_str!("../../../library/network/http/http.truss");
    let record = http
        .lines()
        .find(|line| line.starts_with("record FramingStep "))
        .unwrap();
    let methods = http.find("    function append_first_head(").unwrap();
    let interface = &http[methods..http.rfind('}').unwrap()];
    let provider = include_str!("../../../library/network/http/http-one/http_one.truss");
    let methods = provider
        .find("    private function copy_framing_fragment(")
        .unwrap();
    let definitions = &provider[methods..provider.rfind('}').unwrap()];
    let implementation = format!("implementation HttpAppend of Framing {{\n{definitions}}}\n");
    fs::write(
        contract.join("package.truss"),
        "package \"example/framing\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("framing.truss"),
        format!("{record}\n\ncontract Framing {{\n{interface}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/http-append" {
    requires Framing from "example/framing" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = author.join("http_append.truss");
    fs::write(&source, &implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(&stage_one, &contract, &["proof", "check"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let artifact = author.join("package.proof");
    for author_compiler in compilers {
        succeed(run(author_compiler, &author, &["proof", "update"]));
        let evidence = fs::read(&artifact).unwrap();
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
            succeed(run(reader, &author, &["proof", "update"]));
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
        if author_compiler == bootstrap {
            fs::remove_file(&artifact).unwrap();
        }
    }
    let approved = fs::read(&artifact).unwrap();
    let client = fixture.0.join("client");
    copy_release(&contract, &client.join("packages/example/framing/1.0.0"));
    copy_release(&author, &client.join("packages/example/http-append/1.0.0"));
    for (coordinate, _) in dependencies {
        let relative = Path::new("packages/truss").join(coordinate).join("1.0.0");
        copy_release(&author.join(&relative), &client.join(&relative));
    }
    fs::write(
        client.join("package.truss"),
        r#"package "framing-client" {
    requires Framing from "example/framing" version "1.0.0"
    bind Framing to provider "example/http-append" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports H = Framing {
    let delimiter: [UInt8; 4] = ['\r', '\n', '\r', '\n']
    let mutable storage: [UInt8; 9] = [88; 9]
    let first = H.append_first_head(&mutable storage, &"zz\r\n", &delimiter, 0)
    if first.complete or first.consumed != 4 { return 1 }
    let second = H.append_first_head(&mutable storage, &"\r\nREST", &delimiter, first.consumed)
    if second.complete == false or second.consumed != 2 { return 2 }
    if storage[0] != 'z' or storage[3] != '\n' or storage[5] != '\n' or storage[6] != 88 { return 3 }
    let line_delimiter: [UInt8; 2] = ['\r', '\n']
    if line_delimiter[0] != '\r' or line_delimiter[1] != '\n' { return 4 }
    let mutable line: [UInt8; 9] = [88; 9]
    let partial = H.append_first_line(&mutable line, &"abc\r", &line_delimiter, 0)
    if partial.complete or partial.consumed != 4 { return 5 }
    let finished = H.append_first_line(&mutable line, &"\nNEXT", &line_delimiter, partial.consumed)
    if finished.complete == false or finished.consumed != 1 { return 6 }
    if line[0] != 'a' or line[4] != '\n' or line[5] != 88 { return 7 }
    0
}
"#,
    ).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let report = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&report.stderr).into_owned();
    succeed(report);
    assert!(stats.contains("package-proof example/http-append@1.0.0:Framing replayed"));
    assert!(stats.contains("provider example/http-append@1.0.0:Framing replayed=0 searched=0"));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/framing-client"),
        )));
    }

    for (correct, broken) in [
        (
            "B.copy(&mutable storage[at..end]",
            "B.copy(&mutable storage[0..count]",
        ),
        (
            "            and same_bytes(storage, 0, old(storage), 0, at)\n",
            "",
        ),
        (
            "apply join_completed_head(storage, delimiter, end, count, complete)",
            "apply join_completed_head(storage, delimiter, end, used, complete)",
        ),
    ] {
        assert_eq!(implementation.matches(correct).count(), 1);
        fs::write(&source, implementation.replacen(correct, broken, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), approved);
        }
    }
}

#[test]
fn both_compilers_check_deterministic_provider_closure() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/peek/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let signature = r#"contract Peek {
    function peek(input: &Slice<UInt8>) -> UInt8 effects { read(input) }
        ensures result <= 5
        terminates
        deterministic_bytes
}
"#;
    fs::write(
        contract.join("package.truss"),
        "package \"example/peek\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("peek.truss"), signature).unwrap();
    let manifest = r#"package "example/inline-peek" {
    requires Peek from "example/peek" version "1.0.0"
}
"#;
    fs::write(author.join("package.truss"), manifest).unwrap();
    let implementation = r#"implementation InlinePeek of Peek {
    private function clipped(input: &Slice<UInt8>) -> UInt8 effects { read(input) }
        ensures result <= 5
        terminates
    {
        if input.len == 0 { return 0 }
        let value = input[0]
        if value <= 5 { value } else { 5 }
    }

    function peek(input: &Slice<UInt8>) -> UInt8 { clipped(input) }
}
"#;
    let body = author.join("inline_peek.truss");
    fs::write(&body, implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }

    let client = fixture.0.join("client");
    let client_contract = client.join("packages/example/peek/1.0.0");
    let client_provider = client.join("packages/example/inline-peek/1.0.0");
    for (source, target, files) in [
        (
            &contract,
            &client_contract,
            &["package.truss", "peek.truss"][..],
        ),
        (
            &author,
            &client_provider,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "inline_peek.truss",
            ][..],
        ),
    ] {
        fs::create_dir_all(target).unwrap();
        for name in files {
            fs::copy(source.join(name), target.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "peek-client" {
    requires Peek from "example/peek" version "1.0.0"
    bind Peek to provider "example/inline-peek" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function agrees(left: &Slice<UInt8>, right: &Slice<UInt8>)
    -> Bool imports P = Peek effects { read(left), read(right) }
    requires left.len == right.len and same_bytes(left, 0, right, 0, left.len)
    ensures result
    terminates
{
    let a = P.peek(left)
    let b = P.peek(right)
    proof { assert a == b }
    true
}

function main() -> UInt8 imports P = Peek {
    let input: [UInt8; 1] = [9; 1]
    if agrees(&input, &input) == false { return 1 }
    if P.peek(&input) == 5 { 0 } else { 2 }
}
"#,
    )
    .unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/peek-client"),
        )));
    }

    let approved = fs::read(&proof).unwrap();
    let foreign = author.join("packages/example/foreign-peek/1.0.0");
    let foreign_provider = author.join("packages/example/foreign-implementation/1.0.0");
    let nested_contract = foreign_provider.join("packages/example/foreign-peek/1.0.0");
    fs::create_dir_all(&foreign).unwrap();
    fs::create_dir_all(&nested_contract).unwrap();
    for directory in [&foreign, &nested_contract] {
        fs::write(
            directory.join("package.truss"),
            "package \"example/foreign-peek\" {}\n",
        )
        .unwrap();
    }
    fs::write(
        foreign_provider.join("package.truss"),
        r#"package "example/foreign-implementation" {
    requires ForeignPeek from "example/foreign-peek" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        foreign_provider.join("foreign.truss"),
        r#"implementation ForeignProbe of ForeignPeek {
    function peek(input: &Slice<UInt8>) -> UInt8 { 4 }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-peek" {
    requires Peek from "example/peek" version "1.0.0"
    requires ForeignPeek from "example/foreign-peek" version "1.0.0"
    bind ForeignPeek to provider "example/foreign-implementation" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        &body,
        implementation.replace(
            "-> UInt8 { clipped(input) }",
            "-> UInt8 imports F = ForeignPeek { F.peek(input); clipped(input) }",
        ),
    )
    .unwrap();
    let foreign_signature = signature.replace("contract Peek", "contract ForeignPeek");
    for deterministic in [false, true] {
        let text = if deterministic {
            foreign_signature.clone()
        } else {
            foreign_signature.replace("        deterministic_bytes\n", "")
        };
        for directory in [&foreign, &nested_contract] {
            fs::write(directory.join("foreign.truss"), &text).unwrap();
        }
        succeed(run(bootstrap, &foreign_provider, &["lock"]));
        succeed(run(bootstrap, &foreign_provider, &["proof", "update"]));
        succeed(run(&stage_one, &foreign_provider, &["proof", "check"]));
        succeed(run(bootstrap, &author, &["lock"]));
        for compiler in compilers {
            let result = run(compiler, &author, &["proof", "update"]);
            if deterministic {
                succeed(result);
                succeed(run(compiler, &author, &["proof", "check"]));
            } else {
                let diagnostic = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success(), "{diagnostic}");
                assert!(
                    diagnostic.contains("deterministic_bytes")
                        || diagnostic.contains("proof obligation"),
                    "{diagnostic}"
                );
                assert_eq!(fs::read(&proof).unwrap(), approved);
            }
        }
    }
}

#[test]
fn both_compilers_replay_head_delimiter_loop_invariants() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/truss/network/http/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let actual = include_str!("../../../library/network/http/http.truss");
    let record = actual
        .lines()
        .find(|line| line.starts_with("record HttpDelimiterScan "))
        .unwrap();
    let start = actual.find("    function scan_head_delimiter(").unwrap();
    let finish = actual.find("    function framing_head_end(").unwrap();
    let declarations = &actual[start..finish];
    fs::write(
        contract.join("package.truss"),
        "package \"truss/network/http\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("http.truss"),
        format!("{record}\n\ncontract Http {{\n{declarations}}}\n"),
    )
    .unwrap();

    let provider = include_str!("../../../library/network/http/http-one/http_one.truss");
    let start = provider
        .find("    private function head_progress(")
        .unwrap();
    let finish = provider
        .find("    private function scan_initial_match(")
        .unwrap();
    let implementation = format!(
        "implementation HttpOne of Http {{\n{}}}\n",
        &provider[start..finish]
    );
    let source = author.join("http_one.truss");
    fs::write(&source, &implementation).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/network/http/http-one" {
    requires Http from "truss/network/http" version "1.0.0"
}
"#,
    )
    .unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(&stage_one, &contract, &["proof", "check"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        let recorded = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
            succeed(run(reader, &author, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), recorded);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let approved = fs::read(&proof).unwrap();

    let client = fixture.0.join("client");
    let interface = client.join("packages/truss/network/http/1.0.0");
    let provider_release = client.join("packages/truss/network/http/http-one/1.0.0");
    for (from, to, names) in [
        (
            &contract,
            &interface,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "http.truss",
            ][..],
        ),
        (
            &author,
            &provider_release,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "http_one.truss",
            ][..],
        ),
    ] {
        fs::create_dir_all(to).unwrap();
        for name in names {
            fs::copy(from.join(name), to.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "scanner" {
    requires Http from "truss/network/http" version "1.0.0"
    bind Http to provider "truss/network/http/http-one" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), HEAD_DELIMITER_LOOP_CLIENT).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let replay = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&replay.stderr).into_owned();
    succeed(replay);
    assert!(stats.contains("package-proof truss/network/http/http-one@1.0.0:Http replayed"));
    assert!(
        stats.contains("provider truss/network/http/http-one@1.0.0:Http replayed=0 searched=0")
    );
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/scanner"),
        )));
    }
    for (before, after) in [
        ("if next == 4 {", "if next == 3 {"),
        (
            "input[consumed - 1] != '\\r'",
            "input[consumed - 1] != '\\n'",
        ),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replacen(before, after, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), approved);
        }
    }
}

const HEAD_DELIMITER_LOOP_CLIENT: &str = r#"function main() -> UInt8 imports H = Http {
    let full = H.scan_head_delimiter(&"\r\n\r\nREADAHEAD", 0)
    if full.complete == false or full.consumed != 4 or full.matched != 0 { return 1 }
    let suffix = H.scan_head_delimiter(&"\nMORE", 3)
    if suffix.complete == false or suffix.consumed != 1 or suffix.matched != 0 { return 2 }
    let partial = H.scan_head_delimiter(&"junk\r\n", 0)
    if partial.complete or partial.consumed != 6 or partial.matched != 2 { return 3 }
    let empty = H.scan_head_delimiter(&"", 8)
    if empty.complete or empty.consumed != 0 or empty.matched != 0 { return 4 }
    0
}
"#;

#[test]
fn both_compilers_replay_ranked_local_record_field_updates() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/scan/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/scan\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("scan.truss"),
        r#"record ScanResult { checked: UnsignedWord, sentinel: UInt8, found: Bool }

contract Scan {
    function seek(input: &Slice<UInt8>, marker: UInt8) -> ScanResult effects { read(input) }
        ensures result.sentinel == marker and result.checked <= input.len
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-scan" {
    requires Scan from "example/scan" version "1.0.0"
}
"#,
    )
    .unwrap();
    let body = r#"implementation InlineScan of Scan {
    function seek(input: &Slice<UInt8>, marker: UInt8) -> ScanResult {
        let mutable out = ScanResult { checked: 0, sentinel: marker, found: false }
        let mutable at: UnsignedWord = 0
        while at < input.len
            invariant at <= input.len and out.checked == at and out.found == false
            decreases to_natural(input.len) - to_natural(at)
        {
            if input[at] == marker {
                out.found = true
                return out
            }
            out.checked = at + 1
            at = at + 1
        }
        out
    }
}
"#;
    let source = author.join("scan.truss");
    fs::write(&source, body).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &interface, &["lock"]));
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(run(bootstrap, &author, &["proof", "update"]));
    succeed(run(&stage_one, &author, &["proof", "check"]));
    let approved = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), approved);

    let client = fixture.0.join("client");
    fs::create_dir(&client).unwrap();
    fs::rename(author.join("packages"), client.join("packages")).unwrap();
    let release = client.join("packages/example/inline-scan/1.0.0");
    fs::create_dir_all(&release).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "scan.truss",
    ] {
        fs::copy(author.join(name), release.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "record-loop" {
    requires Scan from "example/scan" version "1.0.0"
    bind Scan to provider "example/inline-scan" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports S = Scan {
    let found = S.seek(&"abcd", 'c')
    let missed = S.seek(&"abcd", 'x')
    if found.found and found.checked == 2 and found.sentinel == 'c'
        and missed.found == false and missed.checked == 4 and missed.sentinel == 'x' { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/record-loop"),
        )));
    }

    fs::rename(client.join("packages"), author.join("packages")).unwrap();
    let wrong = body.replace("out.checked = at + 1", "out.checked = at");
    assert_ne!(wrong, body);
    fs::write(source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &["seek"]);
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_guarded_http_client_head_calls() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("author");
    let packages = author.join("packages/truss");
    for (coordinate, release, source) in [
        ("network/http", "network/http", "http.truss"),
        (
            "network/http/http-one",
            "network/http/http-one",
            "http_one.truss",
        ),
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let location = packages.join(coordinate).join("1.0.0");
        fs::create_dir_all(&location).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(library.join(release).join(name), location.join(name)).unwrap();
        }
    }

    let contract = include_str!("../../../library/network/http/client/http-one/http_client.truss");
    let definitions = &contract[..contract.find("record ClientHeadMatch").unwrap()];
    let start = contract.find("contract HttpClient {").unwrap();
    let end = contract.find("    function append_retained_head(").unwrap();
    let lemma = contract
        .find("    model lemma completed_head_offer(")
        .unwrap();
    let lemma_end = contract.find("    function parse_response(").unwrap();
    let interface = packages.join("network/http/client/http-one/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("http_client.truss"),
        format!(
            "{definitions}{}{}\n}}\n",
            &contract[start..end],
            &contract[lemma..lemma_end]
        ),
    )
    .unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"truss/network/http/client/http-one\" {}\n",
    )
    .unwrap();
    let full_provider = include_str!(
        "../../../library/network/http/client/http-one/http-one-client/http_one_client.truss"
    );
    let first = full_provider
        .find("    private function bounded_head_count(")
        .unwrap();
    let last = full_provider
        .find("    // The delimiter is CRLFCRLF.")
        .unwrap();
    let body = format!(
        "implementation HttpOneClient of HttpClient {{\n{}}}\n",
        &full_provider[first..last]
    );
    let source = author.join("http_one_client.truss");
    fs::write(&source, &body).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/network/http/client/http-one/http-one-client" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
    requires Http from "truss/network/http" version "1.0.0"
    bind Http to provider "truss/network/http/http-one" version "1.0.0"
    requires HttpClient from "truss/network/http/client/http-one" version "1.0.0"
}
"#,
    )
    .unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &interface, &["lock"]));
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(run(bootstrap, &author, &["proof", "update"]));
    succeed(run(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("head-status");
    fs::create_dir(&client).unwrap();
    fs::rename(author.join("packages"), client.join("packages")).unwrap();
    let release = client.join("packages/truss/network/http/client/http-one/http-one-client/1.0.0");
    fs::create_dir_all(&release).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "http_one_client.truss",
    ] {
        fs::copy(author.join(name), release.join(name)).unwrap();
    }
    let native_fixture = library.join("network/http/client/http-one/tests/head-status");
    fs::copy(
        native_fixture.join("package.truss"),
        client.join("package.truss"),
    )
    .unwrap();
    // The reduced provider implements head assembly. The full Truss fixture also tests classification.
    let fixture_source = fs::read_to_string(native_fixture.join("main.truss")).unwrap();
    let (guarded, _) = fixture_source
        .split_once("\nfunction head_classifier_agrees(")
        .unwrap();
    fs::write(
        client.join("main.truss"),
        format!("{guarded}\nfunction main() -> UInt8 {{ guarded_offers() }}\n"),
    )
    .unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let locked = fs::read(client.join("package.lock")).unwrap();
    succeed(run(&stage_one, &client, &["lock"]));
    assert_eq!(fs::read(client.join("package.lock")).unwrap(), locked);
    let cold = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&cold.stderr).into_owned();
    succeed(cold);
    assert!(stats.contains(
        "provider truss/network/http/client/http-one/http-one-client@1.0.0:HttpClient replayed=0 searched=0"
    ));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/http-provider-status"),
        )));
    }

    fs::rename(client.join("packages"), author.join("packages")).unwrap();
    let approved = fs::read(&proof).unwrap();
    let wrong = body.replace("cursor.complete = complete", "cursor.complete = false");
    assert_ne!(wrong, body);
    fs::write(&source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["append_head_fragment"],
        );
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_current_byte_observations_from_equal_windows() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/boundary/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/boundary\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("boundary.truss"),
        r#"contract Boundary {
    function inspect(out: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> UInt8
        effects { read(out), write(out), read(source) }
        requires source.len >= 2 and out.len >= 2
        requires source[0] == 'a' and source[1] == 'b'
        requires same_bytes(out, 0, source, 0, 2)
        ensures result == 'b'
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-boundary" {
    requires Boundary from "example/boundary" version "1.0.0"
}
"#,
    )
    .unwrap();
    let body = r#"implementation InlineBoundary of Boundary {
    function inspect(out: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> UInt8 {
        proof { assert out[1] == source[1] }
        out[1]
    }
}
"#;
    let source = author.join("boundary.truss");
    fs::write(&source, body).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &interface, &["lock"]));
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(run(bootstrap, &author, &["proof", "update"]));
    succeed(run(&stage_one, &author, &["proof", "check"]));
    let approved = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), approved);
    succeed(run(bootstrap, &author, &["proof", "check"]));

    for (before, after) in [
        ("out[1] == source[1]", "out[1] == source[0]"),
        ("proof { assert", "out[1] = 'c'\n        proof { assert"),
    ] {
        let wrong = body.replace(before, after);
        assert_ne!(wrong, body);
        fs::write(&source, wrong).unwrap();
        for compiler in [bootstrap, stage_one.as_path()] {
            assert_rejected(&run(compiler, &author, &["proof", "update"]), &["inspect"]);
            assert_eq!(fs::read(&proof).unwrap(), approved);
        }
    }
}

#[test]
fn both_compilers_replay_adjacent_byte_windows_through_copy() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/join/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/join\" {}\n",
    )
    .unwrap();
    let contract = r#"contract Join {
    function check_join(head: &Slice<UInt8>, copied: &Slice<UInt8>, wanted: &Slice<UInt8>,
        split: UnsignedWord, count: UnsignedWord) -> ()
        effects { read(head), read(copied), read(wanted) }
        requires to_natural(split) + count <= head.len and to_natural(split) + count <= wanted.len
            and count <= copied.len
        requires same_bytes(head, 0, wanted, 0, split)
        requires same_bytes(head, split, copied, 0, count)
        requires same_bytes(copied, 0, wanted, split, count)
        ensures same_bytes(head, 0, wanted, 0, split + count)
        terminates
}
"#;
    let declaration = interface.join("join.truss");
    fs::write(&declaration, contract).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-join" {
    requires Join from "example/join" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("join.truss"),
        r#"implementation InlineJoin of Join {
    function check_join(head: &Slice<UInt8>, copied: &Slice<UInt8>, wanted: &Slice<UInt8>,
        split: UnsignedWord, count: UnsignedWord) -> () {}
}
"#,
    )
    .unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &interface, &["lock"]));
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(run(bootstrap, &author, &["proof", "update"]));
    succeed(run(&stage_one, &author, &["proof", "check"]));
    let approved = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), approved);
    succeed(run(bootstrap, &author, &["proof", "check"]));

    let wrong = contract.replace(
        "same_bytes(copied, 0, wanted, split, count)",
        "same_bytes(copied, 0, wanted, 0, count)",
    );
    assert_ne!(wrong, contract);
    fs::write(declaration, wrong).unwrap();
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    for compiler in [bootstrap, stage_one.as_path()] {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["check_join"],
        );
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_byte_windows_with_affine_cursor_updates() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let packages = author.join("packages/truss");
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    for (coordinate, release, source) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let location = packages.join(coordinate).join("1.0.0");
        fs::create_dir_all(&location).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(library.join(release).join(name), location.join(name)).unwrap();
        }
    }
    let interface = packages.join("cursor/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"truss/cursor\" {}\n",
    )
    .unwrap();
    fs::write(interface.join("cursor.truss"), r#"contract CopyCursor {
    function last_copied(storage: &mutable Slice<UInt8>, start: UnsignedWord, input: &Slice<UInt8>, count: UnsignedWord) -> UInt8
        effects { read(storage), write(storage), read(input) }
        requires count > 0 and to_natural(start) + to_natural(count) <= to_natural(storage.len) and count <= input.len
        ensures result == input[count - 1]
        terminates
}
"#).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/inline-copy-cursor" {
    requires CopyCursor from "truss/cursor" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = author.join("provider.truss");
    let body = r#"implementation InlineCopyCursor of CopyCursor {
    private record CopyPlacement { next: UnsignedWord, copied: UnsignedWord }
    private function copy_fragment(
        storage: &mutable Slice<UInt8>, at: UInt64, input: &Slice<UInt8>, count: UInt64,
    ) -> UInt64 imports B = Bytes effects { read(storage), write(storage), read(input) }
        requires to_natural(at) + to_natural(count) <= to_natural(storage.len) and count <= input.len
        ensures to_natural(result) == to_natural(at) + to_natural(count)
            and same_bytes(storage, 0, old(storage), 0, at)
            and same_bytes(storage, at, old(input), 0, count)
            and same_bytes(storage, result, old(storage), result, storage.len - result)
        terminates
    {
        let end = at + count
        proof {
            assert same_bytes(storage, 0, old(storage), 0, at)
            assert same_bytes(storage, end, old(storage), end, storage.len - end)
        }
        B.copy(&mutable storage[at..end], 0, input, 0, count);
        end
    }



    private function copy_wrapped(storage: &mutable Slice<UInt8>, start: UnsignedWord, input: &Slice<UInt8>,
        count: UnsignedWord) -> CopyPlacement
        effects { read(storage), write(storage), read(input) }
        requires count > 0 and to_natural(start) + to_natural(count) <= to_natural(storage.len) and count <= input.len
        ensures to_natural(result.next) == to_natural(start) + to_natural(result.copied)
            and result.copied == count
            and same_bytes(storage, start, old(input), 0, result.copied)
        terminates
    {
        let next = copy_fragment(storage, start, input, count)
        CopyPlacement { next: next, copied: count }
    }

    function last_copied(storage: &mutable Slice<UInt8>, start: UnsignedWord, input: &Slice<UInt8>, count: UnsignedWord) -> UInt8 {
        let copied = copy_wrapped(storage, start, input, count)
        proof { assert same_bytes(storage, copied.next - 1, input, count - 1, 1) }
        storage[copied.next - 1]
    }
}
"#;
    fs::write(&source, body).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &interface, &["lock"]));
    succeed(run(bootstrap, &interface, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(run(bootstrap, &author, &["proof", "update"]));
    let approved = fs::read(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), approved);
    succeed(run(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("client");
    fs::create_dir(&client).unwrap();
    fs::rename(author.join("packages"), client.join("packages")).unwrap();
    let release = client.join("packages/truss/inline-copy-cursor/1.0.0");
    fs::create_dir_all(&release).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "provider.truss",
    ] {
        fs::copy(author.join(name), release.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "cursor-consumer" {
 requires CopyCursor from "truss/cursor" version "1.0.0"
 bind CopyCursor to provider "truss/inline-copy-cursor" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function main() -> UInt8 imports C = CopyCursor {
    let mutable storage: [UInt8; 8] = [33; 8]
    let last = C.last_copied(&mutable storage, 2, &"abc", 3)
    if last == 'c' and storage[1] == '!' and storage[2] == 'a' and storage[4] == 'c' and storage[5] == '!' { 0 } else { 1 }
}
"#).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let cold = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&cold.stderr).into_owned();
    succeed(cold);
    assert!(
        stats.contains("provider truss/inline-copy-cursor@1.0.0:CopyCursor replayed=0 searched=0")
    );
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/cursor-consumer"),
        )));
    }

    fs::rename(client.join("packages"), author.join("packages")).unwrap();
    fs::remove_file(&proof).unwrap();
    let wrong = body.replace(
        "copied.next - 1, input, count - 1, 1",
        "copied.next - 1, input, count - 2, 1",
    );
    assert_ne!(wrong, body);
    fs::write(source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["last_copied"],
        );
        assert!(!proof.exists());
    }
}

#[test]
fn both_compilers_replay_known_bytes_through_equal_windows() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/truss/network/http/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let actual = include_str!("../../../library/network/http/http.truss");
    let start = actual.find("    function framing_head_end(").unwrap();
    let finish = actual.find("    function scan_line_delimiter(").unwrap();
    let declarations = &actual[start..finish];
    fs::write(
        contract.join("package.truss"),
        "package \"truss/network/http\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("http.truss"),
        format!("contract Http {{\n{declarations}}}\n"),
    )
    .unwrap();

    let provider = include_str!("../../../library/network/http/http-one/http_one.truss");
    let start = provider
        .find("    private function scan_initial_match(")
        .unwrap();
    let finish = provider.find("    function scan_line_delimiter(").unwrap();
    let implementation = format!(
        "implementation HttpOne of Http {{\n{}}}\n",
        &provider[start..finish]
    );
    let source = author.join("http_one.truss");
    fs::write(&source, &implementation).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/network/http/http-one" {
    requires Http from "truss/network/http" version "1.0.0"
}
"#,
    )
    .unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(&stage_one, &contract, &["proof", "check"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        let recorded = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
            succeed(run(reader, &author, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), recorded);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let approved = fs::read(&proof).unwrap();

    let client = fixture.0.join("client");
    let interface = client.join("packages/truss/network/http/1.0.0");
    let provider_release = client.join("packages/truss/network/http/http-one/1.0.0");
    for (from, to, names) in [
        (
            &contract,
            &interface,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "http.truss",
            ][..],
        ),
        (
            &author,
            &provider_release,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "http_one.truss",
            ][..],
        ),
    ] {
        fs::create_dir_all(to).unwrap();
        for name in names {
            fs::copy(from.join(name), to.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "scanner" {
    requires Http from "truss/network/http" version "1.0.0"
    bind Http to provider "truss/network/http/http-one" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), HTTP_WINDOW_READ_CLIENT).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let replay = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&replay.stderr).into_owned();
    succeed(replay);
    assert!(stats.contains("package-proof truss/network/http/http-one@1.0.0:Http replayed"));
    assert!(
        stats.contains("provider truss/network/http/http-one@1.0.0:Http replayed=0 searched=0")
    );
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/scanner"),
        )));
    }
    for (before, after) in [
        (
            "input[consumed - 1] == delimiter[3]",
            "input[consumed - 1] == delimiter[2]",
        ),
        ("delimiter[2] = '\\r'", "delimiter[2] = '\\n'"),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replacen(before, after, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), approved);
        }
    }
}

const HTTP_WINDOW_READ_CLIENT: &str = r#"function main() -> UInt8 imports H = Http {
    if H.framing_head_end(&"\r\n\r\nAFTER") != 4 { return 1 }
    if H.framing_head_end(&"prefix\r\n\r\nTAIL") != 10 { return 2 }
    if H.framing_head_end(&"prefix\r\n\r") != 0 { return 3 }
    if H.framing_head_end(&"") != 0 { return 4 }
    0
}
"#;

#[test]
fn both_compilers_replay_instantiated_private_storage_transfers() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let dependency = author.join("packages/example/transfer/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"example/transfer\" {}\n",
    )
    .unwrap();

    let byte_map = include_str!("../../../library/collections/byte-map/byte_map.truss");
    let row = byte_map.lines().next().unwrap();
    let contract = format!(
        "{row}{}",
        r#"
contract Transfer {
    function bytes(input: Storage<UInt8>, output: Storage<UInt8>) -> Storage<UInt8> effects { host_io }
        requires output.len == 0 and output.capacity >= input.len
        ensures same_elements(result, old(input)) and result.capacity == old(output.capacity)
    function rows(output: Storage<ByteRow>, input: Storage<ByteRow>) -> Storage<ByteRow> effects { host_io }
        requires output.len == 0
        requires input.len <= output.capacity
        ensures old(input.len) == result.len and (same_elements(old(input), result) and result.capacity == old(output.capacity))
}
"#
    );
    let declaration = dependency.join("transfer.truss");
    fs::write(&declaration, &contract).unwrap();
    let provider =
        include_str!("../../../library/collections/byte-map/linear/linear_byte_map.truss");
    let (_, helper) = provider
        .split_once("    private function install<")
        .unwrap();
    let (helper, _) = helper.split_once("    private function reserve(").unwrap();
    let callers = r#"implementation Forward of Transfer {
    function bytes(before: Storage<UInt8>, after: Storage<UInt8>) -> Storage<UInt8> {
        install<UInt8>(before, after)
    }
    function rows(after: Storage<ByteRow>, before: Storage<ByteRow>) -> Storage<ByteRow> {
        return install<ByteRow>(before, after)
    }
"#;
    let implementation = format!("{callers}    private function install<{helper}}}");
    let source = author.join("transfer_provider.truss");
    fs::write(&source, &implementation).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/transfer-provider" {
    requires Transfer from "example/transfer" version "1.0.0"
}
"#,
    )
    .unwrap();

    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let artifact = author.join("package.proof");
    succeed(run(bootstrap, &author, &["lock"]));
    succeed(run(bootstrap, &author, &["proof", "update"]));
    let evidence = fs::read(&artifact).unwrap();
    assert_eq!(proof_inventory(&evidence), (3, 1));
    succeed(run(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&artifact).unwrap();
    succeed(run(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&artifact).unwrap(), evidence);

    let client = fixture.0.join("client");
    let imports = client.join("packages/example");
    let contract_location = imports.join("transfer/1.0.0");
    let provider_location = imports.join("transfer-provider/1.0.0");
    for (release, destination, members) in [
        (
            &dependency,
            &contract_location,
            &["package.truss", "transfer.truss"][..],
        ),
        (
            &author,
            &provider_location,
            &[
                "package.truss",
                "package.lock",
                "package.proof",
                "transfer_provider.truss",
            ][..],
        ),
    ] {
        fs::create_dir_all(destination).unwrap();
        for name in members {
            fs::copy(release.join(name), destination.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "transfer-client" {
    requires Transfer from "example/transfer" version "1.0.0"
    bind Transfer to provider "example/transfer-provider" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function main() -> UInt8 imports T = Transfer effects { host_io } {
    let mutable bytes = match allocate<UInt8>(2) { Success(owner) => owner, Error(_) => { return 1 } }
    let added = initialize_next(bytes, UInt8(19))
    if added == false { release_storage(bytes); return 2 }
    let output = match allocate<UInt8>(7) { Success(owner) => owner, Error(_) => { release_storage(bytes); return 3 } }
    let forward = T.bytes(bytes, output)
    let byte_ok = forward.len == 1 and forward.capacity == 7 and forward[0] == 19
    release_storage(forward)
    if byte_ok == false { return 4 }
    let mutable rows = match allocate<T.ByteRow>(3) { Success(owner) => owner, Error(_) => { return 5 } }
    let row_added = initialize_next(rows, T.ByteRow { offset: 4, length: 5, hash: 6, value: 7 })
    if row_added == false { release_storage(rows); return 6 }
    let row_output = match allocate<T.ByteRow>(8) { Success(owner) => owner, Error(_) => { release_storage(rows); return 7 } }
    let forwarded = T.rows(row_output, rows)
    let row_ok = forwarded.len == 1 and forwarded.capacity == 8 and forwarded[0].hash == 6 and forwarded[0].value == 7
    release_storage(forwarded)
    if row_ok { 0 } else { 8 }
}
"#).unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let checked = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    let stats = String::from_utf8_lossy(&checked.stderr).into_owned();
    succeed(checked);
    assert!(stats.contains("package-proof example/transfer-provider@1.0.0:Transfer replayed"));
    assert!(stats.lines().any(|line| {
        line.contains("proof-work provider example/transfer-provider@1.0.0:Transfer")
            && line.ends_with("searched=0")
    }));
    for compiler in compilers {
        succeed(run(compiler, &client, &["build"]));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            client.join("build/aarch64-apple-darwin/transfer-client"),
        )));
    }
    fs::remove_file(provider_location.join("package.proof")).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &client, &["check"]), &["package.proof"]);
    }
    for (path, original, before, after, diagnostics) in [
        (
            &source,
            &implementation,
            "install<ByteRow>(before, after)",
            "install<ByteRow>(after, before)",
            &["package.proof"][..],
        ),
        (
            &source,
            &implementation,
            "install<ByteRow>(before, after)",
            "install<UInt8>(before, after)",
            &["expected Storage", "type mismatch"][..],
        ),
        (
            &declaration,
            &contract,
            "requires input.len <= output.capacity",
            "requires input.len >= output.capacity",
            &["package.proof"][..],
        ),
        (
            &declaration,
            &contract,
            "old(input.len) == result.len",
            "old(output.len) == result.len",
            &["package.proof"][..],
        ),
        (
            &declaration,
            &contract,
            "same_elements(old(input), result)",
            "same_elements(old(output), result)",
            &["package.proof"][..],
        ),
    ] {
        assert_eq!(original.matches(before).count(), 1);
        fs::write(path, original.replacen(before, after, 1)).unwrap();
        succeed(run(bootstrap, &author, &["lock"]));
        for compiler in compilers {
            assert_rejected(&run(compiler, &author, &["proof", "update"]), diagnostics);
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
        fs::write(path, original).unwrap();
    }
}

#[test]
fn both_compilers_replay_generic_growth_with_exact_allocation_provenance() {
    fn section<'a>(source: &'a str, start: &str, end: &str) -> &'a str {
        source
            .split_once(start)
            .unwrap()
            .1
            .split_once(end)
            .unwrap()
            .0
    }
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let author = fixture.0.join("author");
    let contract = author.join("packages/truss/collections/vec/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/vec");
    let specification = fs::read_to_string(library.join("vec.truss")).unwrap();
    let failures = specification.split_once("record PushFailure").unwrap().0;
    let allocate = "    function with_capacity";
    let grow = "    function grow";
    let close = "    function close_empty";
    let transfer = "    private function move_to";
    let allocate_clause = section(&specification, allocate, grow);
    let grow_clause = section(&specification, grow, "    // Reserve room");
    let close_clause = specification.split_once(close).unwrap().1;
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/vec\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("vec.truss"),
        format!("{failures}contract Vec {{\n{allocate}{allocate_clause}{grow}{grow_clause}{close}{close_clause}"),
    ).unwrap();
    fs::write(
        author.join("package.truss"),
        "package \"truss/collections/vec/inline\" {\n    requires Vec from \"truss/collections/vec\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let implementation = fs::read_to_string(library.join("inline/inline_vec.truss")).unwrap();
    let allocate_body = section(
        &implementation,
        allocate,
        "    private function growth_capacity",
    );
    let grow_body = section(&implementation, grow, transfer);
    let move_body = section(&implementation, transfer, "    function push");
    let close_body = implementation.split_once(close).unwrap().1;
    let source = format!(
        "implementation InlineVec of Vec {{\n{allocate}{allocate_body}{grow}{grow_body}{transfer}{move_body}{close}{close_body}"
    );
    let body = author.join("inline_vec.truss");
    let proof = author.join("package.proof");
    fs::write(&body, &source).unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&author).args(args))
    };
    succeed(command(bootstrap, &["lock"]));
    succeed(command(bootstrap, &["proof", "update"]));
    let canonical = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&canonical), 4);
    succeed(command(&self_hosted, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(&self_hosted, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), canonical);
    succeed(command(bootstrap, &["proof", "check"]));
    for (valid, broken) in [
        (
            "allocate<Element>(minimum)",
            "allocate<Element>(vector.capacity)",
        ),
        ("reason: reason", "reason: SizeOverflow"),
        (
            "move_to<Element>(vector, grown)",
            "move_to<Element>(grown, vector)",
        ),
    ] {
        let invalid = source.replacen(valid, broken, 1);
        assert_ne!(invalid, source);
        fs::write(&body, invalid).unwrap();
        for compiler in [bootstrap, self_hosted.as_path()] {
            assert_rejected(&command(compiler, &["proof", "update"]), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), canonical);
        }
    }
}

#[test]
fn both_compilers_publish_and_replay_a_proved_entry_point() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let root = &fixture.0;
    fs::write(root.join("package.truss"), "package \"proved-entry\" {}\n").unwrap();
    let straight_line = r#"function main() -> UInt8
    ensures result == 7
    terminates
{
    let one: UInt8 = 1
    let two: UInt8 = 2
    one + two * 3
}
"#;
    let ranked_loop = r#"function main() -> UInt8
    ensures result == 7
    terminates
{
    let mutable count: UInt8 = 0
    let mutable left: UInt8 = 7
    while count < 7
        invariant count <= 7 and left <= 7 and to_natural(count) + to_natural(left) == 7
        decreases 7 - count
    {
        left = left - 1
        count = count + 1
    }
    count
}
"#;
    let main = root.join("main.truss");
    let proof = root.join("package.proof");
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };

    for (source, witnesses) in [(straight_line, 0), (ranked_loop, 1)] {
        fs::write(&main, source).unwrap();
        succeed(command(bootstrap, &["lock"]));
        for writer in compilers {
            succeed(command(writer, &["proof", "update"]));
            assert_eq!(proof_inventory(&fs::read(&proof).unwrap()), (1, witnesses));
            for reader in compilers {
                succeed(command(reader, &["proof", "check"]));
                succeed(command(reader, &["build", "--replay-only", "-o", "native"]));
                let output = bounded_output(Command::new(root.join("native")).current_dir(root));
                assert_eq!(output.status.code(), Some(7));
            }
            fs::remove_file(&proof).unwrap();
        }

        fs::write(&main, source.replace("result == 7", "result == 8")).unwrap();
        for writer in compilers {
            assert_rejected(&command(writer, &["proof", "update"]), &["package.proof"]);
            assert!(!proof.exists());
        }
    }
}

#[test]
fn both_compilers_author_root_proof_with_pinned_provider_dependencies() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let root = fixture.0.join("author");
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/clock");
    let store = root.join("packages/truss/system/clock");
    compiler_package::copy_published_package(&library, &store.join("1.0.0"), None);
    compiler_package::copy_published_package(
        &library.join("system"),
        &store.join("system/1.0.0"),
        Some("macos"),
    );
    let contract = root.join("packages/example/stamp/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/stamp\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("stamp.truss"),
        "contract Stamp { function stamp() -> UInt64 }\n",
    )
    .unwrap();
    fs::write(
        root.join("package.truss"),
        r#"package "example/stamp-clock" {
    requires Stamp from "example/stamp" version "1.0.0"
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("stamp_clock.truss"),
        r#"implementation StampWithClock of Stamp {
    function stamp() -> UInt64 { value() }
    private function value() -> UInt64 { 7 }
}
"#,
    )
    .unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&root)
                .args(args),
        )
    };
    let artifact = root.join("package.proof");
    succeed(command(bootstrap, &["lock"]));
    succeed(command(bootstrap, &["proof", "update"]));
    let approved = fs::read(&artifact).unwrap();
    assert_eq!(proof_claim_count(&approved), 2);
    succeed(command(&self_hosted, &["proof", "check"]));
    fs::remove_file(&artifact).unwrap();
    succeed(command(&self_hosted, &["proof", "update"]));
    assert_eq!(fs::read(&artifact).unwrap(), approved);
    for compiler in compilers {
        succeed(command(compiler, &["proof", "check"]));
        succeed(command(compiler, &["check", "--replay-only"]));
    }

    let dependency = store.join("system/1.0.0/macos/package.proof");
    let mut corrupt = fs::read(&dependency).unwrap();
    corrupt[0] ^= 1;
    fs::write(&dependency, corrupt).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &["proof", "check"]), &["pin mismatch"]);
    }
    for delete in [false, true] {
        if delete {
            fs::remove_file(&dependency).unwrap();
        }
        succeed(command(bootstrap, &["lock"]));
        for compiler in compilers {
            for args in [
                ["proof", "check"],
                ["proof", "update"],
                ["check", "--replay-only"],
            ] {
                assert_rejected(&command(compiler, &args), &["package.proof"]);
            }
        }
        assert_eq!(fs::read(&artifact).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_published_scoped_lemmas() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    for (package, file, before, after) in [
        (
            "byte-map",
            "byte_map.truss",
            "        requires row_rejected(rows, arena, key, used)\n",
            "",
        ),
        (
            "circular-probe",
            "circular_probe.truss",
            "requires home < b.len and marker > 0 and seen <= b.len",
            "requires home < b.len and seen <= b.len",
        ),
    ] {
        let release = library.join(package);
        let author = fixture.0.join(package);
        fs::create_dir(&author).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", file] {
            fs::copy(release.join(name), author.join(name)).unwrap();
        }
        let proof = author.join("package.proof");
        let published = fs::read(&proof).unwrap();
        for compiler in compilers {
            succeed(command(compiler, &author, &["check", "--replay-only"]));
        }
        for compiler in compilers {
            fs::remove_file(&proof).unwrap();
            succeed(command(compiler, &author, &["proof", "update"]));
            let independently_authored = fs::read(&proof).unwrap();
            if package == "byte-map" {
                assert_eq!(independently_authored, published);
            }
            for reader in compilers {
                succeed(command(reader, &author, &["proof", "check"]));
                succeed(command(reader, &author, &["proof", "update"]));
                assert_eq!(fs::read(&proof).unwrap(), independently_authored);
            }
        }
        let original = fs::read_to_string(author.join(file)).unwrap();
        let changed = original.replace(before, after);
        assert_ne!(changed, original);
        fs::write(author.join(file), changed).unwrap();
        let prior = fs::read(&proof).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), prior);
        }
    }

    let circular = library.join("circular-probe");
    let consumer = fixture.0.join("wrapped");
    let contract = consumer.join("packages/truss/collections/circular-probe/1.0.0");
    let provider = consumer.join("packages/truss/collections/circular-probe/inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for name in ["package.truss", "package.proof", "circular_probe.truss"] {
        fs::copy(circular.join(name), contract.join(name)).unwrap();
    }
    for name in [
        "package.truss",
        "package.proof",
        "inline_circular_probe.truss",
    ] {
        fs::copy(circular.join("inline").join(name), provider.join(name)).unwrap();
    }
    for name in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(
            circular.join("tests/wrapped").join(name),
            consumer.join(name),
        )
        .unwrap();
    }
    for compiler in compilers {
        // The wrapped consumer applies the published stopped_before_marker lemma.
        succeed(command(compiler, &consumer, &["run"]));
    }
    let imported = contract.join("package.proof");
    let mut corrupt = fs::read(&imported).unwrap();
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(imported, corrupt).unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &consumer, &["check"]),
            &["package.proof"],
        );
    }
}

#[test]
fn both_compilers_replay_published_http_lemmas() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let network = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/network");
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    for (package, file_name, native_case, before, after) in [
        (
            "http",
            "http.truss",
            "canonical-suffix",
            "and same_bytes(storage, end - count, delimiter, 4 - count, count)",
            "",
        ),
        (
            "http/client/http-one",
            "http_client.truss",
            "first-head",
            "requires same_bytes(storage, used, input, 0, count)",
            "requires same_bytes(storage, used, input, 1, count)",
        ),
    ] {
        let library = network.join(package);
        let author = fixture.0.join("author").join(package);
        fs::create_dir_all(&author).unwrap();
        for file in ["package.truss", "package.lock", file_name] {
            fs::copy(library.join(file), author.join(file)).unwrap();
        }
        let artifact = author.join("package.proof");
        let published = fs::read(library.join("package.proof")).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &author, &["proof", "update"]));
            assert_eq!(fs::read(&artifact).unwrap(), published);
            for reader in compilers {
                succeed(run(reader, &author, &["check", "--replay-only"]));
            }
            fs::remove_file(&artifact).unwrap();
        }
        let source = author.join(file_name);
        let original = fs::read_to_string(&source).unwrap();
        let invalid_window = original.replace(before, after);
        assert_ne!(invalid_window, original);
        fs::write(&source, invalid_window).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!artifact.exists());
        }

        let consumer = fixture.0.join(native_case);
        fs::create_dir(&consumer).unwrap();
        for file in ["package.truss", "package.lock", "main.truss"] {
            fs::copy(
                library.join("tests").join(native_case).join(file),
                consumer.join(file),
            )
            .unwrap();
        }
        compiler_package::copy_dependencies(&consumer);
        for compiler in compilers {
            succeed(run(compiler, &consumer, &["run"]));
        }
        let imported = consumer
            .join("packages/truss/network")
            .join(package)
            .join("1.0.0/package.proof");
        let mut corrupt = published;
        *corrupt.last_mut().unwrap() ^= 1;
        fs::write(imported, corrupt).unwrap();
        succeed(run(bootstrap, &consumer, &["lock"]));
        for compiler in compilers {
            assert_rejected(&run(compiler, &consumer, &["check"]), &["package.proof"]);
        }
    }
}

#[test]
fn both_compilers_replay_published_streaming_utf8_lemmas() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let suite = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/encoding/streaming-utf8");
    let author = fixture.0.join("author");
    fs::create_dir(&author).unwrap();
    for file in ["package.truss", "package.lock", "streaming_utf8.truss"] {
        fs::copy(suite.join(file), author.join(file)).unwrap();
    }
    let proof = author.join("package.proof");
    let published = fs::read(suite.join("package.proof")).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
        for reader in compilers {
            succeed(run(reader, &author, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }

    let source = author.join("streaming_utf8.truss");
    let original = fs::read_to_string(&source).unwrap();
    let bad_witness = original.replace(
        "input[left + 1 + i] >= 128, to_natural(right) - left - 1)",
        "input[left + 1 + i] >= 128, to_natural(end) - left - 1)",
    );
    assert_ne!(bad_witness, original);
    fs::write(&source, bad_witness).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &["proof"]);
        assert!(!proof.exists());
    }

    let consumer = fixture.0.join("scalar-tail");
    fs::create_dir(&consumer).unwrap();
    for entry in fs::read_dir(suite.join("tests/scalar-tail")).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path
            .extension()
            .is_some_and(|extension| extension == "truss")
            || entry.file_name() == "package.lock"
        {
            fs::copy(path, consumer.join(entry.file_name())).unwrap();
        }
    }
    compiler_package::copy_dependencies(&consumer);
    for compiler in compilers {
        succeed(run(compiler, &consumer, &["run"]));
    }
}

#[test]
fn both_compilers_replay_published_block_digest_declaration() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let release = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let author = fixture.0.join("sha256-definition");
    fs::create_dir(&author).unwrap();
    for file in ["package.truss", "package.lock", "sha256_definition.truss"] {
        fs::copy(release.join(file), author.join(file)).unwrap();
    }
    let proof = author.join("package.proof");
    let published = fs::read(release.join("package.proof")).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(args),
        )
    };
    for writer in compilers {
        succeed(run(writer, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
        for reader in compilers {
            succeed(run(reader, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }

    let source = author.join("sha256_definition.truss");
    let original = fs::read_to_string(&source).unwrap();
    let oversized = original.replace("2305843009213693951", "2305843009213693952");
    assert_ne!(oversized, original);
    fs::write(source, oversized).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
        assert!(!proof.exists());
    }
}

#[test]
fn both_compilers_replay_published_layout_free_declarations() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let collections = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    for (package, file, before, after) in [
        (
            "map",
            "map.truss",
            "entries[found.index].key == key",
            "entries[found.index].key == found.value",
        ),
        (
            "scalar-map",
            "scalar_map.truss",
            "old(rows[rows.len - 1].key)",
            "old(rows[result.rows.len].key)",
        ),
        (
            "owning-map",
            "owning_map.truss",
            "Replaced(next, previous) =>",
            "Replaced(next, next) =>",
        ),
    ] {
        let release = collections.join(package);
        let author = fixture.0.join(package);
        fs::create_dir(&author).unwrap();
        for name in ["package.truss", "package.lock", file] {
            fs::copy(release.join(name), author.join(name)).unwrap();
        }
        let proof = author.join("package.proof");
        let published = fs::read(release.join("package.proof")).unwrap();
        let run = |compiler: &Path, args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&author)
                    .args(args),
            )
        };
        for writer in compilers {
            succeed(run(writer, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), published);
            for reader in compilers {
                succeed(run(reader, &["check", "--replay-only"]));
            }
            fs::remove_file(&proof).unwrap();
        }

        let source = author.join(file);
        let original = fs::read_to_string(&source).unwrap();
        let invalid = original.replace(before, after);
        assert_ne!(invalid, original);
        fs::write(source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &["proof", "update"]), &["proof"]);
            assert!(!proof.exists());
        }
    }
}

#[test]
fn both_compilers_replay_checked_induction_and_generic_permutations() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let package = &fixture.0;
    fs::write(
        package.join("package.truss"),
        "package \"example/proof-rules\" {}",
    )
    .unwrap();
    let source = r#"contract Rules {
        function sort<T>(values: &mutable Slice<T>, keys: &mutable Slice<UInt64>) -> Bool
            effects { read(values), write(values), read(keys), write(keys) }
            ensures if result { permuted_pairs(keys, values) } else { unchanged(values) and unchanged(keys) }
            terminates

        model lemma count_down(n: UInt64) {
            requires n <= 64
            ensures n <= n
            decreases n
            proof {
                if 2 < n {
                    let lower = n - 2
                    proof { apply count_down(lower) }
                }
            }
        }
    }"#;
    let module = package.join("rules.truss");
    let proof = package.join("package.proof");
    fs::write(&module, source).unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    let mut evidence = None;
    for writer in compilers {
        succeed(run(writer, &["lock"]));
        succeed(run(writer, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        if let Some(previous) = &evidence {
            assert_eq!(&bytes, previous);
        }
        evidence = Some(bytes);
        for reader in compilers {
            succeed(run(reader, &["proof", "check"]));
            succeed(run(reader, &["check", "--replay-only"]));
        }
        let report = String::from_utf8(succeed(run(writer, &["proof", "inspect"]))).unwrap();
        assert!(report.contains("Rules.count_down"), "{report}");
        fs::remove_file(&proof).unwrap();
    }

    for (before, after) in [
        (
            "keys: &mutable Slice<UInt64>",
            "keys: &mutable Slice<UInt32>",
        ),
        ("count_down(lower)", "count_down(n)"),
        ("requires n <= 64", "requires n == 6"),
        (
            "requires n <= 64\n            ensures n <= n\n            decreases n",
            "requires n <= 64 and n >= 4\n            ensures n <= n\n            decreases to_natural(n) - 4",
        ),
    ] {
        let changed = source.replace(before, after);
        assert_ne!(changed, source);
        fs::write(&module, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &["lock"]));
            assert_rejected(&run(compiler, &["proof", "update"]), &["proof"]);
            assert!(!proof.exists());
        }
    }
}

#[test]
fn both_compilers_replay_published_sort_lemmas() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let package = &fixture.0;
    let module = package.join("sort.truss");
    let proof = package.join("package.proof");
    let source = include_str!("../../../library/collections/sort/sort.truss");
    let published = include_bytes!("../../../library/collections/sort/package.proof");
    fs::write(
        package.join("package.truss"),
        include_bytes!("../../../library/collections/sort/package.truss"),
    )
    .unwrap();
    fs::write(
        package.join("package.lock"),
        include_bytes!("../../../library/collections/sort/package.lock"),
    )
    .unwrap();
    fs::write(&module, source).unwrap();
    let lemmas: Vec<_> = source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("model lemma "))
        .map(|declaration| declaration.split_once('(').unwrap().0)
        .collect();
    assert!(!lemmas.is_empty());
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    for writer in compilers {
        succeed(run(writer, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
        for reader in compilers {
            succeed(run(reader, &["proof", "check"]));
            succeed(run(reader, &["check", "--replay-only"]));
        }
        let report = String::from_utf8(succeed(run(writer, &["proof", "inspect"]))).unwrap();
        let checked: std::collections::BTreeSet<_> = report
            .lines()
            .filter_map(|line| {
                line.strip_prefix("checked public lemma Sort.").or_else(|| {
                    let (name, _) = line.strip_prefix("  Sort.")?.split_once(" (")?;
                    Some(name)
                })
            })
            .collect();
        assert_eq!(checked, lemmas.iter().copied().collect(), "{report}");
        fs::remove_file(&proof).unwrap();
    }

    fs::write(&proof, published).unwrap();
    for (lemma, substitutions) in [
        (
            "byte_heap_same_point",
            &[
                (
                    "row: UInt64, other: UInt64)",
                    "row: UInt64, other: UInt64, second: &Slice<UInt8>)",
                ),
                (
                    "lex_rank(keys, other, bytes)",
                    "lex_rank(keys, other, second)",
                ),
            ][..],
        ),
        (
            "byte_extend_ordered_suffix",
            &[(
                "to_natural(slot) + 1 == suffix",
                "to_natural(slot) + 2 == suffix",
            )],
        ),
        (
            "root_bounds_active",
            &[("(child - 1) / 2", "(child - 1) / 3")],
        ),
        (
            "root_bounds_active",
            &[("count, child, peak)", "count, live, peak)")],
        ),
    ] {
        let start = source.find(&format!("    model lemma {lemma}(")).unwrap();
        let end = start + source[start..].find("\n    }\n").unwrap();
        let mut changed_body = source[start..end].to_owned();
        for (before, after) in substitutions {
            assert!(changed_body.contains(before));
            changed_body = changed_body.replace(before, after);
        }
        let mut changed = source.to_owned();
        changed.replace_range(start..end, &changed_body);
        fs::write(&module, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &["lock"]));
            assert_rejected(&run(compiler, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_scoped_resource_control() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let author = fixture.0.join("owner");
    let contract = author.join("packages/example/endpoint/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/endpoint\" {}\n",
    )
    .unwrap();
    let declaration = r#"enum Status { Ready, Failed(UInt32) }
contract Endpoint {
    opaque resource type Stream

    function failed(code: UInt32) -> Stream terminates
    function status(stream: &Stream) -> Status effects { read(stream) } terminates
    function close(stream: Stream) -> () terminates
}
"#;
    fs::write(contract.join("endpoint.truss"), declaration).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-endpoint" {
    requires Endpoint from "example/endpoint" version "1.0.0"
}
"#,
    )
    .unwrap();
    let origin = r#"implementation InlineEndpoint of Endpoint {
    representation Stream { descriptor: UInt32, state: Status }

    function failed(code: UInt32) -> Stream {
        Stream { descriptor: 4294967295, state: Failed(code) }
    }
    function status(stream: &Stream) -> Status { stream.state }
    function close(stream: Stream) -> () { consume(stream); }
}
"#;
    let source = author.join("inline_endpoint.truss");
    let proof = author.join("package.proof");
    fs::write(&source, origin).unwrap();
    let run = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(root).args(args))
    };
    let mut emitted = None;
    for writer in compilers {
        succeed(run(writer, &contract, &["lock"]));
        succeed(run(writer, &contract, &["proof", "update"]));
        succeed(run(writer, &author, &["lock"]));
        succeed(run(writer, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        if let Some(previous) = &emitted {
            assert_eq!(&bytes, previous);
        }
        for reader in compilers {
            succeed(run(reader, &author, &["check", "--replay-only"]));
        }
        emitted = Some(bytes);
        fs::remove_file(&proof).unwrap();
    }

    let saved = emitted.unwrap();
    fs::write(&proof, &saved).unwrap();
    fs::write(
        &source,
        origin.replace("consume(stream);", "consume(stream); consume(stream);"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["uninitialized"],
        );
        assert_eq!(fs::read(&proof).unwrap(), saved);
    }
}

#[test]
fn both_compilers_replay_two_distinct_foreign_owners() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let library_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let author = fixture.0.join("foreign-pair");
    let contract = author.join("packages/example/foreign-pair/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/foreign-pair\" {}\n",
    )
    .unwrap();
    let declaration = r#"contract ForeignPair {
    opaque resource type Pair
    function create(marker: UInt32) -> Pair effects { host_io }
    function close(pair: Pair) -> () effects { host_io }
}
"#;
    let contract_source = contract.join("contract.truss");
    fs::write(&contract_source, declaration).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/foreign-pair-provider" {
    requires ForeignPair from "example/foreign-pair" version "1.0.0"
    requires TlsBackend from "truss/network/tls-stream/engine/backend" version "1.1.0"
    bind TlsBackend to provider "truss/network/tls-stream/engine/backend/rustls" version "1.1.0"
    requires TcpTurn from "truss/network/tcp/turn" version "1.0.0"
    bind TcpTurn to provider "truss/network/tcp/turn/system" version "1.0.0"
}
"#,
    )
    .unwrap();
    let paired = r#"implementation PairProvider of ForeignPair {
    representation Pair { engine: TlsBackend.Session, marker: UInt32, socket: TcpTurn.Stream }

    function create(marker: UInt32) -> Pair imports E = TlsBackend, N = TcpTurn {
        Pair { engine: E.open(&""), marker: marker, socket: N.idle() }
    }

    function close(pair: Pair) -> () imports E = TlsBackend, N = TcpTurn {
        let mutable owner = pair
        E.close(owner.engine);
        N.close_stream(owner.socket);
    }
}
"#;
    let source = author.join("provider.truss");
    let proof = author.join("package.proof");
    let run = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .env("TRUSS_LIBRARY_ROOT", &library_root)
                .current_dir(root)
                .args(args),
        )
    };
    let replay = |implementation: &str| {
        fs::write(&source, implementation).unwrap();
        for writer in compilers {
            succeed(run(writer, &author, &["proof", "update"]));
            for reader in compilers {
                succeed(run(reader, &author, &["proof", "check"]));
            }
            fs::remove_file(&proof).unwrap();
        }
    };

    succeed(run(compilers[0], &contract, &["lock", "--offline"]));
    succeed(run(compilers[0], &contract, &["proof", "update"]));
    succeed(run(compilers[0], &author, &["lock", "--offline"]));
    let single = paired
        .replace(", socket: TcpTurn.Stream", "")
        .replace(", socket: N.idle()", "")
        .replace("        N.close_stream(owner.socket);\n", "");
    replay(paired);
    replay(&single);

    let duplicate = paired
        .replace("TcpTurn.Stream", "TlsBackend.Session")
        .replace("N.idle()", "E.open(&\"\")")
        .replace("N.close_stream", "E.close");
    fs::write(&source, duplicate).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &["create"]);
        assert!(!proof.exists());
    }

    let private_field = paired.replace(
        "        E.close(owner.engine);",
        "        let handle = owner.engine.handle\n        E.close(owner.engine);",
    );
    fs::write(&source, private_field).unwrap();
    for (compiler, diagnostic) in compilers.into_iter().zip([
        "opaque representation fields are private",
        "unknown local or function",
    ]) {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &[diagnostic]);
        assert!(!proof.exists());
    }

    let loan_declaration = r#"    function ready(pair: &Pair) -> Bool effects { read(pair) }
    function poll(pair: &mutable Pair) -> Bool effects { host_io, read(pair), write(pair) }
}
"#;
    fs::write(
        &contract_source,
        [declaration.strip_suffix("}\n").unwrap(), loan_declaration].concat(),
    )
    .unwrap();
    let loan_operations = r#"
    function ready(pair: &Pair) -> Bool imports E = TlsBackend, N = TcpTurn {
        if pair.marker == 0 or E.configured(&pair.engine) == false { return false }
        match N.state(&pair.socket) {
            TurnConnected => true, TurnIdle => false, TurnConnecting => false,
            TurnAcceptWouldBlock => false, TurnAcceptInterrupted => false, TurnFailed(_) => false,
        }
    }

    function poll(pair: &mutable Pair) -> Bool imports E = TlsBackend, N = TcpTurn {
        pair.marker = 1
        let mutable scratch: [UInt8; 1] = [0; 1]
        if E.call(&mutable pair.engine, 5, &mutable scratch[0..0]).status != 0 { return false }
        match N.advance(&mutable pair.socket) {
            TurnConnected => true, TurnIdle => false, TurnConnecting => false,
            TurnAcceptWouldBlock => false, TurnAcceptInterrupted => false, TurnFailed(_) => false,
        }
    }
}
"#;
    let borrowed = [paired.strip_suffix("}\n").unwrap(), loan_operations].concat();
    succeed(run(compilers[0], &contract, &["proof", "update"]));
    succeed(run(compilers[0], &author, &["lock", "--offline"]));
    replay(&borrowed);
    fs::write(
        &source,
        borrowed.replace("N.state(&pair.socket)", "N.state(&mutable pair.socket)"),
    )
    .unwrap();
    for (compiler, diagnostic) in compilers.into_iter().zip([
        "exclusive borrow requires a mutable record",
        "undeclared effect or conflicting borrow",
    ]) {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &[diagnostic]);
        assert!(!proof.exists());
    }

    let storage = paired
        .replace(
            "socket: TcpTurn.Stream }",
            "socket: TcpTurn.Stream, bytes: Storage<UInt8> }",
        )
        .replace("socket: N.idle() }", "socket: N.idle(), bytes: bytes }")
        .replace(
            "marker: UInt32) -> Pair",
            "marker: UInt32, bytes: Storage<UInt8>) -> Pair",
        );
    fs::write(
        &contract_source,
        declaration.replace(
            "marker: UInt32) -> Pair",
            "marker: UInt32, bytes: Storage<UInt8>) -> Pair",
        ),
    )
    .unwrap();
    fs::write(&source, storage).unwrap();
    succeed(run(compilers[0], &contract, &["proof", "update"]));
    succeed(run(compilers[0], &author, &["lock", "--offline"]));
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["must be released or transferred"],
        );
        assert!(!proof.exists());
    }
}

#[test]
fn both_compilers_replay_direct_call_counts() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("call-count");
    let contract = package.join("packages/example/bump/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/bump\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "example/inline-bump" {
    requires Bump from "example/bump" version "1.0.0"
}"#,
    )
    .unwrap();
    let signature = r#"
contract Bump {
    function step(value: UInt8) -> UInt8
        requires value < 255
        ensures result == to_natural(value) + 1
        terminates
    function check(limit: UInt8) -> UInt8
        ensures result == limit and calls(step) == to_natural(result)
        terminates
    function outer(limit: UInt8) -> UInt8
        ensures result == limit and calls(check) == 1
        terminates
}
"#;
    fs::write(contract.join("bump.truss"), signature).unwrap();
    let source = r#"
implementation InlineBump of Bump {
    function step(value: UInt8) -> UInt8 { value + 1 }
    private function indirect(value: UInt8) -> UInt8
        requires value < 255
        ensures result == to_natural(value) + 1
        terminates
    { step(value) }
    function check(limit: UInt8) -> UInt8 {
        let mutable done: UInt8 = 0
        while done < limit
            invariant done <= limit and calls(step) == to_natural(done)
            decreases to_natural(limit) - to_natural(done)
        {
            indirect(done);
            done = step(done)
        }
        done
    }
    function outer(limit: UInt8) -> UInt8 { check(limit) }
}
"#;
    let body = package.join("inline_bump.truss");
    fs::write(&body, source).unwrap();
    let evidence = package.join("package.proof");
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    succeed(run(bootstrap, &["lock"]));
    succeed(run(bootstrap, &["proof", "update"]));
    let bytes = fs::read(&evidence).unwrap();
    succeed(run(&self_hosted, &["proof", "check"]));
    fs::remove_file(&evidence).unwrap();
    succeed(run(&self_hosted, &["proof", "update"]));
    assert_eq!(fs::read(&evidence).unwrap(), bytes);
    succeed(run(bootstrap, &["proof", "check"]));

    fs::write(
        &body,
        source.replace("done = step(done)", "done = indirect(done)"),
    )
    .unwrap();
    for tool in [bootstrap, self_hosted.as_path()] {
        succeed(run(tool, &["lock"]));
        assert_rejected(
            &run(tool, &["proof", "update"]),
            &["package.proof", "check"],
        );
        assert_eq!(fs::read(&evidence).unwrap(), bytes);
    }
}

#[test]
fn both_compilers_replay_parametric_record_search() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let client = fixture.0.join("client");
    let published = client.join("packages/fixture/scan/1.0.0");
    let declaration = client.join("packages/fixture/search/1.0.0");
    let author = fixture.0.join("author");
    let dependency = author.join("packages/fixture/search/1.0.0");
    for path in [&published, &declaration, &dependency] {
        fs::create_dir_all(path).unwrap();
    }
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    let interface = r#"record Entry<Key, Value, Marker> { value: Value, key: Key }
record Hit<Value> { index: UnsignedWord, value: Value }
record Replaced { index: UnsignedWord, applied: Bool }
contract Search {
    function first<Key: Integer, Value, Marker>(rows: &Slice<Entry<Key, Value, Marker>>, used: UnsignedWord, key: Key)
        -> Option<UnsignedWord> effects { read(rows) }
        ensures match result {
            Some(index) => if index < used and used <= rows.len {
                rows[index].key == key and forall(prior, index, rows[prior].key != key)
            } else { false },
            None => if used <= rows.len { forall(prior, used, rows[prior].key != key) } else { true },
        }
        terminates

    function lookup<Key: Integer, Value: Integer>(rows: &Slice<Entry<Key, Value, Bool>>, used: UnsignedWord, key: Key)
        -> Option<Hit<Value>> effects { read(rows) }
        ensures match result {
            Some(hit) => if hit.index < used and used <= rows.len {
                rows[hit.index].key == key and rows[hit.index].value == hit.value
            } else { false },
            None => if used <= rows.len { forall(prior, used, rows[prior].key != key) } else { true },
        }
        terminates

    function replace<Key: Integer, Value: Integer>(rows: &mutable Slice<Entry<Key, Value, Bool>>,
        used: UnsignedWord, key: Key, value: Value) -> Replaced effects { read(rows), write(rows) }
        ensures if result.applied {
            if result.index < used and used <= rows.len {
                rows[result.index].key == key and rows[result.index].value == value
                    and forall(prior, result.index, rows[prior].key != key)
                    and same_elements_except(rows, result.index)
                    and exists(prior, used, old(rows[prior].key) == key, result.index)
            } else { false }
        } else { unchanged(rows) }
        terminates
}
"#;
    fs::write(
        declaration.join("package.truss"),
        "package \"fixture/search\" {}\n",
    )
    .unwrap();
    fs::write(declaration.join("search.truss"), interface).unwrap();
    succeed(command(bootstrap, &declaration, &["lock"]));
    succeed(command(bootstrap, &declaration, &["proof", "update"]));
    succeed(command(&self_hosted, &declaration, &["proof", "check"]));
    for member in [
        "package.truss",
        "search.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(declaration.join(member), dependency.join(member)).unwrap();
    }
    let manifest = r#"package "fixture/scan" {
    requires Search from "fixture/search" version "1.0.0"
}
"#;
    let implementation = r#"implementation Scan of Search {
    function first<K: Integer, V, Marker>(entries: &Slice<Entry<K, V, Marker>>, used: UnsignedWord, key: K)
        -> Option<UnsignedWord> {
        if used > entries.len { return None }
        let mutable index: UnsignedWord = 0
        while index < used
            invariant index <= used
            invariant forall(prior, index, entries[prior].key != key)
            decreases used - index
        {
            if entries[index].key == key { return Some(index) }
            index = index + 1
        }
        None
    }

    function lookup<K: Integer, V: Integer>(entries: &Slice<Entry<K, V, Bool>>, used: UnsignedWord, key: K)
        -> Option<Hit<V>> {
        match first<K, V, Bool>(entries, used, key) {
            Some(index) => Some(Hit { index: index, value: entries[index].value }),
            None => None,
        }
    }

    function replace<K: Integer, V: Integer>(entries: &mutable Slice<Entry<K, V, Bool>>,
        used: UnsignedWord, key: K, value: V) -> Replaced {
        let fallback = Replaced { index: 0, applied: false }
        match first<K, V, Bool>(&entries, used, key) {
            Some(index) => {
                entries[index] = Entry { value: value, key: key }
                Replaced { index: index, applied: true }
            },
            None => fallback,
        }
    }
}
"#;
    fs::write(author.join("package.truss"), manifest).unwrap();
    fs::write(published.join("package.truss"), manifest).unwrap();
    fs::write(published.join("scan.truss"), implementation).unwrap();
    let source = author.join("scan.truss");
    let evidence = author.join("package.proof");
    fs::write(&source, implementation).unwrap();
    let mut first = None;
    for writer in compilers {
        succeed(command(writer, &author, &["lock"]));
        succeed(command(writer, &author, &["proof", "update"]));
        let emitted = fs::read(&evidence).unwrap();
        assert_eq!(proof_claim_count(&emitted), 3);
        if let Some(prior) = &first {
            assert_eq!(prior, &emitted);
        }
        first = Some(emitted);
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        fs::copy(&evidence, published.join("package.proof")).unwrap();
        fs::copy(author.join("package.lock"), published.join("package.lock")).unwrap();
        fs::remove_file(&evidence).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "record-search-client" {
    requires Search from "fixture/search" version "1.0.0"
    bind Search to provider "fixture/scan" version "1.0.0"
}
"#,
    )
    .unwrap();
    let native = r#"record Payload { flag: Bool, counter: UInt16 }
function main() -> UInt8 imports M = Search {
    let signed: [M.Entry<Int8, Payload, UInt8>; 2] = [
        M.Entry { value: Payload { flag: true, counter: 8 }, key: -3 },
        M.Entry { value: Payload { flag: false, counter: 13 }, key: -3 },
    ]
    match M.first<Int8, Payload, UInt8>(&signed, 2, -3) {
        Some(index) => { if index != 0 { return 1 } },
        None => { return 2 },
    }
    let words: [M.Entry<UInt64, Bool, Int8>; 2] = [
        M.Entry { value: true, key: 0 },
        M.Entry { value: false, key: 18446744073709551615 },
    ]
    match M.first<UInt64, Bool, Int8>(&words, 2, 18446744073709551615) {
        Some(index) => { if index != 1 { return 3 } },
        None => { return 4 },
    }
    match M.first<UInt64, Bool, Int8>(&words, 2, 99) {
        Some(_) => { return 5 },
        None => {},
    }
    let mutable values: [M.Entry<Int8, Int16, Bool>; 2] = [
        M.Entry { value: -61, key: -19 },
        M.Entry { value: 31, key: -19 },
    ]
    match M.lookup<Int8, Int16>(&values, 2, -19) {
        Some(hit) => { if hit.index != 0 or hit.value != -61 { return 6 } },
        None => { return 7 },
    };
    let update = M.replace<Int8, Int16>(&mutable values, 2, -19, -9000)
    if update.applied and update.index == 0 and values[0].value == -9000 and values[1].value == 31 { 0 }
    else { 8 }
}
"#;
    fs::write(client.join("main.truss"), native).unwrap();
    for compiler in compilers {
        succeed(command(compiler, &client, &["lock"]));
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    fs::remove_file(published.join("package.proof")).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &client, &["check"]), &["package.proof"]);
    }
    for (from, to) in [
        ("entries[index].key == key", "entries[index].value == key"),
        (
            "if used > entries.len { return None }",
            "if used > entries.len { }",
        ),
        (
            "let mutable index: UnsignedWord = 0",
            "let mutable index: UnsignedWord = 1",
        ),
        ("decreases used - index", "decreases used"),
        ("&Slice<Entry<K, V, Marker>>", "&Slice<Entry<K, V, K>>"),
        (
            "first<K, V, Bool>(entries, used, key)",
            "first<K, V, K>(entries, used, key)",
        ),
        ("value: entries[index].value", "value: entries[1].value"),
        ("entries[index] = Entry", "entries[1] = Entry"),
    ] {
        assert!(implementation.contains(from));
        fs::write(&source, implementation.replace(from, to)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!evidence.exists());
        }
    }
}

#[test]
fn both_compilers_replay_ranked_model_definitions() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let client = fixture.0.join("consumer");
    let contract = client.join("packages/example/ranked/1.0.0");
    let provider = client.join("packages/example/inline-ranked/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/ranked\" {}\n",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "example/inline-ranked" {
    requires WordCounts from "example/ranked" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join("inline_ranked.truss"),
        r#"implementation InlineRanked of WordCounts {
    function size() -> UInt64 { 7 }
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "ranked-consumer" {
    requires WordCounts from "example/ranked" version "1.0.0"
    bind WordCounts to provider "example/inline-ranked" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports R = WordCounts {
    if R.size() == 7 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    let word_counts = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let (_, definition) = word_counts.split_once("contract WordCounts {").unwrap();
    let (definition, _) = definition
        .split_once("    model predicate key_matches")
        .unwrap();
    let source = format!("contract WordCounts {{\n    function size() -> UInt64\n{definition}}}");
    let module = contract.join("ranked.truss");
    let artifact = contract.join("package.proof");
    fs::write(&module, &source).unwrap();
    let run = |compiler: &Path, path: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(path).args(args))
    };
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(run(writer, &contract, &["lock"]));
        succeed(run(writer, &contract, &["proof", "update"]));
        let bytes = fs::read(&artifact).unwrap();
        assert_eq!(proof_claim_count(&bytes), 2);
        assert_eq!(proof_witness_count(&bytes), 1);
        if !evidence.is_empty() {
            assert_eq!(bytes, evidence);
        }
        evidence = bytes;
        for reader in compilers {
            succeed(run(reader, &contract, &["proof", "check"]));
            succeed(run(reader, &contract, &["check", "--replay-only"]));
        }
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &evidence).unwrap();
    for (old, new) in [
        ("key[length - 1]", "key[length]"),
        (
            "key_fingerprint(key, length - 1)",
            "key_fingerprint(key, length)",
        ),
        ("left == right", "left.len == right.len"),
        (" and 0 < buckets", ""),
    ] {
        let changed = source.replace(old, new);
        assert_ne!(changed, source);
        fs::write(&module, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &contract, &["lock"]));
            assert_rejected(&run(compiler, &contract, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
    }
    fs::write(&module, source).unwrap();
    let provider_contract = provider.join("packages/example/ranked/1.0.0");
    fs::create_dir_all(&provider_contract).unwrap();
    for name in ["package.truss", "ranked.truss", "package.proof"] {
        fs::copy(contract.join(name), provider_contract.join(name)).unwrap();
    }
    succeed(run(compilers[0], &provider, &["lock"]));
    succeed(run(compilers[0], &provider, &["proof", "update"]));
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        assert!(
            !client
                .join("build/aarch64-apple-darwin/.proof-cache")
                .exists()
        );
    }

    fs::write(
        client.join("main.truss"),
        r#"function probe(bytes: &Slice<UInt8>) -> UInt64 imports R = WordCounts effects { read(bytes) } {
    proof { apply R.same_key_home(snapshot(bytes), snapshot(bytes), bytes.len, 1) }
    R.size()
}
function main() -> UInt8 {
    let bytes: [UInt8; 2] = [42, 3]
    if probe(&bytes) == 7 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(compiler, &client, &["build"]));
        let executable = client.join("build/aarch64-apple-darwin/ranked-consumer");
        succeed(bounded_output(&mut Command::new(executable)));
        succeed(run(compiler, &client, &["check", "--replay-only"]));
    }

    let mut corrupt = evidence;
    *corrupt.last_mut().unwrap() ^= 1;
    fs::write(&artifact, corrupt).unwrap();
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &client, &["check", "--replay-only"]),
            &["package.proof"],
        );
    }

    let scoped = fixture.0.join("scoped-ranking");
    fs::create_dir_all(&scoped).unwrap();
    fs::write(
        scoped.join("package.truss"),
        "package \"example/scoped-ranking\" {}\n",
    )
    .unwrap();
    let entry = word_counts.lines().next().unwrap();
    let mut source = format!("{entry}\ncontract WordCounts {{\n    function anchor() -> UInt64\n");
    for member in [
        "function key_fingerprint",
        "predicate bucket_equals",
        "predicate bucket_occupied",
        "predicate marker_reached",
        "predicate marker_reachable",
        "predicate row_home_matches",
        "predicate row_placement",
        "predicate row_indexed",
        "predicate rows_indexed",
        "lemma complete_index",
    ] {
        let name = format!("    model {member}(");
        let (_, declaration) = word_counts.split_once(&name).unwrap();
        let (declaration, _) = declaration.split_once("\n    }\n").unwrap();
        source.push_str(&name);
        source.push_str(declaration);
        source.push_str("\n    }\n");
    }
    source.push_str("}\n");
    let module = scoped.join("counts.truss");
    let artifact = scoped.join("package.proof");
    fs::write(&module, &source).unwrap();
    let mut expected = None;
    for writer in compilers {
        succeed(run(writer, &scoped, &["lock"]));
        succeed(run(writer, &scoped, &["proof", "update"]));
        let bytes = fs::read(&artifact).unwrap();
        assert_eq!(proof_claim_count(&bytes), 2);
        assert_eq!(proof_witness_count(&bytes), 5);
        for reader in compilers {
            succeed(run(reader, &scoped, &["proof", "check"]));
            succeed(run(reader, &scoped, &["check", "--replay-only"]));
        }
        if let Some(expected) = &expected {
            assert_eq!(expected, &bytes);
        }
        expected = Some(bytes);
        fs::remove_file(&artifact).unwrap();
    }
    let expected = expected.unwrap();
    fs::write(&artifact, &expected).unwrap();
    for (before, after) in [
        ("rows[used].length), buckets.len)", "rows[used].length), 1)"),
        ("requires length <= key.len", "requires length < key.len"),
    ] {
        let changed = source.replace(before, after);
        assert_ne!(source, changed);
        fs::write(&module, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &scoped, &["lock"]));
            assert_rejected(&run(compiler, &scoped, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(&artifact).unwrap(), expected);
        }
    }

    let published =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/word-counts");
    let release = fixture.0.join("word-counts-release");
    fs::create_dir(&release).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "word_counts.truss",
    ] {
        fs::copy(published.join(name), release.join(name)).unwrap();
    }
    let evidence = fs::read(release.join("package.proof")).unwrap();
    assert_eq!(proof_claim_count(&evidence), 30);
    for compiler in compilers {
        succeed(run(compiler, &release, &["check", "--replay-only"]));
        assert_eq!(fs::read(release.join("package.proof")).unwrap(), evidence);
    }
}

#[test]
fn both_compilers_replay_guarded_sequence_lemmas() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let client = fixture.0.join("client");
    let contract = client.join("packages/example/guarded-counts/1.0.0");
    let provider = client.join("packages/example/inline-guarded-counts/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let word_counts = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let record = word_counts.lines().next().unwrap();
    let mut source = format!("{record}\ncontract WordCounts {{\n    function anchor() -> UInt64\n");
    for member in [
        "predicate key_matches",
        "predicate rejected_row",
        "predicate key_absent",
        "predicate row_key_span",
        "predicate distinct_row_keys",
        "predicate unique_row",
        "predicate rows_unique",
        "lemma key_window_equality",
        "lemma reverse_key_window_equality",
        "lemma retain_key_window_difference",
        "lemma rejection_excludes_key",
        "predicate preserved_key_fields",
        "predicate preserved_bytes",
        "lemma retain_key_window",
        "lemma retain_distinct_row_keys",
        "lemma retain_unique_row",
        "lemma append_key_absence",
        "lemma appended_key_is_distinct",
        "lemma new_row_is_unique",
        "lemma append_unique_row",
    ] {
        let name = format!("    model {member}(");
        let (_, declaration) = word_counts.split_once(&name).unwrap();
        let (declaration, _) = declaration.split_once("\n    }\n").unwrap();
        source.push_str(&name);
        source.push_str(declaration);
        source.push_str("\n    }\n");
    }
    source.push_str("}\n");

    let module = contract.join("guarded_counts.truss");
    let artifact = contract.join("package.proof");
    fs::write(
        contract.join("package.truss"),
        "package \"example/guarded-counts\" {}\n",
    )
    .unwrap();
    fs::write(&module, &source).unwrap();
    let run = |compiler: &Path, path: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(path).args(args))
    };
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(run(writer, &contract, &["lock"]));
        succeed(run(writer, &contract, &["proof", "update"]));
        let bytes = fs::read(&artifact).unwrap();
        assert_eq!(proof_claim_count(&bytes), 11);
        if !evidence.is_empty() {
            assert_eq!(bytes, evidence);
        }
        evidence = bytes;
        for reader in compilers {
            succeed(run(reader, &contract, &["proof", "check"]));
            succeed(run(reader, &contract, &["check", "--replay-only"]));
        }
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &evidence).unwrap();
    for (before, after) in [
        ("[byte] != key[byte]", "[byte] == key[byte]"),
        (
            "[i] == key[i], byte))",
            "[i] == key[i], to_natural(byte) + 1))",
        ),
        ("        requires rejected_row(rows, bytes, key, at)\n", ""),
        (
            "using(rejection_excludes_key(rows, bytes, key, row))",
            "using(rejection_excludes_key(rows, bytes, key, to_natural(row) + 1))",
        ),
        (
            "to_natural(before_rows[row].offset) + byte))",
            "to_natural(before_rows[row].offset) + byte + 1))",
        ),
        (
            "row == before_rows.len\n                    and key_matches",
            "row == before_rows.len + 1\n                    and key_matches",
        ),
    ] {
        let changed = source.replace(before, after);
        assert_ne!(changed, source);
        fs::write(&module, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &contract, &["lock"]));
            assert_rejected(&run(compiler, &contract, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
    }
    fs::write(&module, &source).unwrap();

    fs::write(
        provider.join("package.truss"),
        r#"package "example/inline-guarded-counts" {
    requires WordCounts from "example/guarded-counts" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join("inline_counts.truss"),
        r#"implementation InlineCounts of WordCounts {
    function anchor() -> UInt64 { 7 }
}
"#,
    )
    .unwrap();
    let provider_contract = provider.join("packages/example/guarded-counts/1.0.0");
    fs::create_dir_all(&provider_contract).unwrap();
    for name in ["package.truss", "guarded_counts.truss", "package.proof"] {
        fs::copy(contract.join(name), provider_contract.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "guarded-counts-client" {
    requires WordCounts from "example/guarded-counts" version "1.0.0"
    bind WordCounts to provider "example/inline-guarded-counts" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        "function main() -> UInt8 { 0 }\n",
    )
    .unwrap();
    succeed(run(compilers[0], &provider, &["lock"]));
    succeed(run(compilers[0], &provider, &["proof", "update"]));
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["check", "--replay-only"]));
    }
    *evidence.last_mut().unwrap() ^= 1;
    fs::write(&artifact, evidence).unwrap();
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &client, &["check", "--replay-only"]),
            &["package.proof"],
        );
    }
}
#[test]
fn both_compilers_replay_structural_storage_owner_flow() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let author = fixture.0.join("author");
    let contract = author.join("packages/example/storage-flow/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let word_counts = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let (records, _) = word_counts.split_once("contract WordCounts {").unwrap();
    let (_, clauses) = word_counts
        .split_once("    function collect(table:")
        .unwrap();
    let clauses = clauses.split_once("    function close(table:").unwrap().0;
    let close = "    function close(table: Counts) -> () effects { host_io }";
    let contract_source = format!(
        "{records}contract WordCounts {{\n    function collect(table:{clauses}{close}\n}}\n"
    );
    fs::write(
        contract.join("package.truss"),
        "package \"example/storage-flow\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("counts.truss"), &contract_source).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/storage-flow-impl" {
    requires WordCounts from "example/storage-flow" version "1.0.0"
}
"#,
    )
    .unwrap();
    let linear =
        include_str!("../../../library/collections/word-counts/linear/linear_word_counts.truss");
    let mut implementation = "implementation LinearWordCounts of WordCounts {\n".to_string();
    for name in ["collect", "close"] {
        let anchor = format!("    function {name}(table:");
        let (_, source) = linear.split_once(&anchor).unwrap();
        let (source, _) = source.split_once("\n    }\n").unwrap();
        implementation.push_str(&anchor);
        implementation.push_str(source);
        implementation.push_str("\n    }\n");
    }
    implementation.push_str("}\n");
    let source = author.join("implementation.truss");
    fs::write(&source, &implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    let artifact = author.join("package.proof");
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(run(writer, &author, &["lock"]));
        succeed(run(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&artifact).unwrap();
        assert_eq!(proof_inventory(&evidence), (2, 0));
        if !expected.is_empty() {
            assert_eq!(expected, evidence);
        }
        for reader in compilers {
            succeed(run(reader, &author, &["proof", "check"]));
            succeed(run(reader, &author, &["check", "--replay-only"]));
        }
        expected = evidence;
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &expected).unwrap();

    // Keeping the returned field types equal makes the wrong provenance
    // type-correct. A fresh authoring attempt must still detect the swap.
    fs::write(
        contract.join("counts.truss"),
        contract_source.replace("Storage<CountEntry>", "Storage<UInt8>"),
    )
    .unwrap();
    let swapped = implementation.replace(
        "entries: table.rows, bytes: table.bytes",
        "entries: table.bytes, bytes: table.rows",
    );
    assert_ne!(swapped, implementation);
    fs::write(&source, swapped).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &author, &["lock"]));
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &["proof"]);
        assert_eq!(fs::read(&artifact).unwrap(), expected);
    }
}
#[test]
fn both_compilers_replay_immutable_loop_lemmas() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    let write = |dir: &Path, manifest: &str, source: &str| {
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("package.truss"), manifest).unwrap();
        fs::write(dir.join("body.truss"), source).unwrap();
    };
    let published = |owner: &Path, roots: u32| {
        let artifact = owner.join("package.proof");
        let mut expected = Vec::new();
        for writer in compilers {
            succeed(run(writer, owner, &["lock"]));
            succeed(run(writer, owner, &["proof", "update"]));
            let actual = fs::read(&artifact).unwrap();
            assert_eq!(proof_claim_count(&actual), 1);
            assert_eq!(proof_witness_count(&actual), roots);
            if !expected.is_empty() {
                assert_eq!(expected, actual);
            }
            for reader in compilers {
                succeed(run(reader, owner, &["proof", "check"]));
                succeed(run(reader, owner, &["check", "--replay-only"]));
            }
            expected = actual;
            fs::remove_file(&artifact).unwrap();
        }
        fs::write(&artifact, &expected).unwrap();
        expected
    };

    let owner = fixture.0.join("records");
    let contract = owner.join("packages/example/borrowed-facts/1.0.0");
    let word_counts = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let mut source = format!(
        "{}\ncontract BorrowedFacts {{\n",
        word_counts.lines().next().unwrap()
    );
    for member in ["predicate rejected_row", "lemma extend_row_rejections"] {
        let marker = format!("    model {member}(");
        let (_, declaration) = word_counts.split_once(&marker).unwrap();
        source.push_str(&marker);
        source.push_str(declaration.split_once("\n    }\n").unwrap().0);
        source.push_str("\n    }\n");
    }
    source.push_str(r#"
    function reviewed_prefix(rows: &Slice<CountEntry>, bytes: &Slice<UInt8>, key: &Slice<UInt8>, limit: UInt64, chosen: UInt64)
        -> UInt64 effects { read(rows), read(bytes), read(key) }
        requires limit <= rows.len
        requires chosen < rows.len
        requires forall(row, rows.len, rejected_row(snapshot(rows), snapshot(bytes), snapshot(key), row))
        ensures result == rows[chosen].count and forall(row, limit, rejected_row(snapshot(rows), snapshot(bytes), snapshot(key), row))
        terminates
}
"#);
    write(
        &contract,
        "package \"example/borrowed-facts\" {}\n",
        &source,
    );
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    succeed(run(&stage_one, &contract, &["proof", "check"]));
    let body = r#"implementation Reviewed of BorrowedFacts {
    function reviewed_prefix(rows: &Slice<CountEntry>, bytes: &Slice<UInt8>, key: &Slice<UInt8>, limit: UInt64, chosen: UInt64)
        -> UInt64 {
        let selected = rows[chosen]
        let mutable index: UInt64 = 0
        while index < limit
            invariant index <= limit
            invariant forall(row, index, rejected_row(snapshot(rows), snapshot(bytes), snapshot(key), row))
            decreases limit - index
        {
            let entry = rows[index]
            let measured = entry.length
            proof {
                assert measured == rows[index].length
                assert entry.offset == rows[index].offset
                assert instantiate(row, rows.len,
                    rejected_row(snapshot(rows), snapshot(bytes), snapshot(key), row), index)
                apply extend_row_rejections(snapshot(rows), snapshot(bytes), snapshot(key), index)
            }
            index = index + 1
        }
        proof { assert index == limit }
        selected.count
    }
}
"#;
    write(
        &owner,
        r#"package "example/borrowed-facts-impl" {
    requires BorrowedFacts from "example/borrowed-facts" version "1.0.0"
}
"#,
        body,
    );
    let expected = published(&owner, 4);
    for (before, after) in [
        ("selected.count", "selected.length"),
        (
            "measured == rows[index].length",
            "measured == rows[index].count",
        ),
        (
            "let selected = rows[chosen]",
            "let selected = rows[chosen + 1]",
        ),
        ("let entry = rows[index]", "let entry = rows[limit]"),
        (
            "snapshot(key), index)",
            "snapshot(key), to_natural(index) + 1)",
        ),
        ("index = index + 1", "index = index + 2"),
        ("invariant index <= limit", "invariant index < limit"),
        (
            "snapshot(bytes), snapshot(key), index)",
            "snapshot(key), snapshot(bytes), index)",
        ),
    ] {
        let changed = body.replace(before, after);
        assert_ne!(changed, body);
        fs::write(owner.join("body.truss"), changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(&run(compiler, &owner, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(owner.join("package.proof")).unwrap(), expected);
        }
    }

    let client = fixture.0.join("client");
    let packages = client.join("packages");
    let author = packages.join("example/inline-byte-loop/1.0.0");
    let declaration = packages.join("example/byte-loop/1.0.0");
    let bytes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/bytes");
    for (directory, coordinate, source) in [
        (".", "memory/bytes", "bytes.truss"),
        ("inline", "memory/bytes/inline", "inline_bytes.truss"),
    ] {
        for install in [&author.join("packages"), &packages] {
            let destination = install.join("truss").join(coordinate).join("1.0.0");
            fs::create_dir_all(&destination).unwrap();
            for member in ["package.truss", "package.lock", "package.proof", source] {
                fs::copy(bytes.join(directory).join(member), destination.join(member)).unwrap();
            }
        }
    }
    let manifest = "package \"example/byte-loop\" {}\n";
    let source = r#"record Row { length: UInt64, count: UInt64 }

contract ByteLoop {
    function projected(rows: &Slice<Row>, input: &Slice<UInt8>, key: UInt8)
        -> UInt64 effects { read(rows), read(input) }
        requires 0 < rows.len
        requires forall(index, input.len, input[index] != key)
        ensures result == rows[0].count
        terminates
}
"#;
    write(&declaration, manifest, source);
    write(
        &author.join("packages/example/byte-loop/1.0.0"),
        manifest,
        source,
    );
    write(
        &author,
        r#"package "example/inline-byte-loop" {
    requires ByteLoop from "example/byte-loop" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
        r#"implementation InlineByteLoop of ByteLoop {
    function projected(rows: &Slice<Row>, input: &Slice<UInt8>, key: UInt8) -> UInt64 imports B = Bytes {
        let selected = rows[0]
        let mutable index: UInt64 = 0
        while index < input.len
            invariant index <= input.len
            decreases input.len - index
        {
            proof {
                apply B.absent_byte_at(input, key, index)
                assert selected.length == rows[0].length
            }
            index = index + 1
        }
        selected.count
    }
}
"#,
    );
    published(&author, 1);

    write(
        &client,
        r#"package "actual-loop-client" {
    requires ByteLoop from "example/byte-loop" version "1.0.0"
    bind ByteLoop to provider "example/inline-byte-loop" version "1.0.0"
}
"#,
        r#"function main() -> UInt8 imports L = ByteLoop {
    let rows: [L.Row; 1] = [L.Row { length: 1, count: 42 }; 1]
    let input: [UInt8; 1] = [7]
    let value = L.projected(&rows[0..1], &input[0..1], 31)
    if value == 42 { 0 } else { 3 }
}
"#,
    );
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(compiler, &client, &["run"]));
    }
    let evidence = author.join("packages/truss/memory/bytes/1.0.0/package.proof");
    let mut corrupt = fs::read(&evidence).unwrap();
    corrupt.push(0);
    fs::write(evidence, corrupt).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &author, &["lock"]));
        assert_rejected(&run(compiler, &author, &["proof", "check"]), &["proof"]);
    }
}

#[test]
fn both_compilers_replay_fixed_width_fold_prefixes() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/digest-words/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/digest-words\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("digest_words.truss"),
        r#"contract DigestWords {
    function emit(output: &mutable Slice<UInt8>, chain: &Slice<UInt32>) -> ()
        effects { write(output), read(chain) }
        requires output.len == 32 and chain.len == 8
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-digest-words" {
    requires DigestWords from "example/digest-words" version "1.0.0"
}
"#,
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let sha = fs::read_to_string(library.join("inline/inline_sha256_definition.truss")).unwrap();
    let start = sha.find("    private function encode_big_endian(").unwrap();
    let end = sha.find("    private function write_padding(").unwrap();
    let implementation = format!(
        "implementation InlineDigestWords of DigestWords {{\n\
         const DIGEST_BYTES: UnsignedWord = 32\n\
         function emit(output: &mutable Slice<UInt8>, chain: &Slice<UInt32>) -> () {{ emit_digest(output, chain) }}\n{}}}\n",
        &sha[start..end],
    );
    let source = author.join("inline_digest_words.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let written = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&written, expected);
        }
        canonical = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();
    let client = fixture.0.join("client");
    for (package, release, body) in [
        ("digest-words", &interface, "digest_words.truss"),
        ("inline-digest-words", &author, "inline_digest_words.truss"),
    ] {
        let target = client.join("packages/example").join(package).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(release.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/compare-digest-words" {
    requires DigestWords from "example/digest-words" version "1.0.0"
    bind DigestWords to provider "example/inline-digest-words" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports D = DigestWords {
    let input: [UInt32; 8] = [0, 1, 4294967295, 2147483648, 305419896, 2271560481, 2882400001, 270544960]
    let mutable output: [UInt8; 32] = [21; 32]
    let expected: [UInt8; 32] = [0, 0, 0, 0, 0, 0, 0, 1, 255, 255, 255, 255, 128, 0, 0, 0,
        18, 52, 86, 120, 135, 101, 67, 33, 171, 205, 239, 1, 16, 32, 48, 64]
    D.emit(&mutable output, &input)
    let mutable index: UInt64 = 0
    while index < output.len {
        if output[index] != expected[index] { return 1 }
        index = index + 1
    }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    for (from, to) in [
        ("UInt64(chain[word])", "UInt64(chain[0])"),
        (
            "            word = word + 1",
            "            if word > 0 { output[0] = 255 }\n            word = word + 1",
        ),
    ] {
        assert!(implementation.contains(from));
        fs::write(&source, implementation.replace(from, to)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "emit_digest"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_published_generic_allocation_calls() {
    let fixture = Fixture::new();
    let compilers = [
        PathBuf::from(env!("CARGO_BIN_EXE_truss")),
        fixture.stage_one(),
    ];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let declaration = "packages/truss/memory/owned-buffer/1.0.0";
    let implementation = "packages/truss/memory/owned-buffer/inline/1.0.0";
    let vector = [
        ("collections/vec", "collections/vec", "vec.truss"),
        (
            "collections/vec/inline",
            "collections/vec/inline",
            "inline_vec.truss",
        ),
    ];
    for root in [&author, &client] {
        for (name, release, source) in vector {
            let target = root.join("packages/truss").join(name).join("1.0.0");
            fs::create_dir_all(&target).unwrap();
            for file in [source, "package.truss", "package.lock", "package.proof"] {
                fs::copy(library.join(release).join(file), target.join(file)).unwrap();
            }
        }
    }

    let owned = library.join("memory/owned-buffer");
    let interface = fs::read_to_string(owned.join("owned_buffer.truss")).unwrap();
    let interface = format!(
        "{}\n}}\n",
        &interface[interface.find("contract OwnedBuffer").unwrap()
            ..interface.find("\n\n    function extend(").unwrap()]
    );
    let declaration_root = author.join(declaration);
    fs::create_dir_all(&declaration_root).unwrap();
    fs::write(declaration_root.join("owned_buffer.truss"), interface).unwrap();
    fs::copy(
        owned.join("package.truss"),
        declaration_root.join("package.truss"),
    )
    .unwrap();
    let provider = owned.join("inline");
    let source = fs::read_to_string(provider.join("inline_owned_buffer.truss")).unwrap();
    let source = format!(
        "{}\n{}\n}}\n",
        source.lines().next().unwrap(),
        &source[source.find("    function empty").unwrap()
            ..source.find("\n\n    private function").unwrap()]
    );
    let body = author.join("inline_owned_buffer.truss");
    fs::write(&body, &source).unwrap();
    fs::copy(provider.join("package.truss"), author.join("package.truss")).unwrap();
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let bootstrap = &compilers[0];
    succeed(command(bootstrap, &declaration_root, &["lock"]));
    succeed(command(bootstrap, &declaration_root, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in &compilers {
        succeed(command(compiler, &author, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        if let Some(expected) = &canonical {
            assert_eq!(&authored, expected);
        }
        for reader in &compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        canonical = Some(authored);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();

    for (release, target, file) in [
        (&declaration_root, declaration, "owned_buffer.truss"),
        (&author, implementation, "inline_owned_buffer.truss"),
    ] {
        let target = client.join(target);
        fs::create_dir_all(&target).unwrap();
        for file in [file, "package.truss", "package.lock", "package.proof"] {
            fs::copy(release.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/import-allocating-wrapper" {
    requires OwnedBuffer from "truss/memory/owned-buffer" version "1.0.0"
    bind OwnedBuffer to provider "truss/memory/owned-buffer/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports B = OwnedBuffer effects { host_io } {
    let empty = match B.empty(8) {
        Error(_) => { return 1 },
        Success(owner) => owner,
    }
    let correct = empty.len == 0 and empty.capacity == 8
    release_storage(empty)
    if correct == false { return 2 }
    match B.empty(9223372036854775808) {
        Error(reason) => match reason { SizeOverflow => 0, OutOfMemory => 3 },
        Success(owner) => { release_storage(owner); 4 },
    }
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in &compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }

    let changed = source.replace(
        "V.with_capacity<UInt8>(capacity)",
        "V.with_capacity<UInt8>(capacity - 1)",
    );
    assert_ne!(changed, source);
    fs::write(&body, changed).unwrap();
    for compiler in &compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "empty"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    fs::write(&body, source).unwrap();
    let imported = author.join("packages/truss/collections/vec/inline/1.0.0/package.proof");
    let mut tampered = fs::read(&imported).unwrap();
    *tampered.last_mut().unwrap() ^= 1;
    fs::write(imported, tampered).unwrap();
    succeed(command(bootstrap, &author, &["lock"]));
    for compiler in &compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "check"]),
            &["package.proof"],
        );
    }
}
#[test]
fn both_compilers_replay_readonly_calls_and_tagged_results() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    let populate = |dir: &Path, manifest: &str, source: &str| {
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("package.truss"), manifest).unwrap();
        fs::write(dir.join("loop.truss"), source).unwrap();
    };

    let client = fixture.0.join("client");
    let packages = client.join("packages");
    let owner = packages.join("example/inline-byte-loop/1.0.0");
    let local = owner.join("packages");
    let published = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/bytes");
    for (folder, package, source) in [
        (".", "memory/bytes", "bytes.truss"),
        ("inline", "memory/bytes/inline", "inline_bytes.truss"),
    ] {
        for root in [&local, &packages] {
            let dir = root.join("truss").join(package).join("1.0.0");
            fs::create_dir_all(&dir).unwrap();
            for name in ["package.truss", "package.lock", "package.proof", source] {
                fs::copy(published.join(folder).join(name), dir.join(name)).unwrap();
            }
        }
    }
    let contract = r#"record Hit { point: UInt64, end: UInt64 }

contract ByteLoop {
    function prefix_length(source: &Slice<UInt8>, pattern: &Slice<UInt8>, marker: UInt8)
        -> Option<Hit> effects { read(source), read(pattern) }
        requires pattern.len <= source.len
        requires forall(index, pattern.len, pattern[index] != marker)
        ensures match result {
            Some(hit) => if hit.point < pattern.len {
                hit.end == pattern.len and same_bytes(source, 0, pattern, 0, hit.point)
                    and source[hit.point] != pattern[hit.point]
            } else { false },
            None => same_bytes(source, 0, pattern, 0, pattern.len),
        }
        terminates
}
"#;
    let manifest = "package \"example/byte-loop\" {}\n";
    populate(&local.join("example/byte-loop/1.0.0"), manifest, contract);
    populate(
        &packages.join("example/byte-loop/1.0.0"),
        manifest,
        contract,
    );
    let provider = r#"implementation InlineByteLoop of ByteLoop {
    function prefix_length(source: &Slice<UInt8>, pattern: &Slice<UInt8>, marker: UInt8) -> Option<Hit> imports B = Bytes {
        let matched = B.matching_prefix(source, 0, pattern)
        let mutable index: UInt64 = 0
        while index < pattern.len
            invariant index <= pattern.len
            decreases pattern.len - index
        {
            proof {
                apply B.absent_byte_at(pattern, marker, index)
                assert pattern[index] != marker
            }
            index = index + 1
        }
        if matched < pattern.len {
            Some(Hit { point: matched, end: pattern.len })
        } else {
            proof { assert matched == pattern.len }
            None
        }
    }
}
"#;
    populate(
        &owner,
        r#"package "example/inline-byte-loop" {
    requires ByteLoop from "example/byte-loop" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
        provider,
    );
    let mut expected = Vec::new();
    let artifact = owner.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let candidate = fs::read(&artifact).unwrap();
        assert_eq!(proof_inventory(&candidate), (1, 1));
        if !expected.is_empty() {
            assert_eq!(candidate, expected);
        }
        expected = candidate;
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &expected).unwrap();

    fs::write(
        client.join("package.truss"),
        r#"package "tagged-native" {
    requires ByteLoop from "example/byte-loop" version "1.0.0"
    bind ByteLoop to provider "example/inline-byte-loop" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports L = ByteLoop {
    let source: [UInt8; 2] = [7, 9]
    let pattern: [UInt8; 2] = [7, 10]
    match L.prefix_length(&source[0..2], &pattern[0..2], 42) {
        Some(hit) => { if hit.point != 1 or hit.end != 2 { return 3 } },
        None => { return 4 },
    }
    match L.prefix_length(&source[0..2], &source[0..2], 42) {
        Some(_) => 5,
        None => 0,
    }
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(compiler, &client, &["run"]));
    }

    for (before, after) in [
        (
            "matching_prefix(source, 0, pattern)",
            "matching_prefix(source, 1, pattern)",
        ),
        (
            "matching_prefix(source, 0, pattern)",
            "matching_prefix(pattern, 0, pattern)",
        ),
        (
            "point: matched, end: pattern.len",
            "point: matched, end: source.len",
        ),
        ("Some(Hit { point: matched, end: pattern.len })", "None"),
    ] {
        let mutated = provider.replace(before, after);
        assert_ne!(provider, mutated);
        fs::write(owner.join("loop.truss"), mutated).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(&run(compiler, &owner, &["proof", "update"]), &["proof"]);
            assert_eq!(fs::read(&artifact).unwrap(), expected);
        }
    }
    fs::write(owner.join("loop.truss"), provider).unwrap();
    let callee = local.join("truss/memory/bytes/inline/1.0.0/package.proof");
    let mut broken = fs::read(&callee).unwrap();
    broken.push(0);
    fs::write(callee, broken).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &owner, &["lock"]));
        assert_rejected(&run(compiler, &owner, &["proof", "update"]), &["proof"]);
        assert_eq!(fs::read(&artifact).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_exact_ordered_block_history() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/checked-history/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/checked-history\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("history.truss"),
        r#"contract CheckedHistory {
    function run(message: &Slice<UInt8>) -> UInt8
        effects { read(message) }
        requires message.len == 128
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-history" {
    requires CheckedHistory from "example/checked-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let sha = fs::read_to_string(library.join("inline/inline_sha256_definition.truss")).unwrap();
    let seed = sha.find("        let seed: [UInt32; 8]").unwrap();
    let blocks = sha.find("        let blocks = message.len").unwrap();
    let methods = sha.find("    private function load_word(").unwrap();
    let encoder = sha.find("    private function encode_big_endian(").unwrap();
    let start = &sha[seed..blocks];
    let implementation = format!(
        r#"implementation InlineHistory of CheckedHistory {{
    const BLOCK_BYTES: UnsignedWord = 64
    const WORD_MODULUS: UnsignedWord = 4294967296

    function run(message: &Slice<UInt8>) -> UInt8 {{
{start}        checked_blocks(&mutable chain, &seed, message, 2)
        UInt8(chain[0] modulo 256)
    }}

    private function checked_blocks(chain: &mutable Slice<UInt32>, seed: &Slice<UInt32>, message: &Slice<UInt8>, blocks: UInt64) -> ()
        effects {{ read(chain), write(chain), read(seed), read(message) }}
        requires chain.len == 8 and seed.len == 8 and BLOCK_BYTES * blocks <= message.len
        requires block_history(compress, chain, seed, message, 0, BLOCK_BYTES, 0)
        ensures block_history(compress, chain, seed, message, blocks, BLOCK_BYTES, 0)
        terminates
    {{
        let mutable done: UInt64 = 0
        while done < blocks
            invariant done <= blocks
            invariant block_history(compress, chain, seed, message, done, BLOCK_BYTES, 0)
            decreases blocks - done
        {{
            let start = BLOCK_BYTES * done
            compress(chain, &message[start..start + BLOCK_BYTES])
            done = done + 1
        }}
    }}

{}}}
"#,
        &sha[methods..encoder],
    );
    let source = author.join("inline_history.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&bytes, expected);
        }
        canonical = Some(bytes);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();

    let client = fixture.0.join("client");
    for (coordinate, publication, body) in [
        ("checked-history", &interface, "history.truss"),
        ("inline-history", &author, "inline_history.truss"),
    ] {
        let installed = client
            .join("packages/example")
            .join(coordinate)
            .join("1.0.0");
        fs::create_dir_all(&installed).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(publication.join(file), installed.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/compression-history" {
    requires CheckedHistory from "example/checked-history" version "1.0.0"
    bind CheckedHistory to provider "example/inline-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let mut padded: Vec<u8> = (0..56)
        .map(|index| ((index * 3 + 77) % 123) as u8)
        .collect();
    padded.push(128);
    padded.resize(120, 0);
    padded.extend_from_slice(&448_u64.to_be_bytes());
    let literal = padded
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    // The fourth byte of SHA-256 of the unpadded 56-byte input.
    let expected = 40;
    fs::write(
        client.join("main.truss"),
        format!(
            "function main() -> UInt8 imports C = CheckedHistory {{\n\
             let padded: [UInt8; 128] = [{literal}]\n\
             if C.run(&padded) == {expected} {{ return 0 }}\n1\n}}\n"
        ),
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    let chain = &start[start.find("        let mutable chain").unwrap()..];
    for (before, after) in [
        (
            "compress(chain, &message[start..start + BLOCK_BYTES])",
            "compress(chain, &message[0..BLOCK_BYTES])".to_string(),
        ),
        (chain, chain.replacen("1779033703", "0", 1)),
        (
            "            done = done + 1",
            "            chain[0] = 0\n            done = done + 1".to_string(),
        ),
    ] {
        assert!(implementation.contains(before));
        fs::write(&source, implementation.replace(before, &after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_joined_sha_transcripts() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/concat/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/concat\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("concat.truss"),
        r#"contract Concat {
    function run(message: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
        effects { read(message), write(output) }
        requires message.len == 120 and output.len == 32
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-concat" {
    requires Concat from "example/concat" version "1.0.0"
}
"#,
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let sha = fs::read_to_string(library.join("inline/inline_sha256_definition.truss")).unwrap();
    let seed = sha.find("        let seed: [UInt32; 8]").unwrap();
    let blocks = sha.find("        let blocks = message.len").unwrap();
    let methods = sha.find("    private function load_word(").unwrap();
    let start = &sha[seed..blocks];
    let implementation = format!(
        r#"implementation InlineConcat of Concat {{
    const BLOCK_BYTES: UnsignedWord = 64
    const WORD_MODULUS: UnsignedWord = 4294967296
    const DIGEST_BYTES: UnsignedWord = 32
    const COUNT_BYTES: UnsignedWord = 8
    const MAX_MESSAGE_BYTES: UnsignedWord = 2305843009213693951

    function run(message: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> () {{
{start}        checked_blocks(&mutable chain, &seed, message, 1)
        let mutable padding: [UInt8; 128] = [0; 128]
        let extra = write_padding(&mutable padding, &message[64..message.len], message.len)
        compress_padding(&mutable chain, &seed, message, &padding, 1, extra)
        emit_digest(output, &chain)
    }}

    private function checked_blocks(chain: &mutable Slice<UInt32>, seed: &Slice<UInt32>, message: &Slice<UInt8>, blocks: UInt64) -> ()
        effects {{ read(chain), write(chain), read(seed), read(message) }}
        requires chain.len == 8 and seed.len == 8 and BLOCK_BYTES * blocks <= message.len
        requires block_history(compress, chain, seed, message, 0, BLOCK_BYTES, 0)
        ensures block_history(compress, chain, seed, message, blocks, BLOCK_BYTES, 0)
        terminates
    {{
        let mutable done: UInt64 = 0
        while done < blocks
            invariant done <= blocks
            invariant block_history(compress, chain, seed, message, done, BLOCK_BYTES, 0)
            decreases blocks - done
        {{
            let start = BLOCK_BYTES * done
            compress(chain, &message[start..start + BLOCK_BYTES])
            done = done + 1
        }}
    }}

{}
"#,
        &sha[methods..],
    );
    let source = author.join("inline_concat.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&bytes, expected);
        }
        canonical = Some(bytes);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();

    let client = fixture.0.join("client");
    for (coordinate, publication, body) in [
        ("concat", &interface, "concat.truss"),
        ("inline-concat", &author, "inline_concat.truss"),
    ] {
        let installed = client
            .join("packages/example")
            .join(coordinate)
            .join("1.0.0");
        fs::create_dir_all(&installed).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(publication.join(file), installed.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/concat-native" {
    requires Concat from "example/concat" version "1.0.0"
    bind Concat to provider "example/inline-concat" version "1.0.0"
}
"#,
    )
    .unwrap();
    let input = (0..120)
        .map(|index| ((93 * index + 7) % 251).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let expected = "252, 78, 67, 104, 10, 168, 73, 2, 95, 191, 55, 211, 149, 245, 88, 148, 69, 252, 193, 222, 226, 204, 172, 48, 10, 252, 86, 44, 168, 45, 140, 239";
    fs::write(
        client.join("main.truss"),
        format!(
            "function main() -> UInt8 imports P = Concat {{\n\
             let message: [UInt8; 120] = [{input}]\n\
             let expected: [UInt8; 32] = [{expected}]\n\
             let mutable output: [UInt8; 32] = [1; 32]\n\
             P.run(&message, &mutable output)\n\
             let mutable index: UInt64 = 0\n\
             while index < 32 {{\n\
                 if output[index] != expected[index] {{ return 1 }}\n\
                 index = index + 1\n\
             }}\n0\n}}\n"
        ),
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    let before = "byte_concat(byte_window(message, 0, BLOCK_BYTES * blocks), byte_window(padding, 0, BLOCK_BYTES * extra)), blocks, BLOCK_BYTES, 0)";
    let shifted = before.replacen("byte_window(message, 0", "byte_window(message, 1", 1);
    for (before, after) in [
        (before, shifted),
        (
            "compress(chain, &padding[BLOCK_BYTES..2 * BLOCK_BYTES])",
            "compress(chain, &padding[0..BLOCK_BYTES])".to_string(),
        ),
    ] {
        assert!(implementation.contains(before));
        fs::write(&source, implementation.replace(before, &after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}
#[test]
fn both_compilers_replay_exact_byte_map_lookup() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let collection = library.join("collections/byte-map");
    let published = library.join("memory/bytes");
    let client = fixture.0.join("lookup");
    let packages = client.join("packages");
    let owner = packages.join("truss/collections/byte-map/linear/1.0.0");
    let local = owner.join("packages");
    for (folder, package, source) in [
        (".", "memory/bytes", "bytes.truss"),
        ("inline", "memory/bytes/inline", "inline_bytes.truss"),
    ] {
        for root in [&local, &packages] {
            let target = root.join("truss").join(package).join("1.0.0");
            fs::create_dir_all(&target).unwrap();
            for name in ["package.truss", "package.lock", "package.proof", source] {
                fs::copy(published.join(folder).join(name), target.join(name)).unwrap();
            }
        }
    }
    // Keep the production declarations, checked lemmas and operation body intact.
    // The author fixture contains the lookup and removal closure of the full package.
    let section = |source: &str, begin: &str, end: &str| {
        let start = source.find(begin).unwrap();
        let limit = start + source[start..].find(end).unwrap();
        start..limit
    };
    let source = fs::read_to_string(collection.join("byte_map.truss")).unwrap();
    let declarations = &source[..source.find("contract ByteMap {").unwrap()];
    let rejected = &source[section(
        &source,
        "    model predicate row_rejected(",
        "    function empty(",
    )];
    let lookup = &source[section(&source, "    function lookup(", "    function put(")];
    let removal = &source[section(&source, "    function remove(", "    function compact(")];
    let interface = format!("{declarations}contract ByteMap {{\n{rejected}{lookup}{removal}}}\n");
    let contract = local.join("truss/collections/byte-map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/byte-map\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("byte_map.truss"), interface).unwrap();
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    let client_contract = packages.join("truss/collections/byte-map/1.0.0");
    fs::create_dir_all(&client_contract).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "byte_map.truss",
    ] {
        fs::copy(contract.join(name), client_contract.join(name)).unwrap();
    }
    let source = fs::read_to_string(collection.join("linear/linear_byte_map.truss")).unwrap();
    let operation = &source[section(
        &source,
        "    function lookup(",
        "    private function allocation_size(",
    )];
    let remove = &source[section(
        &source,
        "    private function replace_slot(",
        "    private function footprint(",
    )];
    let body = format!("implementation LinearByteMap of ByteMap {{\n{operation}{remove}}}\n");
    let body_path = owner.join("linear_byte_map.truss");
    fs::write(&body_path, &body).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/byte-map/linear" {
    requires ByteMap from "truss/collections/byte-map" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let artifact = owner.join("package.proof");
    let mut expected = Vec::new();
    for author in compilers {
        succeed(run(author, &owner, &["lock"]));
        succeed(run(author, &owner, &["proof", "update"]));
        let bytes = fs::read(&artifact).unwrap();
        assert_eq!(proof_claim_count(&bytes), 3);
        assert!(proof_witness_count(&bytes) > 1);
        if !expected.is_empty() {
            assert_eq!(expected, bytes);
        }
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        expected = bytes;
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &expected).unwrap();

    let native = collection.join("tests/exact-lookup");
    fs::copy(native.join("package.truss"), client.join("package.truss")).unwrap();
    let native_source = fs::read_to_string(native.join("main.truss")).unwrap();
    // Test the production cases with no additional consumer-side wrapper proof.
    let main = &native_source[native_source.find("function main").unwrap()..];
    fs::write(
        client.join("main.truss"),
        main.replace("check_lookup(", "M.lookup("),
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(
            compiler,
            &client,
            &["build", "--replay-only", "-o", "lookup"],
        ));
        succeed(bounded_output(
            Command::new(client.join("lookup")).current_dir(&client),
        ));
    }

    fs::write(client.join("main.truss"), r#"function expect(missing: Bool) -> UInt8 imports M = ByteMap effects { host_io } {
    let mutable rows = match allocate<M.ByteRow>(2) {
        Success(value) => value, Error(_) => { return 1 },
    }
    let mutable arena = match allocate<UInt8>(2) {
        Success(value) => value, Error(_) => { release_storage(rows); return 2 },
    }
    let r1 = initialize_next(rows, M.ByteRow { offset: 0, length: 1, hash: 21, value: 71 })
    let r2 = initialize_next(rows, M.ByteRow { offset: 1, length: 1, hash: 22, value: 72 })
    let b1 = initialize_next(arena, UInt8('a'))
    let b2 = initialize_next(arena, UInt8('b'))
    proof { assert r1 and r2 and b1 and b2 }
    let key: [UInt8; 1] = [if missing { UInt8('z') } else { UInt8('a') }]
    match M.remove(rows, arena, &key) {
        Absent(table) => {
            let r = table.rows
            let a = table.arena
            let status: UInt8 = if missing and r.len == 2 and a.len == 2 { 0 } else { 3 }
            release_storage(r)
            release_storage(a)
            status
        },
        Removed(table, hit) => {
            let r = table.rows
            let a = table.arena
            let status: UInt8 = if missing or hit.value != 71 or hit.index != 0 or hit.offset != 0 { 4 }
                else if r.len != 1 or a.len != 2 { 5 }
                else if r[0].value != 72 or r[0].offset != 1 or a[0] != 'a' or a[1] != 'b' { 6 }
                else { 0 }
            release_storage(r)
            release_storage(a)
            status
        },
    }
}
function main() -> UInt8 effects { host_io } {
    let removed = expect(false)
    if removed != 0 { removed } else { expect(true) }
}
"#).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["run"]));
    }

    for (before, after) in [
        ("value: entry.value", "value: entry.hash"),
        (
            "                        matched)",
            "                        index)",
        ),
        ("index = index + 1", "index = index + 2"),
        ("if matched == key.len {", "if matched <= key.len {"),
        (
            "replace_slot(&mutable current, found.index, last)",
            "replace_slot(&mutable current, found.index, found.index)",
        ),
        ("        pop_initialized(current);\n", ""),
    ] {
        let mutated = body.replace(before, after);
        assert_ne!(body, mutated);
        fs::write(&body_path, mutated).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), expected);
        }
    }
}

#[test]
fn both_compilers_replay_owned_byte_initialization_loops() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let contract_path = "packages/example/owned-append/1.0.0";
    let declaration = author.join(contract_path);
    fs::create_dir_all(&declaration).unwrap();
    fs::write(
        declaration.join("package.truss"),
        "package \"example/owned-append\" {}\n",
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/memory/owned-buffer/inline/inline_owned_buffer.truss");
    let source = fs::read_to_string(library).unwrap();
    let signature = source.find("    private function append(").unwrap();
    let effects = source[signature..].find("        effects").unwrap() + signature;
    let body = source[effects..].find("    {\n").unwrap() + effects;
    let end = source[body..].find("\n\n    function extend(").unwrap() + body;
    let append = source[signature..effects].replace("private function", "function");
    fs::write(
        declaration.join("owned_append.truss"),
        format!(
            "contract OwnedBuffer {{\n{append}{}}}\n",
            &source[effects..body]
        ),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-append" {
    requires OwnedBuffer from "example/owned-append" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = format!(
        "implementation InlineOwnedBuffer of OwnedBuffer {{\n{append}{}\n}}\n",
        &source[body..end],
    );
    let provider = author.join("inline_append.truss");
    fs::write(&provider, &implementation).unwrap();

    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &declaration, &["lock"]));
    succeed(command(bootstrap, &declaration, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let canonical = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), canonical);
    for compiler in compilers {
        succeed(command(compiler, &author, &["proof", "check"]));
    }

    for (source, path, code) in [
        (&declaration, contract_path, "owned_append.truss"),
        (
            &author,
            "packages/example/inline-append/1.0.0",
            "inline_append.truss",
        ),
    ] {
        let destination = client.join(path);
        fs::create_dir_all(&destination).unwrap();
        for file in [code, "package.truss", "package.lock", "package.proof"] {
            fs::copy(source.join(file), destination.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/check-owned-append" {
    requires OwnedBuffer from "example/owned-append" version "1.0.0"
    bind OwnedBuffer to provider "example/inline-append" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports B = OwnedBuffer effects { host_io } {
    let empty = match allocate<UInt8>(8) {
        Error(_) => { return 1 },
        Success(owner) => owner,
    }
    let first = B.append(empty, &"abc")
    let ready = B.append(first, &"de")
    if ready.len != 5 or ready.capacity != 8 {
        release_storage(ready)
        return 2
    }
    let correct = ready[0] == 'a' and ready[1] == 'b' and ready[2] == 'c' and ready[3] == 'd' and ready[4] == 'e'
    release_storage(ready)
    if correct { 0 } else { 3 }
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
    let stats = command(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(stats.status.success());
    let stats = String::from_utf8(stats.stderr).unwrap();
    assert!(
        stats.contains("provider example/inline-append@1.0.0:OwnedBuffer replayed=0 searched=0"),
        "{stats}"
    );

    for (from, to) in [
        (
            "initialize_next(ready, input[copied])",
            "initialize_next(ready, input[0])",
        ),
        ("copied = copied + 1", "copied = copied + 2"),
    ] {
        assert!(implementation.contains(from));
        fs::write(&provider, implementation.replace(from, to)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["append"],
            );
            assert_eq!(fs::read(&proof).unwrap(), canonical);
        }
    }
}

#[test]
fn both_compilers_replay_verified_sha256_definition() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let author = fixture.0.join("author");
    let interface = author.join("packages/truss/crypto/sha256-definition/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "sha256_definition.truss",
    ] {
        fs::copy(library.join(file), interface.join(file)).unwrap();
    }
    let source = author.join("inline_sha256_definition.truss");
    let original =
        fs::read_to_string(library.join("inline/inline_sha256_definition.truss")).unwrap();
    fs::write(&source, &original).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/crypto/sha256-definition/inline" {
    requires Sha256VerifiedDefinition from "truss/crypto/sha256-definition" version "1.0.0"
}
"#,
    )
    .unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let proof = author.join("package.proof");
    let mut publications = Vec::new();
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        proof_text(&bytes);
        assert_eq!(proof_claim_count(&bytes), 15);
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        publications.push(bytes);
        fs::remove_file(&proof).unwrap();
    }

    let client = fixture.0.join("client");
    let store = client.join("packages/truss");
    let published_interface = store.join("crypto/sha256-definition/1.0.0");
    let provider = store.join("crypto/sha256-definition/inline/1.0.0");
    fs::create_dir_all(&published_interface).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "sha256_definition.truss",
    ] {
        fs::copy(interface.join(file), published_interface.join(file)).unwrap();
    }
    for file in [
        "package.truss",
        "package.lock",
        "inline_sha256_definition.truss",
    ] {
        fs::copy(author.join(file), provider.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/sha256-definition-native" {
    requires Sha256VerifiedDefinition from "truss/crypto/sha256-definition" version "1.0.0"
    bind Sha256VerifiedDefinition to provider "truss/crypto/sha256-definition/inline" version "1.0.0"
}
"#,
    )
    .unwrap();

    // SHA-256 of abc, and the same independent 120-byte vector used to check
    // ordered transcript concatenation. Keep four sentinel bytes outside the call.
    let abc = [
        186_u8, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35, 176, 3, 97, 163,
        150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173,
    ];
    let long = [
        252_u8, 78, 67, 104, 10, 168, 73, 2, 95, 191, 55, 211, 149, 245, 88, 148, 69, 252, 193,
        222, 226, 204, 172, 48, 10, 252, 86, 44, 168, 45, 140, 239,
    ];
    let native_input: Vec<u8> = (0..120).map(|i| ((93 * i + 7) % 251) as u8).collect();
    let cases = [(&b"abc"[..], &abc), (native_input.as_slice(), &long)];
    let mut program = String::from("function main() -> UInt8 {\n");
    for index in 0..cases.len() {
        program.push_str(&format!("    if check_{index}() != 0 {{ return 1 }}\n"));
    }
    program.push_str("    0\n}\n");
    for (index, (message, expected)) in cases.iter().enumerate() {
        let width = message.len();
        let values = message
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        program.push_str(&format!(
            "function check_{index}() -> UInt8 imports D = Sha256VerifiedDefinition {{\n\
             let message: [UInt8; {width}] = [{values}]\n\
             let mutable digest: [UInt8; 36] = [77; 36]\n\
             D.emit_reference(&mutable digest[0..32], &message[0..{width}])\n"
        ));
        for (slot, byte) in expected.iter().copied().chain([77; 4]).enumerate() {
            program.push_str(&format!("    if digest[{slot}] != {byte} {{ return 1 }}\n"));
        }
        program.push_str("    0\n}\n");
    }
    fs::write(client.join("main.truss"), program).unwrap();
    for (index, compiler) in compilers.into_iter().enumerate() {
        let retained = &publications[1 - index];
        fs::write(provider.join("package.proof"), retained).unwrap();
        succeed(command(compiler, &client, &["lock"]));
        succeed(command(compiler, &client, &["build"]));
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
        fs::write(&proof, retained).unwrap();
        for (before, after) in [
            (
                "let mutable chain: [UInt32; 8] = [1779033703",
                "let mutable chain: [UInt32; 8] = [1779033704",
            ),
            ("padding[tail.len] = 128", "padding[tail.len] = 129"),
        ] {
            assert_eq!(original.matches(before).count(), 1);
            fs::write(&source, original.replace(before, after)).unwrap();
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(&fs::read(&proof).unwrap(), retained);
        }
        fs::write(&source, &original).unwrap();
    }
}
#[test]
fn both_compilers_replay_word_counts_lookup_forwarding() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let collection = library.join("collections/word-counts");
    let client = fixture.0.join("word-count-lookup");
    let packages = client.join("packages");
    let owner = packages.join("truss/collections/word-counts/linear/1.0.0");
    let local = owner.join("packages");
    let copy = |origin: &Path, folder: &Path, source: &str| {
        fs::create_dir_all(folder).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(origin.join(name), folder.join(name)).unwrap();
        }
    };
    for (origin, name, source) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        for root in [&local, &packages] {
            copy(
                &library.join(origin),
                &root.join("truss").join(name).join("1.0.0"),
                source,
            );
        }
    }

    let section = |source: &str, begin: &str, end: &str| {
        let start = source.find(begin).unwrap();
        start..start + source[start + begin.len()..].find(end).unwrap() + begin.len()
    };
    let contract = local.join("truss/collections/word-counts/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let source = fs::read_to_string(collection.join("word_counts.truss")).unwrap();
    let marker = "contract WordCounts {";
    let mut interface = source[..source.find(marker).unwrap() + marker.len()].to_owned();
    interface.push('\n');
    // Keep the actual model and contract of find and the locator's dependencies.
    for (begin, end) in [
        (
            "    model predicate key_matches(",
            "    model predicate rejected_marker(",
        ),
        (
            "    model predicate key_absent(",
            "    model predicate row_key_span(",
        ),
        (
            "    model lemma rejection_excludes_key(",
            "    model predicate bucket_equals(",
        ),
        ("    function find(rows:", "    function increment_at("),
    ] {
        interface.push_str(&source[section(&source, begin, end)]);
    }
    interface.push_str("}\n");
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/word-counts\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("word_counts.truss"), interface).unwrap();
    succeed(run(compilers[0], &contract, &["lock"]));
    succeed(run(compilers[0], &contract, &["proof", "update"]));
    copy(
        &contract,
        &packages.join("truss/collections/word-counts/1.0.0"),
        "word_counts.truss",
    );

    let provider = fs::read_to_string(collection.join("linear/linear_word_counts.truss")).unwrap();
    let body = &provider[section(
        &provider,
        "    function find(rows:",
        "    private function append_bytes(",
    )];
    let body = format!("implementation LinearWordCounts of WordCounts {{\n{body}}}\n");
    let source = owner.join("linear_word_counts.truss");
    fs::write(&source, &body).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/word-counts/linear" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let artifact = owner.join("package.proof");
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let current = fs::read(&artifact).unwrap();
        assert_eq!(proof_claim_count(&current), 2);
        assert!(proof_witness_count(&current) > 1);
        if !evidence.is_empty() {
            assert_eq!(evidence, current);
        }
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        evidence = current;
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &evidence).unwrap();

    fs::write(
        client.join("package.truss"),
        r#"package "word-count-lookup" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/linear" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordCounts {
    let arena = "xxredblue"
    let rows: [W.CountEntry; 5] = [
        W.CountEntry { offset: 99, length: 3, count: 1 },
        W.CountEntry { offset: 2, length: 3, count: 97 },
        W.CountEntry { offset: 5, length: 4, count: 33 },
        W.CountEntry { offset: 2, length: 3, count: 7 },
        W.CountEntry { offset: 9, length: 0, count: 13 },
    ]
    let buckets: [UInt64; 0] = []
    match W.find(&rows[0..5], &arena, &buckets, &"red") {
        Some(hit) => { if hit.index != 1 or hit.offset != 2 or hit.count != 97 { return 1 } },
        None => { return 2 },
    }
    match W.find(&rows[0..5], &arena, &buckets, &"bluE") {
        None => {},
        Some(_) => { return 3 },
    }
    match W.find(&rows[0..5], &arena, &buckets, &"") {
        Some(hit) => { if hit.index != 4 or hit.offset != 9 or hit.count != 13 { return 4 } },
        None => { return 5 },
    }
    0
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(
            compiler,
            &client,
            &["build", "--replay-only", "-o", "lookup"],
        ));
        succeed(bounded_output(
            Command::new(client.join("lookup")).current_dir(&client),
        ));
    }
    for (before, after) in [
        (
            "locate_compositional(rows, bytes, key)",
            "locate_compositional(rows, key, bytes)",
        ),
        ("count: entry.count", "count: entry.offset"),
        ("if matched == key.len {", "if matched <= key.len {"),
        ("index = index + 1", "index = index + 2"),
    ] {
        let mutated = body.replace(before, after);
        assert_ne!(mutated, body);
        fs::write(&source, mutated).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(evidence, fs::read(&artifact).unwrap());
        }
    }
}

#[test]
fn both_compilers_replay_dependent_computed_byte_declarations() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let copy = |release: &Path, destination: &Path, source: &str| {
        fs::create_dir_all(destination).unwrap();
        for name in [source, "package.truss", "package.lock", "package.proof"] {
            fs::copy(release.join(name), destination.join(name)).unwrap();
        }
    };
    let install_reference = |root: &Path| {
        let store = root.join("packages/truss");
        copy(
            &library,
            &store.join("crypto/sha256-definition/1.0.0"),
            "sha256_definition.truss",
        );
        copy(
            &library.join("inline"),
            &store.join("crypto/sha256-definition/inline/1.0.0"),
            "inline_sha256_definition.truss",
        );
    };
    let command = |tool: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    let declaration = fixture.0.join("declaration");
    let interface_source = declaration.join("digest_agreement.truss");
    install_reference(&declaration);
    fs::write(
        declaration.join("package.truss"),
        r#"package "example/digest-agreement" {
    requires Sha256VerifiedDefinition from "truss/crypto/sha256-definition" version "1.0.0"
    bind Sha256VerifiedDefinition to provider "truss/crypto/sha256-definition/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        &interface_source,
        "contract DigestAgreement { function compare() -> Bool }",
    )
    .unwrap();
    succeed(command(compilers[0], &declaration, &["lock"]));
    let lock = fs::read_to_string(declaration.join("package.lock")).unwrap();
    let mut identity = Vec::new();
    for prefix in [
        "contract Sha256VerifiedDefinition ",
        "provider Sha256VerifiedDefinition ",
    ] {
        let line = lock.lines().find(|line| line.starts_with(prefix)).unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        for hash in &fields[fields.len() - 2..] {
            for byte in (0..hash.len()).step_by(2) {
                identity.push(u8::from_str_radix(&hash[byte..byte + 2], 16).unwrap());
            }
        }
    }
    assert_eq!(identity.len(), 128);
    let identity = truss::digest::sha256(&identity);
    let source = format!(
        r#"contract DigestAgreement {{
    model predicate digest(output: &Slice<UInt8>, input: &Slice<UInt8>) {{
        computed_bytes(Sha256VerifiedDefinition.emit_reference, "{identity}",
            byte_window(output, 0, 32), byte_window(input, 0, input.len))
    }}
    model lemma equivalent(first: &Slice<UInt8>, other: &Slice<UInt8>, input: &Slice<UInt8>) {{
        requires digest(first, input)
        requires digest(other, input)
        ensures same_bytes(first, 0, other, 0, 32)
        proof {{ assert same_bytes(first, 0, other, 0, 32) }}
    }}
    function compare(input: &Slice<UInt8>, output: &Slice<UInt8>) -> Bool
        effects {{ read(input), read(output) }}
        requires output.len == 32
        ensures result
        terminates
}}
"#
    );
    fs::write(&interface_source, &source).unwrap();
    let proof = declaration.join("package.proof");
    let mut previous = None;
    for writer in compilers {
        succeed(command(writer, &declaration, &["proof", "update"]));
        let produced = fs::read(&proof).unwrap();
        if let Some(expected) = previous.take() {
            assert_eq!(produced, expected);
        }
        for reader in compilers {
            succeed(command(reader, &declaration, &["proof", "check"]));
        }
        fs::write(
            &interface_source,
            source.replace(
                "requires digest(other, input)",
                "requires digest(other, first)",
            ),
        )
        .unwrap();
        assert_rejected(
            &command(writer, &declaration, &["proof", "update"]),
            &["equivalent"],
        );
        assert_eq!(fs::read(&proof).unwrap(), produced);
        fs::write(&interface_source, &source).unwrap();
        fs::remove_file(&proof).unwrap();
        previous = Some(produced);
    }
    let proof_bytes = previous.unwrap();
    fs::write(&proof, &proof_bytes).unwrap();

    let provider = fixture.0.join("provider");
    let implementation = "implementation.truss";
    install_reference(&provider);
    copy(
        &declaration,
        &provider.join("packages/example/digest-agreement/1.0.0"),
        "digest_agreement.truss",
    );
    fs::write(
        provider.join("package.truss"),
        r#"package "example/inline-digest-agreement" {
    requires DigestAgreement from "example/digest-agreement" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join(implementation),
        r#"implementation InlineDigestAgreement of DigestAgreement {
    function compare(input: &Slice<UInt8>, output: &Slice<UInt8>) -> Bool { true }
}
"#,
    )
    .unwrap();
    succeed(command(compilers[0], &provider, &["lock"]));
    succeed(command(compilers[0], &provider, &["proof", "update"]));

    let client = fixture.0.join("client");
    install_reference(&client);
    let installed = client.join("packages/example/digest-agreement/1.0.0");
    copy(&declaration, &installed, "digest_agreement.truss");
    copy(
        &provider,
        &client.join("packages/example/inline-digest-agreement/1.0.0"),
        implementation,
    );
    fs::write(
        client.join("package.truss"),
        r#"package "example/dependent-declaration-client" {
    requires DigestAgreement from "example/digest-agreement" version "1.0.0"
    bind DigestAgreement to provider "example/inline-digest-agreement" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports D = DigestAgreement {
    let input: [UInt8; 3] = [97, 98, 99]
    let output: [UInt8; 32] = [0; 32]
    if D.compare(&input, &output) { return 0 }
    1
}
"#,
    )
    .unwrap();
    succeed(command(compilers[0], &client, &["lock"]));
    for reader in compilers {
        succeed(command(reader, &provider, &["proof", "check"]));
        succeed(command(reader, &client, &["build"]));
        succeed(command(reader, &client, &["check", "--replay-only"]));
        succeed(command(reader, &client, &["run"]));
    }

    let mut broken = proof_bytes;
    *broken.last_mut().unwrap() ^= 1;
    fs::write(installed.join("package.proof"), broken).unwrap();
    for reader in compilers {
        assert_rejected(&command(reader, &client, &["check"]), &["package.proof"]);
    }
    succeed(command(compilers[0], &client, &["lock"]));
    for reader in compilers {
        assert_rejected(&command(reader, &client, &["check"]), &["package.proof"]);
    }
}

#[test]
fn both_compilers_replay_owned_byte_removal() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let client = fixture.0.join("client");
    let contract_path = "packages/example/owned-removal/1.0.0";
    let declaration = author.join(contract_path);
    fs::create_dir_all(&declaration).unwrap();
    fs::write(
        declaration.join("package.truss"),
        "package \"example/owned-removal\" {}\n",
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/owned-buffer");
    let interface = fs::read_to_string(library.join("owned_buffer.truss")).unwrap();
    let source = fs::read_to_string(library.join("inline/inline_owned_buffer.truss")).unwrap();
    let signature = "    function remove(buffer: Storage<UInt8>, first: UInt64, count: UInt64)";
    fs::write(
        declaration.join("owned_removal.truss"),
        format!(
            "contract OwnedBuffer {{\n{}",
            &interface[interface.find(signature).unwrap()..]
        ),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-removal" {
    requires OwnedBuffer from "example/owned-removal" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = format!(
        "{}\n{}",
        source.lines().next().unwrap(),
        &source[source.find(signature).unwrap()..],
    );
    let provider = author.join("inline_removal.truss");
    fs::write(&provider, &implementation).unwrap();
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &declaration, &["lock"]));
    succeed(command(bootstrap, &declaration, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let canonical = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), canonical);
    for compiler in compilers {
        succeed(command(compiler, &author, &["proof", "check"]));
    }
    for (source, path, code) in [
        (&declaration, contract_path, "owned_removal.truss"),
        (
            &author,
            "packages/example/inline-removal/1.0.0",
            "inline_removal.truss",
        ),
    ] {
        let destination = client.join(path);
        fs::create_dir_all(&destination).unwrap();
        for file in [code, "package.truss", "package.lock", "package.proof"] {
            fs::copy(source.join(file), destination.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/check-removal" {
    requires OwnedBuffer from "example/owned-removal" version "1.0.0"
    bind OwnedBuffer to provider "example/inline-removal" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function exercise(first: UInt64, count: UInt64, valid: Bool) -> UInt8 imports B = OwnedBuffer effects { host_io } {
    let mutable owner = match allocate<UInt8>(8) {
        Error(_) => { return 7 },
        Success(value) => value,
    }
    initialize_next(owner, 'a')
    initialize_next(owner, 'b')
    initialize_next(owner, 'c')
    initialize_next(owner, 'd')
    initialize_next(owner, 'e')
    initialize_next(owner, 'f')
    match B.remove(owner, first, count) {
        Error(same) => {
            let correct = valid == false and same.len == 6 and same.capacity == 8
                and same[0] == 'a' and same[1] == 'b' and same[5] == 'f'
            release_storage(same)
            if correct { 0 } else { 1 }
        },
        Success(shorter) => {
            let correct = valid and shorter.len == 4 and shorter.capacity == 8
                and shorter[0] == 'a' and shorter[1] == 'd' and shorter[2] == 'e' and shorter[3] == 'f'
            release_storage(shorter)
            if correct { 0 } else { 2 }
        },
    }
}

function main() -> UInt8 effects { host_io } {
    let first = exercise(1, 2, true)
    if first != 0 { return first }
    exercise(6, 1, false)
}
"#).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["build"]));
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    for (before, after) in [
        (
            "let destination = first + copied",
            "let destination = first",
        ),
        (
            "count > len - first { return Error(ready) }",
            "count > len - first { return Success(ready) }",
        ),
    ] {
        assert!(implementation.contains(before));
        fs::write(&provider, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["remove"],
            );
            assert_eq!(fs::read(&proof).unwrap(), canonical);
        }
    }
}

#[test]
fn both_compilers_replay_sha256s_opaque_linked_contract() {
    let fixture = Fixture::new();
    let c2 = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), c2.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let copy = |release: &Path, destination: &Path, names: &[&str]| {
        fs::create_dir_all(destination).unwrap();
        for name in names {
            fs::copy(release.join(name), destination.join(name)).unwrap();
        }
    };
    let install_reference = |root: &Path| {
        for (release, coordinate, body) in [
            (
                "crypto/sha256-definition",
                "crypto/sha256-definition",
                "sha256_definition.truss",
            ),
            (
                "crypto/sha256-definition/inline",
                "crypto/sha256-definition/inline",
                "inline_sha256_definition.truss",
            ),
        ] {
            copy(
                &library.join(release),
                &root.join("packages/truss").join(coordinate).join("1.0.0"),
                &[body, "package.truss", "package.lock", "package.proof"],
            );
        }
    };
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let declaration = fixture.0.join("sha256");
    install_reference(&declaration);
    copy(
        &library.join("crypto/sha256"),
        &declaration,
        &["package.truss", "sha256.truss"],
    );
    succeed(run(compilers[0], &declaration, &["lock"]));
    let source_path = declaration.join("sha256.truss");
    let source = fs::read_to_string(&source_path).unwrap();
    let evidence_path = declaration.join("package.proof");
    let mut evidence = None;
    for writer in compilers {
        succeed(run(writer, &declaration, &["proof", "update"]));
        let artifact = fs::read(&evidence_path).unwrap();
        assert_eq!(proof_claim_count(&artifact), 1);
        if let Some(prior) = evidence.take() {
            assert_eq!(artifact, prior);
        }
        for reader in compilers {
            succeed(run(reader, &declaration, &["proof", "check"]));
        }
        let bad = source.replacen(
            "erased_byte_argument(history, block_width(64))",
            "erased_byte_argument(history, block_width(0))",
            1,
        );
        assert_ne!(bad, source);
        fs::write(&source_path, bad).unwrap();
        assert_rejected(&run(writer, &declaration, &["proof", "update"]), &["proof"]);
        assert_eq!(fs::read(&evidence_path).unwrap(), artifact);
        fs::write(&source_path, &source).unwrap();
        fs::remove_file(&evidence_path).unwrap();
        evidence = Some(artifact);
    }
    fs::write(&evidence_path, evidence.unwrap()).unwrap();

    let consumer = fixture.0.join("erased-stream");
    install_reference(&consumer);
    copy(
        &library.join("crypto/sha256/tests/erased-stream"),
        &consumer,
        &["package.truss", "main.truss"],
    );
    let store = consumer.join("packages/truss");
    copy(
        &declaration,
        &store.join("crypto/sha256/1.0.0"),
        &[
            "sha256.truss",
            "package.truss",
            "package.lock",
            "package.proof",
        ],
    );
    copy(
        &library.join("crypto/sha256/inline"),
        &store.join("crypto/sha256/inline/1.0.0"),
        &["inline_sha256.truss", "package.truss", "package.proof"],
    );
    for (release, name, body) in [
        (
            "encoding/byte-order",
            "encoding/byte-order",
            "byte_order.truss",
        ),
        (
            "encoding/byte-order/inline",
            "encoding/byte-order/inline",
            "inline_byte_order.truss",
        ),
    ] {
        copy(
            &library.join(release),
            &store.join(name).join("1.0.0"),
            &[body, "package.truss", "package.lock", "package.proof"],
        );
    }
    succeed(run(compilers[0], &consumer, &["lock"]));
    for reader in compilers {
        succeed(run(reader, &consumer, &["check"]));
        succeed(run(reader, &consumer, &["run"]));
    }
}

#[test]
fn both_compilers_replay_owned_record_cell_frames() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/word-counts");
    let client = fixture.0.join("owned-record-cell");
    let packages = client.join("packages");
    let owner = packages.join("example/linear-word-counts-cell/1.0.0");
    let contract = owner.join("packages/example/word-counts-cell/1.0.0");
    let outer_contract = packages.join("example/word-counts-cell/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&outer_contract).unwrap();

    let section = |source: &str, begin: &str, end: &str| {
        let start = source.find(begin).unwrap();
        start..start + source[start + begin.len()..].find(end).unwrap() + begin.len()
    };
    let api = fs::read_to_string(library.join("word_counts.truss")).unwrap();
    let model = &api[section(
        &api,
        "    model predicate preserved_key_fields(",
        "    model predicate preserved_bytes(",
    )];
    let production = fs::read_to_string(library.join("linear/linear_word_counts.truss")).unwrap();
    let operation = production[section(
        &production,
        "    private function increment_row(",
        "    function increment_at(",
    )]
    .replacen("    private function", "    function", 1);
    let (declaration, body) = operation.split_once("    {\n").unwrap();
    // Expose the unchanged helper body as the isolated package's operation.
    let declaration = declaration.replace("COUNT_LIMIT", "18446744073709551615");
    let record = api.lines().next().unwrap();
    let interface = format!("{record}\n\ncontract WordCounts {{\n{model}{declaration}}}\n");
    fs::write(
        contract.join("package.truss"),
        "package \"example/word-counts-cell\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("word_counts.truss"), interface).unwrap();
    succeed(run(compilers[0], &contract, &["lock"]));
    succeed(run(compilers[0], &contract, &["proof", "update"]));
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "word_counts.truss",
    ] {
        fs::copy(contract.join(file), outer_contract.join(file)).unwrap();
    }
    let header = declaration.split_once("        requires").unwrap().0;
    let body =
        format!("implementation LinearWordCounts of WordCounts {{\n{header}    {{\n{body}}}\n");
    let source = owner.join("linear_word_counts.truss");
    fs::write(&source, &body).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "example/linear-word-counts-cell" {
    requires WordCounts from "example/word-counts-cell" version "1.0.0"
}
"#,
    )
    .unwrap();

    let artifact = owner.join("package.proof");
    let mut evidence = Vec::new();
    for author in compilers {
        succeed(run(author, &owner, &["lock"]));
        succeed(run(author, &owner, &["proof", "update"]));
        let current = fs::read(&artifact).unwrap();
        assert_eq!(proof_inventory(&current), (1, 0));
        if !evidence.is_empty() {
            assert_eq!(current, evidence);
        }
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        evidence = current;
        fs::remove_file(&artifact).unwrap();
    }
    fs::write(&artifact, &evidence).unwrap();

    fs::write(
        client.join("package.truss"),
        r#"package "native-record-owner" {
    requires WordCounts from "example/word-counts-cell" version "1.0.0"
    bind WordCounts to provider "example/linear-word-counts-cell" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordCounts effects { host_io } {
    let mutable rows = match allocate<W.CountEntry>(3) {
        Success(value) => value, Error(_) => { return 1 },
    }
    let first = initialize_next(rows, W.CountEntry { offset: 2, length: 5, count: 7 })
    let second = initialize_next(rows, W.CountEntry { offset: 4, length: 9, count: 11 })
    let third = initialize_next(rows, W.CountEntry { offset: 6, length: 13, count: 17 })
    proof { assert first and second and third }
    let revised = W.increment_row(rows, 1)
    let result: UInt8 = if revised.len == 3 {
        if revised[0].count == 7 and revised[1].count == 12 and revised[2].count == 17 and
            revised[1].offset == 4 and revised[1].length == 9 { 0 } else { 2 }
    } else { 3 }
    release_storage(revised)
    result
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        succeed(run(compiler, &client, &["lock"]));
        succeed(run(compiler, &client, &["build", "-o", "probe"]));
        succeed(bounded_output(
            Command::new(client.join("probe")).current_dir(&client),
        ));
    }
    for (before, after) in [
        ("offset: entry.offset", "offset: entry.length"),
        ("count: entry.count + 1", "count: entry.count + 2"),
        (
            "snapshot(rows)[index].offset\n",
            "snapshot(rows)[index].length\n",
        ),
        ("rows[index] = CountEntry", "rows[0] = CountEntry"),
    ] {
        let mutated = body.replace(before, after);
        assert_ne!(body, mutated);
        fs::write(&source, mutated).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), evidence);
        }
    }
}

#[test]
fn both_compilers_restore_call_entry_byte_frames() {
    let fixture = Fixture::new();
    let c2 = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), c2.as_path()];
    let root = fixture.0.join("author");
    let interface = root.join("packages/example/scoped-frame/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/scoped-frame\" {}\n",
    )
    .unwrap();
    let signature = interface.join("contract.truss");
    let declaration = r#"contract ScopedFrame {
    function write(output: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> ()
        effects { write(output), read(source) }
        requires output.len == 4 and source.len == 1
        ensures same_bytes(output, 2, source, 0, 1)
        terminates
}
"#;
    fs::write(&signature, declaration).unwrap();
    fs::write(
        root.join("package.truss"),
        r#"package "example/inline-scoped-frame" {
    requires ScopedFrame from "example/scoped-frame" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = root.join("provider.truss");
    let original = r#"implementation InlineScopedFrame of ScopedFrame {
    function write(output: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> () {
        copy_byte(output, source)
        stamp(output)
    }

    private function copy_byte(output: &mutable Slice<UInt8>, source: &Slice<UInt8>) -> ()
        effects { write(output), read(source) }
        requires output.len == 4 and source.len == 1
        ensures same_bytes(output, 2, source, 0, 1)
        terminates
    {
        output[2] = source[0]
    }

    private function stamp(output: &mutable Slice<UInt8>) -> ()
        effects { write(output) }
        requires output.len == 4
        ensures same_bytes(output, 1, old(output), 1, 3)
        terminates
    {
        output[0] = 9
    }
}
"#;
    fs::write(&source, original).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(run(compilers[0], &interface, &["lock"]));
    succeed(run(compilers[0], &interface, &["proof", "update"]));
    succeed(run(compilers[0], &root, &["lock"]));
    let proof = root.join("package.proof");
    let mut first = None;
    for writer in compilers {
        succeed(run(writer, &root, &["proof", "update"]));
        let bytes = fs::read(&proof).unwrap();
        if let Some(previous) = first.take() {
            assert_eq!(bytes, previous);
        }
        for reader in compilers {
            succeed(run(reader, &root, &["proof", "check"]));
        }
        fs::write(&source, original.replace("output[0] = 9", "output[2] = 9")).unwrap();
        assert_rejected(&run(writer, &root, &["proof", "update"]), &["stamp"]);
        assert_eq!(fs::read(&proof).unwrap(), bytes);
        fs::write(&source, original).unwrap();
        fs::write(
            &signature,
            declaration.replace(
                "same_bytes(output, 2, source, 0, 1)",
                "same_bytes(output, 2, old(output), 2, 1)",
            ),
        )
        .unwrap();
        succeed(run(writer, &interface, &["proof", "update"]));
        succeed(run(writer, &root, &["lock"]));
        assert_rejected(&run(writer, &root, &["proof", "update"]), &["write"]);
        assert_eq!(fs::read(&proof).unwrap(), bytes);
        fs::write(&signature, declaration).unwrap();
        succeed(run(writer, &interface, &["proof", "update"]));
        succeed(run(writer, &root, &["lock"]));
        fs::remove_file(&proof).unwrap();
        first = Some(bytes);
    }
    fs::write(&proof, first.unwrap()).unwrap();

    let client = fixture.0.join("client");
    for (id, author, file) in [
        ("scoped-frame", &interface, "contract.truss"),
        ("inline-scoped-frame", &root, "provider.truss"),
    ] {
        let destination = client.join("packages/example").join(id).join("1.0.0");
        fs::create_dir_all(&destination).unwrap();
        for name in [file, "package.truss", "package.lock", "package.proof"] {
            fs::copy(author.join(name), destination.join(name)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/scoped-frame-test" {
    requires ScopedFrame from "example/scoped-frame" version "1.0.0"
    bind ScopedFrame to provider "example/inline-scoped-frame" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports F = ScopedFrame {
    let mutable output: [UInt8; 4] = [3; 4]
    let source: [UInt8; 1] = [7]
    F.write(&mutable output, &source)
    if output[0] == 9 and output[1] == 3 and output[2] == 7 and output[3] == 3 { return 0 }
    1
}
"#,
    )
    .unwrap();
    succeed(run(compilers[0], &client, &["lock"]));
    for reader in compilers {
        succeed(run(reader, &client, &["check", "--replay-only"]));
        succeed(run(reader, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_sha256_workspace_initialization() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/state-initialization/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/state-initialization\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"contract StateInitialization {
    function initialize(output: &mutable Slice<UInt8>) -> ()
        effects { write(output) }
        requires output.len == 104
        ensures radix_fold(output, 0, 8, 0, 256, 0, 0)
            and radix_fold(output, 36, 40, 0, 256, 0, 1541459225)
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-state-initialization" {
    requires StateInitialization from "example/state-initialization" version "1.0.0"
}
"#,
    )
    .unwrap();
    let sha = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../library/crypto/sha256/inline/inline_sha256.truss"),
    )
    .unwrap();
    let mut implementation =
        "implementation InlineStateInitialization of StateInitialization {\n".to_owned();
    for line in sha.lines().filter(|line| line.starts_with("    const ")) {
        implementation.push_str(line);
        implementation.push('\n');
    }
    implementation.push_str(
        "    function initialize(output: &mutable Slice<UInt8>) -> () { initialize_workspace(output) }\n",
    );
    for (first, last) in [
        ("private function initialize_workspace(", "function absorb("),
        (
            "private function store_chain(",
            "private function copy_pending(",
        ),
        (
            "private function store_count(",
            "private function read_count(",
        ),
        (
            "private function store_word(",
            "private function load_chain(",
        ),
        (
            "private function encode_big_endian(",
            "private function write_padding(",
        ),
    ] {
        let start = sha.find(&format!("    {first}")).unwrap();
        let end = sha.find(&format!("    {last}")).unwrap();
        implementation.push_str(&sha[start..end]);
    }
    implementation.push_str("}\n");
    let source = author.join("provider.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let written = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&written, expected);
        }
        canonical = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();
    let client = fixture.0.join("client");
    for (package, release, body) in [
        ("state-initialization", &interface, "contract.truss"),
        ("inline-state-initialization", &author, "provider.truss"),
    ] {
        let target = client.join("packages/example").join(package).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(release.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/initialization-consumer" {
    requires StateInitialization from "example/state-initialization" version "1.0.0"
    bind StateInitialization to provider "example/inline-state-initialization" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports I = StateInitialization {
    let mutable initialized: [UInt8; 104] = [33; 104]
    let expected: [UInt8; 40] = [
        0, 0, 0, 0, 0, 0, 0, 0, 106, 9, 230, 103, 187, 103, 174, 133, 60, 110, 243, 114,
        165, 79, 245, 58, 81, 14, 82, 127, 155, 5, 104, 140, 31, 131, 217, 171, 91, 224, 205, 25,
    ]
    I.initialize(&mutable initialized)
    let mutable index: UInt64 = 0
    while index < expected.len {
        if initialized[index] != expected[index] { return 1 }
        index = index + 1
    }
    if initialized[40] != 33 or initialized[103] != 33 { return 2 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    for (from, to) in [
        ("seed[rank]), 7)", "seed[rank]), 8)"),
        ("seed[rank]), 7)", "seed[rank]), 6)"),
        (
            "store_count(workspace, 0, 0)",
            "store_count(workspace, 0, 1)",
        ),
        (
            "            store_word(output, at + word * 4, chain[word])",
            "            store_word(output, at + word * 4, chain[word])\n            if at > 0 { output[0] = 77 }",
        ),
    ] {
        assert_eq!(implementation.matches(from).count(), 1);
        fs::write(&source, implementation.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_owned_record_products() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [c0, self_hosted.as_path()];
    let owner = fixture.0.join("owner");
    let contract = owner.join("packages/example/owned-product/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let word_counts = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let linear =
        include_str!("../../../library/collections/word-counts/linear/linear_word_counts.truss");
    let start = word_counts.find("    function increment_at(").unwrap();
    let end = word_counts
        .find("    // Return the exact changed row")
        .unwrap();
    let records = word_counts
        .split_once("record CountReservationFailure")
        .unwrap()
        .0;
    let separated = "rows_input: Storage<CountEntry>, bytes: Storage<UInt8>, buckets: Storage<UInt64>, index: UInt64,";
    let bundled = "bundle: LayoutFrame, index: UInt64,";
    let increment_contract = word_counts[start..end]
        .replace(separated, bundled)
        .replace("rows_input", "bundle.counts.rows")
        .replace("old(bytes)", "old(bundle.counts.bytes)")
        .replace("old(buckets)", "old(bundle.counts.buckets)");
    let bytes_start = linear.find("    private function append_bytes(").unwrap();
    let bytes_end = linear.find("    private function increment_row(").unwrap();
    let append_bytes = &linear[bytes_start..bytes_end];
    let entry_start = linear.find("    private function append_entry(").unwrap();
    let entry_end = linear
        .find("    private function insert_with_bytes(")
        .unwrap();
    let append_entry =
        linear[entry_start..entry_end].replacen("    private function", "    function", 1);
    let (append_contract, append_implementation) = append_entry.split_once("    {\n").unwrap();
    let append_header = append_contract
        .split_once("        requires ")
        .unwrap()
        .0
        .replace(" effects { read(key) }", "");
    let model_start = word_counts
        .find("    model predicate preserved_key_fields(")
        .unwrap();
    let model_end = word_counts
        .find("    model predicate preserved_bytes(")
        .unwrap();
    let preserved_fields = &word_counts[model_start..model_end];
    fs::write(
        contract.join("package.truss"),
        "package \"example/owned-product\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("word_counts.truss"),
        format!(
            r#"{records}
record LayoutFrame {{ header: UInt64, counts: Counts }}
contract WordCounts {{
{preserved_fields}{increment_contract}
{append_contract}}}
"#
        ),
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-owned-product\" {\n    requires WordCounts from \"example/owned-product\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let start = linear.find("    private function increment_row(").unwrap();
    let end = linear.find("    private function count_reason(").unwrap();
    let increment = linear[start..end].replace(separated, bundled).replace(
        "        let entry = rows_input[index]",
        "        let counts = bundle.counts\n        let rows_input = counts.rows\n        let bytes = counts.bytes\n        let buckets = counts.buckets\n        let entry = rows_input[index]",
    );
    let implementation = format!(
        r#"implementation LinearWordCounts of WordCounts {{
    const COUNT_LIMIT: UInt64 = 18446744073709551615
{increment}
{append_bytes}{append_header}    {{
{append_implementation}}}
"#
    );
    let source = owner.join("linear_word_counts.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &implementation).unwrap();
    let run = |compiler: &Path, path: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(path).args(args))
    };
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let rendered = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&rendered), (4, 7));
        if !expected.is_empty() {
            assert_eq!(rendered, expected);
        }
        for reader in compilers {
            succeed(run(reader, &owner, &["proof", "check"]));
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
        expected = rendered;
    }
    fs::write(&proof, &expected).unwrap();
    for (before, after) in [
        ("offset: entry.offset", "offset: entry.length"),
        ("let entry = rows_input[index]", "let entry = rows_input[0]"),
        (
            "                and same_elements_range(result, old(input), 0, index)\n",
            "",
        ),
        (
            "        if entry.count == COUNT_LIMIT {",
            "        if entry.count < COUNT_LIMIT {",
        ),
        (
            "and input[index].count < COUNT_LIMIT",
            "and input[index].count < 18446744073709551614",
        ),
        ("length: key.len, count: 1", "length: key.len, count: 2"),
        (
            "initialize_next(bytes, key[i])",
            "initialize_next(bytes, 0)",
        ),
        (
            "            and same_elements_range(result, old(output), 0, old(output.len))\n",
            "",
        ),
    ] {
        let mutated = implementation.replace(before, after);
        assert_ne!(mutated, implementation);
        fs::write(&source, mutated).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
}

#[test]
fn both_compilers_replay_zero_step_packed_seed_histories() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/packed-seed/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/packed-seed\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"contract PackedSeed {
    function begin(workspace: &mutable Slice<UInt8>, seed: &Slice<UInt32>, transcript: &Slice<UInt8>) -> ()
        effects { read(workspace), write(workspace), read(seed), read(transcript) }
        requires workspace.len == 104 and seed.len == 8
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-packed-seed" {
    requires PackedSeed from "example/packed-seed" version "1.0.0"
}
"#,
    )
    .unwrap();
    let sha = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../library/crypto/sha256/inline/inline_sha256.truss"),
    )
    .unwrap();
    let mut implementation = r#"implementation InlinePackedSeed of PackedSeed {
    const COUNT_BYTES: UInt64 = 8
    const DIGEST_BYTES: UInt64 = 32

    function begin(workspace: &mutable Slice<UInt8>, seed: &Slice<UInt32>, transcript: &Slice<UInt8>) -> () {
        start_private(workspace, seed, transcript)
    }

    private function compress(state: &mutable Slice<UInt32>, message: &Slice<UInt8>) -> ()
        effects { write(state), read(message) }
        requires state.len == 8 and message.len == 64
        terminates
    {
        state[0] = UInt32(message[0])
    }

    private function empty_pending(workspace: &Slice<UInt8>, transcript: &Slice<UInt8>, cursor: UInt64, blocks: UInt64) -> ()
        effects { read(workspace), read(transcript) }
        requires workspace.len == 104 and transcript.len >= 1 and cursor == 0 and blocks == 0
        ensures same_bytes(workspace, 40, transcript, 64 * blocks, cursor - 64 * blocks)
        terminates
    {
    }

    private function sparse_seed(workspace: &Slice<UInt8>, seed: &Slice<UInt32>, transcript: &Slice<UInt8>) -> ()
        effects { read(workspace), read(seed), read(transcript) }
        requires workspace.len == 104 and seed.len == 2
        requires radix_fold(workspace, 8, 12, 0, 256, 0, seed[0])
        requires radix_fold(workspace, 12, 16, 0, 256, 0, seed[1])
        ensures block_history(compress, workspace, seed, transcript, 0, 64, 8)
        terminates
    {
        proof { assert block_history(compress, workspace, seed, transcript, 0, 64, 8) }
    }
"#
    .to_owned();
    for (first, last) in [
        (
            "private function start_private(",
            "function witness_initial(",
        ),
        (
            "private function store_chain(",
            "private function copy_pending(",
        ),
        (
            "private function store_count(",
            "private function read_count(",
        ),
        (
            "private function store_word(",
            "private function load_chain(",
        ),
        (
            "private function encode_big_endian(",
            "private function write_padding(",
        ),
    ] {
        let start = sha.find(&format!("    {first}")).unwrap();
        let end = sha.find(&format!("    {last}")).unwrap();
        let adjusted = sha[start..end]
            .replace("state: &mutable State", "workspace: &mutable Slice<UInt8>")
            .replace(
                "read(state), write(state)",
                "read(workspace), write(workspace)",
            )
            .replace(
                "requires seed.len == 8\n        ensures block_history",
                "requires workspace.len == 104 and seed.len == 8\n        ensures block_history",
            )
            .replace("&mutable state.workspace", "workspace")
            .replace("state.workspace", "workspace");
        implementation.push_str(&adjusted);
    }
    implementation.push_str("}\n");
    let source = author.join("provider.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let written = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&written, expected);
        }
        canonical = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();
    let client = fixture.0.join("client");
    for (package, release, body) in [
        ("packed-seed", &interface, "contract.truss"),
        ("inline-packed-seed", &author, "provider.truss"),
    ] {
        let target = client.join("packages/example").join(package).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(release.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/packed-seed-consumer" {
    requires PackedSeed from "example/packed-seed" version "1.0.0"
    bind PackedSeed to provider "example/inline-packed-seed" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports P = PackedSeed {
    let mutable workspace: [UInt8; 104] = [33; 104]
    let seed: [UInt32; 8] = [16909060, 84281096, 0, 0, 0, 0, 0, 4041331395]
    P.begin(&mutable workspace, &seed, &"")
    if workspace[0] != 0 or workspace[7] != 0 { return 1 }
    if workspace[8] != 1 or workspace[9] != 2 or workspace[10] != 3 or workspace[11] != 4 { return 2 }
    if workspace[36] != 240 or workspace[37] != 225 or workspace[38] != 210 or workspace[39] != 195 { return 3 }
    if workspace[40] != 33 or workspace[103] != 33 { return 4 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    for (from, to, claim) in [
        (
            "cursor == 0 and blocks == 0",
            "cursor <= 1 and blocks == 0",
            "empty_pending",
        ),
        (
            "seed, transcript, 0, 64, 8)\n        }",
            "seed, transcript, 1, 64, 8)\n        }",
            "start_private",
        ),
        (
            "seed, transcript, 0, 64, 8)\n        }",
            "seed, transcript, 0, 64, 9)\n        }",
            "start_private",
        ),
        (
            "radix_fold(workspace, 12, 16, 0, 256, 0, seed[1])",
            "radix_fold(workspace, 12, 16, 0, 256, 0, seed[0])",
            "sparse_seed",
        ),
    ] {
        assert_eq!(implementation.matches(from).count(), 1);
        fs::write(&source, implementation.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", claim],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_own_opaque_model_refinement() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let interface = author.join("packages/example/state-initialization/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/state-initialization\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"contract StateInitialization {
    opaque owned type State
    model predicate initialized(state: &State) { abstract }
    function inspect(state: &State) -> ()
        effects { read(state) }
        requires initialized(state)
        terminates

    function initialize(state: &mutable State) -> ()
        effects { read(state), write(state) }
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-state-initialization" {
    requires StateInitialization from "example/state-initialization" version "1.0.0"
}
"#,
    )
    .unwrap();
    let sha = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../library/crypto/sha256/inline/inline_sha256.truss"),
    )
    .unwrap();
    let mut implementation =
        "implementation InlineStateInitialization of StateInitialization {\n".to_owned();
    for line in sha.lines().filter(|line| line.starts_with("    const ")) {
        implementation.push_str(line);
        implementation.push('\n');
    }
    implementation.push_str(
        r#"    representation State { workspace: [UInt8; 104], }
    model predicate initialized(state: &State) {
        radix_fold(state.workspace, 0, 8, 0, 256, 0, 0)
        and radix_fold(state.workspace, 36, 40, 0, 256, 0, 1541459225)
    }

    function inspect(state: &State) -> () {
        proof { assert radix_fold(state.workspace, 36, 40, 0, 256, 0, 1541459225) }
    }

    function initialize(state: &mutable State) -> () {
        initialize_workspace(&mutable state.workspace)
        proof { assert initialized(state) }
    }
"#,
    );
    for (first, last) in [
        ("private function initialize_workspace(", "function absorb("),
        (
            "private function store_chain(",
            "private function copy_pending(",
        ),
        (
            "private function store_count(",
            "private function read_count(",
        ),
        (
            "private function store_word(",
            "private function load_chain(",
        ),
        (
            "private function encode_big_endian(",
            "private function write_padding(",
        ),
    ] {
        let start = sha.find(&format!("    {first}")).unwrap();
        let end = sha.find(&format!("    {last}")).unwrap();
        implementation.push_str(&sha[start..end]);
    }
    implementation.push_str("}\n");
    let source = author.join("provider.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let written = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&written, expected);
        }
        canonical = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();
    let wrong = implementation.replacen(
        "and radix_fold(state.workspace, 36, 40,",
        "and radix_fold(state.workspace, 32, 36,",
        1,
    );
    assert_ne!(wrong, implementation);
    fs::write(&source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_decoded_fixed_width_words() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let consumer = fixture.0.join("consumer");
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let copy_release = |source: &Path, target: &Path, body: &str| {
        fs::create_dir_all(target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(source.join(file), target.join(file)).unwrap();
        }
    };
    for (path, name, body) in [
        (
            "encoding/byte-order",
            "encoding/byte-order",
            "byte_order.truss",
        ),
        (
            "encoding/byte-order/inline",
            "encoding/byte-order/inline",
            "inline_byte_order.truss",
        ),
    ] {
        for target in [&author, &consumer] {
            copy_release(
                &library.join(path),
                &target.join("packages/truss").join(name).join("1.0.0"),
                body,
            );
        }
    }
    let interface = author.join("packages/example/unpack-words/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"example/unpack-words\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"contract UnpackWords {
    function unpack(workspace: &Slice<UInt8>, chain: &mutable Slice<UInt32>) -> ()
        effects { read(workspace), write(chain) }
        requires workspace.len >= 40 and chain.len == 8
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-unpack-words" {
    requires UnpackWords from "example/unpack-words" version "1.0.0"
    requires ByteOrder from "truss/encoding/byte-order" version "1.0.0"
    bind ByteOrder to provider "truss/encoding/byte-order/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let sha = fs::read_to_string(library.join("crypto/sha256/inline/inline_sha256.truss")).unwrap();
    let mut provider = r#"implementation InlineUnpackWords of UnpackWords {
    const COUNT_BYTES: UInt64 = 8
    const PENDING: UInt64 = 40

    function unpack(workspace: &Slice<UInt8>, chain: &mutable Slice<UInt32>) -> () {
        load_chain(workspace, chain)
    }

    private function compress(state: &mutable Slice<UInt32>, message: &Slice<UInt8>) -> ()
        effects { write(state), read(message) }
        requires state.len == 8 and message.len == 64
        terminates
    {
        state[0] = UInt32(message[0])
    }

    private function read_history(workspace: &Slice<UInt8>, seed: &Slice<UInt32>, transcript: &Slice<UInt8>,
        used: UInt64, chain: &mutable Slice<UInt32>) -> ()
        effects { read(workspace), read(seed), read(transcript), write(chain) }
        requires workspace.len >= 40 and seed.len == 8 and chain.len == 8
        requires used >= 1 and 64 * used <= transcript.len
        requires block_history(compress, workspace, seed, transcript, used, 64, 8)
        ensures block_history(compress, chain, seed, transcript, used, 64, 0)
        terminates
    {
        load_chain(workspace, chain)
    }
"#
    .to_owned();
    for (name, following) in [("load_word", "store_word"), ("load_chain", "store_chain")] {
        let first = sha.find(&format!("    private function {name}(")).unwrap();
        let last = sha
            .find(&format!("    private function {following}("))
            .unwrap();
        provider.push_str(&sha[first..last]);
    }
    provider.push_str("}\n");
    let source = author.join("provider.truss");
    fs::write(&source, &provider).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &interface, &["lock"]));
    succeed(command(bootstrap, &interface, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut canonical = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        let written = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(expected) = &canonical {
            assert_eq!(&written, expected);
        }
        canonical = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = canonical.unwrap();
    fs::write(&proof, &published).unwrap();
    for (name, directory, body) in [
        ("unpack-words", &interface, "contract.truss"),
        ("inline-unpack-words", &author, "provider.truss"),
    ] {
        copy_release(
            directory,
            &consumer.join("packages/example").join(name).join("1.0.0"),
            body,
        );
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/unpack-words-consumer" {
    requires UnpackWords from "example/unpack-words" version "1.0.0"
    bind UnpackWords to provider "example/inline-unpack-words" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports U = UnpackWords {
    let bytes: [UInt8; 40] = [
        9, 9, 9, 9, 9, 9, 9, 9, 1, 2, 3, 4, 5, 6, 7, 8,
        0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 240, 225, 210, 195,
    ]
    let mutable chain: [UInt32; 8] = [21; 8]
    U.unpack(&bytes, &mutable chain)
    if chain[0] != 16909060 or chain[1] != 84281096 { return 1 }
    if chain[2] != 0 or chain[4] != 4294967295 or chain[7] != 4041331395 { return 2 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["check", "--replay-only"]));
        succeed(command(compiler, &consumer, &["run"]));
    }
    for (from, to, claim) in [
        (
            "chain[word] = load_word",
            "chain[0] = load_word",
            "load_chain",
        ),
        ("COUNT_BYTES + word * 4)", "COUNT_BYTES + 0)", "load_chain"),
        (
            "workspace, seed, transcript, used, 64, 8)",
            "workspace, seed, transcript, used, 64, 9)",
            "read_history",
        ),
    ] {
        assert_eq!(provider.matches(from).count(), 1);
        fs::write(&source, provider.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", claim],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_pinned_computed_digest_summaries() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let author = fixture.0.join("reference-digest-provider");
    let contract = author.join("packages/example/reference-digest/1.0.0");
    let consumer = fixture.0.join("reference-digest-consumer");
    let copy_release = |source: &Path, destination: &Path, body: &str| {
        fs::create_dir_all(destination).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(source.join(file), destination.join(file)).unwrap();
        }
    };
    for package in [&author, &contract, &consumer] {
        let local = package.join("packages/truss");
        copy_release(
            &library,
            &local.join("crypto/sha256-definition/1.0.0"),
            "sha256_definition.truss",
        );
        copy_release(
            &library.join("inline"),
            &local.join("crypto/sha256-definition/inline/1.0.0"),
            "inline_sha256_definition.truss",
        );
    }
    let reference = r#"    requires Sha256VerifiedDefinition from "truss/crypto/sha256-definition" version "1.0.0"
    bind Sha256VerifiedDefinition to provider "truss/crypto/sha256-definition/inline" version "1.0.0"
"#;
    fs::write(
        contract.join("package.truss"),
        format!("package \"example/reference-digest\" {{\n{reference}}}\n"),
    )
    .unwrap();
    let identity = "61ace81f3aee09555acece1cd93b81fa65834f16ab2d822841c6b3e6a566e996";
    fs::write(
        contract.join("reference_digest.truss"),
        format!(
            r#"contract ReferenceDigest {{
    model predicate digest_bytes(output: &Slice<UInt8>, input: &Slice<UInt8>) {{
        computed_bytes(Sha256VerifiedDefinition.emit_reference, "{identity}",
            byte_window(output, 0, 32), byte_window(input, 0, input.len),
            Sha256VerifiedDefinition.emit_reference, "{identity}")
    }}
    function compute(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> ()
        effects {{ write(output), read(input) }}
        requires output.len == 32 and input.len <= 2305843009213693951
        ensures digest_bytes(output, input)
        terminates
}}
"#,
        ),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        format!(
            "package \"example/inline-reference-digest\" {{\n    requires ReferenceDigest from \"example/reference-digest\" version \"1.0.0\"\n{reference}}}\n"
        ),
    )
    .unwrap();
    let implementation = fs::read_to_string(library.join("inline/inline_sha256_definition.truss"))
        .unwrap()
        .replacen(
            "implementation InlineSha256VerifiedDefinition of Sha256VerifiedDefinition",
            "implementation InlineReferenceDigest of ReferenceDigest",
            1,
        )
        .replacen("function emit_reference(", "function compute(", 1);
    let source = author.join("inline_reference_digest.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = Some(fs::read(&proof).unwrap());
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    for (name, directory, body) in [
        ("reference-digest", &contract, "reference_digest.truss"),
        (
            "inline-reference-digest",
            &author,
            "inline_reference_digest.truss",
        ),
    ] {
        copy_release(
            directory,
            &consumer.join("packages/example").join(name).join("1.0.0"),
            body,
        );
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/checked-digest-consumer" {
    requires ReferenceDigest from "example/reference-digest" version "1.0.0"
    bind ReferenceDigest to provider "example/inline-reference-digest" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports D = ReferenceDigest {
    let mutable digest: [UInt8; 32] = [11; 32]
    let expected: [UInt8; 32] = [
        186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
        176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173,
    ]
    D.compute(&mutable digest, &"abc")
    let mutable index: UInt64 = 0
    while index < expected.len {
        if digest[index] != expected[index] { return 1 }
        index = index + 1
    }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["check", "--replay-only"]));
        succeed(command(compiler, &consumer, &["run"]));
    }
    let wrong = implementation.replacen("1116352408, 1899447441", "1116352409, 1899447441", 1);
    assert_ne!(wrong, implementation);
    fs::write(&source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "compute"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_published_sha256_and_journal_frame() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let dependencies = [
        (
            "encoding/byte-order",
            "encoding/byte-order",
            "byte_order.truss",
        ),
        (
            "encoding/byte-order/inline",
            "encoding/byte-order/inline",
            "inline_byte_order.truss",
        ),
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
        ("crypto/sha256", "crypto/sha256", "sha256.truss"),
        (
            "crypto/sha256-definition",
            "crypto/sha256-definition",
            "sha256_definition.truss",
        ),
        (
            "crypto/sha256-definition/inline",
            "crypto/sha256-definition/inline",
            "inline_sha256_definition.truss",
        ),
        (
            "encoding/journal-frame",
            "encoding/journal-frame",
            "journal_frame.truss",
        ),
        (
            "crypto/sha256/inline",
            "crypto/sha256/inline",
            "inline_sha256.truss",
        ),
    ];
    let copy = |release: &str, body: &str, destination: &Path| {
        fs::create_dir_all(destination).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(release).join(file), destination.join(file)).unwrap();
        }
    };
    for (owner, release, body, claims) in [
        (
            "inline-sha256",
            "crypto/sha256/inline",
            "inline_sha256.truss",
            52,
        ),
        (
            "inline-journal-frame",
            "encoding/journal-frame/inline",
            "inline_journal_frame.truss",
            9,
        ),
    ] {
        let author = fixture.0.join(owner);
        copy(release, body, &author);
        for (name, release, body) in dependencies {
            if name != owner {
                copy(
                    release,
                    body,
                    &author.join("packages/truss").join(name).join("1.0.0"),
                );
            }
        }
        let proof = author.join("package.proof");
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), claims);
        let check = |compiler: &Path| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&author)
                    .args(["proof", "check"]),
            )
        };
        for compiler in compilers {
            succeed(check(compiler));
        }
        let mut damaged = evidence;
        *damaged.last_mut().unwrap() ^= 0xFF;
        fs::write(proof, damaged).unwrap();
        for compiler in compilers {
            assert_rejected(&check(compiler), &["package.proof"]);
        }
    }
}

#[test]
fn both_compilers_replay_published_circular_probe() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/circular-probe");
    let author = fixture.0.join("circular-probe-author");
    let contract = author.join("packages/truss/collections/circular-probe/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    for name in ["package.truss", "package.proof", "circular_probe.truss"] {
        fs::copy(library.join(name), contract.join(name)).unwrap();
    }
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_circular_probe.truss",
    ] {
        fs::copy(library.join("inline").join(name), author.join(name)).unwrap();
    }
    let proof = author.join("package.proof");
    let published = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&published), 2);
    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, "check"));
    }
    let body = author.join("inline_circular_probe.truss");
    let source = fs::read_to_string(&body).unwrap();
    for (approved, invalid, member) in [
        ("b[at] = value", "b[home] = value", "preserve"),
        ("b[at] = marker", "b[at] = 0", "place_first"),
    ] {
        assert_eq!(source.matches(approved).count(), 1);
        fs::write(&body, source.replace(approved, invalid)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, "update"), &[member]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_published_owning_set() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let author = fixture.0.join("owning-set-author");
    fs::create_dir_all(&author).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    for (installed, release, body) in [
        (".", "owning-set/linear", "linear_owning_set.truss"),
        (
            "packages/truss/collections/owning-set/1.0.0",
            "owning-set",
            "owning_set.truss",
        ),
        ("packages/truss/collections/vec/1.0.0", "vec", "vec.truss"),
        (
            "packages/truss/collections/vec/inline/1.0.0",
            "vec/inline",
            "inline_vec.truss",
        ),
    ] {
        let destination = author.join(installed);
        fs::create_dir_all(&destination).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(release).join(file), destination.join(file)).unwrap();
        }
    }
    let proof = author.join("package.proof");
    let selected = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&selected), 7);
    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, "check"));
    }
    let body = author.join("linear_owning_set.truss");
    let source = fs::read_to_string(&body).unwrap();
    let pop = "pop_initialized(updated);";
    assert_eq!(source.matches(pop).count(), 1);
    fs::write(body, source.replace(pop, "();")).unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, "update"), &["remove"]);
        assert_eq!(fs::read(&proof).unwrap(), selected);
    }
}

#[test]
fn both_compilers_replay_scoped_record_reserve_and_append() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [c0, self_hosted.as_path()];
    let api = include_str!("../../../library/collections/word-counts/word_counts.truss");
    let implementation =
        include_str!("../../../library/collections/word-counts/linear/linear_word_counts.truss");
    let records = api.split_once("record CountChange").unwrap().0;
    let append_bytes = &implementation[implementation
        .find("    private function append_bytes(")
        .unwrap()
        ..implementation
            .find("    private function increment_row(")
            .unwrap()];
    for (member, next, first_clause, inventory, mutations) in [
        (
            "insert_with_bytes",
            "    private function insert(",
            "        requires ",
            (3, 8),
            [
                (
                    "reserve_extra<CountEntry>(rows_input, 1, ROW_LIMIT)",
                    "reserve_extra<CountEntry>(rows_input, 0, ROW_LIMIT)",
                ),
                (
                    "                and same_elements_range(result.entries, old(rows), 0, old(rows.len))\n",
                    "",
                ),
            ],
        ),
        (
            "insert",
            "    function observe(",
            "        ensures ",
            (4, 28),
            [
                (
                    "reserve_extra<UInt8>(bytes_input, key.len, BYTE_LIMIT)",
                    "reserve_extra<UInt8>(bytes_input, 0, BYTE_LIMIT)",
                ),
                (
                    "                    and same_elements_range(table.bytes, old(bytes), 0, old(bytes.len))\n",
                    "",
                ),
            ],
        ),
    ] {
        let owner = fixture.0.join(member);
        fs::create_dir_all(&owner).unwrap();
        let contract = owner.join("packages/example/record-reserve/1.0.0");
        fs::create_dir_all(&contract).unwrap();
        let start = implementation
            .find(&format!("    private function {member}("))
            .unwrap();
        let end = implementation.find(next).unwrap();
        let support = &implementation[implementation
            .find("    private function append_entry(")
            .unwrap()..start];
        let declaration_and_body =
            implementation[start..end].replacen("    private function", "    function", 1);
        let (declaration, body) = declaration_and_body.split_once("    {\n").unwrap();
        let header = declaration
            .split_once(first_clause)
            .unwrap()
            .0
            .replace(" effects { host_io, read(key) }", "");
        let interface = declaration.replace(" imports V = Vec", "");
        fs::write(
            contract.join("package.truss"),
            "package \"example/record-reserve\" {}\n",
        )
        .unwrap();
        fs::write(
            contract.join("word_counts.truss"),
            format!("{records}\ncontract WordCounts {{\n{interface}}}\n"),
        )
        .unwrap();
        fs::write(
            owner.join("package.truss"),
            r#"package "example/linear-record-reserve" {
    requires WordCounts from "example/record-reserve" version "1.0.0"
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
"#,
        )
        .unwrap();
        compiler_package::copy_dependencies(&owner);
        let constants = implementation
            .lines()
            .filter(|line| {
                line.starts_with("    const BYTE_LIMIT:")
                    || line.starts_with("    const ROW_LIMIT:")
            })
            .collect::<Vec<_>>()
            .join("\n");
        let body = format!(
            "implementation LinearWordCounts of WordCounts {{\n{constants}\n\n{append_bytes}{support}{header}    {{\n{body}}}\n"
        );
        let source = owner.join("linear_word_counts.truss");
        fs::write(&source, &body).unwrap();
        let run = |compiler: &Path, path: &Path, args: &[&str]| {
            bounded_output(Command::new(compiler).current_dir(path).args(args))
        };
        succeed(run(c0, &contract, &["lock"]));
        succeed(run(c0, &contract, &["proof", "update"]));
        let proof = owner.join("package.proof");
        let mut expected = Vec::new();
        for writer in compilers {
            succeed(run(writer, &owner, &["lock"]));
            succeed(run(writer, &owner, &["proof", "update"]));
            let published = fs::read(&proof).unwrap();
            assert_eq!(proof_inventory(&published), inventory);
            if member == "insert_with_bytes" && !expected.is_empty() {
                assert_eq!(published, expected);
            }
            for reader in compilers {
                succeed(run(reader, &owner, &["proof", "check"]));
                succeed(run(reader, &owner, &["check", "--replay-only"]));
            }
            fs::remove_file(&proof).unwrap();
            expected = published;
        }
        fs::write(&proof, &expected).unwrap();
        for (before, after) in mutations {
            let change = body.replace(before, after);
            assert_ne!(change, body);
            fs::write(&source, change).unwrap();
            for compiler in compilers {
                succeed(run(compiler, &owner, &["lock"]));
                assert_rejected(
                    &run(compiler, &owner, &["proof", "update"]),
                    &["package.proof"],
                );
                assert_eq!(fs::read(&proof).unwrap(), expected);
            }
        }
    }
}

#[test]
fn both_compilers_replay_erased_capture_provenance() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let author = fixture.0.join("capture-author");
    let contract = author.join("packages/example/alias-capture/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/alias-capture\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        r#"contract AliasCapture {
    function probe() -> UInt8 terminates

    function preserve() -> ()
        requires erased_byte_argument(history, block_width(64))
        ensures erased_byte_result(next_history, block_width(64),
            captured_length(next_history) == captured_length(history)
            and block_quotient(captured_bytes(next_history), 64) == block_quotient(captured_bytes(history), 64)
            and block_quotient(captured_bytes(next_history), 64) <= captured_length(history)
            and same_sequence(byte_window(captured_bytes(next_history), 0, captured_length(next_history)),
                byte_window(captured_bytes(history), 0, captured_length(history))))
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-alias-capture" {
    requires AliasCapture from "example/alias-capture" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineAliasCapture of AliasCapture {
    function probe() -> UInt8 { 7 }

    function preserve() -> () {
        with_erased(preserve_inner(), erased_in(history), erased_out(next_history));
    }

    private function preserve_inner() -> ()
        requires erased_byte_argument(input_capture, block_width(64))
        ensures erased_byte_result(output_capture, block_width(64),
            captured_length(output_capture) == captured_length(input_capture)
            and block_quotient(captured_bytes(output_capture), 64) == block_quotient(captured_bytes(input_capture), 64)
            and block_quotient(captured_bytes(output_capture), 64) <= captured_length(input_capture)
            and same_sequence(byte_window(captured_bytes(output_capture), 0, captured_length(output_capture)),
                byte_window(captured_bytes(input_capture), 0, captured_length(input_capture))))
        terminates
    {
        proof {
            assert capture_bytes(output_capture, byte_window(captured_bytes(input_capture), 0, captured_length(input_capture)))
        }
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = Some(fs::read(&proof).unwrap());
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    let consumer = fixture.0.join("capture-consumer");
    for (name, directory, body) in [
        ("alias-capture", &contract, "contract.truss"),
        ("inline-alias-capture", &author, "provider.truss"),
    ] {
        let target = consumer.join("packages/example").join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(directory.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/capture-consumer" {
    requires AliasCapture from "example/alias-capture" version "1.0.0"
    bind AliasCapture to provider "example/inline-alias-capture" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports A = AliasCapture {
    let payload: [UInt8; 3] = [1, 7, 3]
    proof { assert capture_bytes(history, byte_window(payload, 0, payload.len)) }
    with_erased(A.preserve(), erased_in(history), erased_out(next_history));
    proof { assert captured_length(next_history) == 3 }
    if A.probe() != 7 { return 1 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
    for (from, to) in [
        (
            "assert capture_bytes(output_capture, byte_window(captured_bytes(input_capture), 0, captured_length(input_capture)))",
            "assert capture_bytes(output_capture, arbitrary_bytes(0))",
        ),
        (
            "assert capture_bytes(output_capture,",
            "assert capture_bytes(input_capture,",
        ),
        ("erased_out(next_history)", "erased_out(wrong_history)"),
        (", erased_in(history),", ","),
    ] {
        assert_eq!(implementation.matches(from).count(), 1);
        fs::write(&source, implementation.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "preserve"],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_typed_allocation_and_cleanup() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("allocation-author");
    let contract = author.join("packages/example/byte-map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let api = include_str!("../../../library/collections/byte-map/byte_map.truss");
    let code = include_str!("../../../library/collections/byte-map/linear/linear_byte_map.truss");
    let records = api.split_once("record ByteHit").unwrap().0;
    let after = |source: &'static str, first: &str, last: &str| {
        source
            .split_once(first)
            .unwrap()
            .1
            .split_once(last)
            .unwrap()
            .0
    };
    let empty = after(api, "    function empty(", "    function lookup(").replace(
        "and table.arena.len == 0 and table.arena.capacity == 0,",
        "and table.arena.len == 0 and table.arena.capacity == 0 and no_entries(snapshot(table.rows)),",
    );
    assert!(empty.contains("no_entries(snapshot(table.rows))"));
    let empty_body = after(
        code,
        "    function empty(",
        "    private function fingerprint(",
    );
    let workspace = after(
        code,
        "    private function compact_workspace(",
        "    private function rebuild(",
    );
    let (declaration, body) = workspace.split_once("    {\n").unwrap();
    let signature = declaration.split_once("\n        effects").unwrap().0;
    let transfer_start = code.find("    private function allocation_size(").unwrap();
    let reserve_start = code.find("    private function reserve(").unwrap();
    let helpers = &code[transfer_start..reserve_start];
    let constants = after(
        code,
        "implementation LinearByteMap of ByteMap {\n",
        "    private record ReserveFailure",
    );
    let failure_record = after(
        code,
        "    private record ReserveFailure",
        "    function empty(",
    );
    let reserve = after(
        code,
        "    private function reserve(",
        "    private function pad(",
    );
    let (reserve_declaration, reserve_body) = reserve.split_once("    {\n").unwrap();
    let reserve_header = reserve_declaration.split_once(" effects {").unwrap().0;
    let reserve_spec = reserve_declaration
        .replace("ROW_LIMIT", "288230376151711743")
        .replace("BYTE_LIMIT", "9223372036854775807");
    fs::write(
        contract.join("package.truss"),
        "package \"example/byte-map\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("byte_map.truss"), format!("{records}record ReserveFailure{failure_record}contract ByteMap {{\n    model predicate no_entries(rows: Seq<ByteRow>) {{ forall(row, rows.len, rows[row].offset == 0) }}\n    function empty({empty}    function compact_workspace({declaration}    function reserve({reserve_spec}}}\n")).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/linear-byte-map" {
    requires ByteMap from "example/byte-map" version "1.0.0"
}
"#,
    )
    .unwrap();
    let provider = author.join("linear_byte_map.truss");
    let source = format!(
        "implementation LinearByteMap of ByteMap {{\n{constants}    function empty({empty_body}    function compact_workspace({signature} {{\n{body}{helpers}    function reserve({reserve_header} {{\n{reserve_body}}}\n"
    );
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, root: &Path, options: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(options),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut artifact = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        if let Some(previous) = &artifact {
            assert_eq!(previous, &authored);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        artifact = Some(authored);
        fs::remove_file(&proof).unwrap();
    }
    let published = artifact.unwrap();
    assert_eq!(proof_claim_count(&published), 5);
    fs::write(&proof, &published).unwrap();
    for (expected, invalid, diagnostic) in [
        (
            "allocate<UInt8>(size)",
            "allocate<UInt8>(count)",
            "compact_workspace",
        ),
        (
            "release_storage(rows_workspace)",
            "()",
            "released or transferred",
        ),
        (
            "allocation_size(rows.capacity, rows.len + 1, ROW_LIMIT)",
            "allocation_size(rows.capacity, rows.len, ROW_LIMIT)",
            "reserve",
        ),
    ] {
        assert_eq!(source.matches(expected).count(), 1);
        fs::write(&provider, source.replace(expected, invalid)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &[diagnostic],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_fixed_capture_history() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let author = fixture.0.join("history-author");
    let contract = author.join("packages/example/capture-history/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/capture-history\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        r#"contract CaptureHistory {
    function seed(extent: UInt64) -> UInt8
        requires erased_byte_argument(history, extent)
        requires extent != 0
        ensures result == 7
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-capture-history" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineCaptureHistory of CaptureHistory {
    function seed(extent: UInt64) -> UInt8 {
        with_erased(seed_private(extent), erased_in(history))
    }

    private function seed_private(extent: UInt64) -> UInt8
        requires erased_byte_argument(local_history, extent)
        requires extent != 0
        ensures result == 7
        terminates
    {
        let mutable chain: [UInt32; 2] = [7, 11]
        proof {
            assert block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(local_history), 1, extent - 1), 0, 1, 0)
        }
        7
    }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 1
        terminates
    {
        chain[0] = UInt32(chunk[0])
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = Some(fs::read(&proof).unwrap());
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    let consumer = fixture.0.join("history-consumer");
    for (name, directory, body) in [
        ("capture-history", &contract, "contract.truss"),
        ("inline-capture-history", &author, "provider.truss"),
    ] {
        let target = consumer.join("packages/example").join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(directory.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/history-consumer" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
    bind CaptureHistory to provider "example/inline-capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports H = CaptureHistory {
    let payload: [UInt8; 3] = [1, 7, 3]
    proof { assert capture_bytes(history, byte_window(payload, 0, payload.len)) }
    let answer = with_erased(H.seed(3), erased_in(history))
    if answer != 7 { return 1 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
    for (from, to, member) in [
        ("[32, 7, 11]", "[32, 7, 12]", "seed_private"),
        ("1, extent - 1)", "1, extent)", "seed_private"),
        ("seed_private(extent)", "seed_private(extent - 1)", "seed"),
    ] {
        assert_eq!(implementation.matches(from).count(), 1);
        fs::write(&source, implementation.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", member],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_erased_history_across_ranked_loops() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let author = fixture.0.join("history-author");
    let contract = author.join("packages/example/capture-history/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/capture-history\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        r#"contract CaptureHistory {
    function join(extent: UInt64, input: &Slice<UInt8>) -> ()
        requires erased_byte_argument(history, extent)
        requires extent + input.len <= 32
        ensures erased_byte_result(joined, extent + input.len,
            same_sequence(byte_window(captured_bytes(joined), 0, extent + input.len),
                byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(input, 0, input.len))))
        terminates

    function seed(extent: UInt64, input: &Slice<UInt8>) -> ()
        effects { read(input) }
        requires erased_byte_argument(history, extent)
        requires extent == 0 and input.len == 1
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-capture-history" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineCaptureHistory of CaptureHistory {
    function join(extent: UInt64, input: &Slice<UInt8>) -> () {
        proof {
            assert capture_bytes(joined, byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(input, 0, input.len)))
        }
        let mutable seen: UInt64 = 0
        while seen < extent
            invariant seen <= extent
            invariant capture_extent(joined, extent + input.len)
            invariant same_sequence(byte_window(captured_bytes(joined), 0, extent + input.len),
                byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(input, 0, input.len)))
            decreases extent - seen
        {
            seen = seen + 1
        }
    }

    function seed(extent: UInt64, input: &Slice<UInt8>) -> () {
        with_erased(seed_private(extent, input), erased_in(history));
    }

    private function seed_private(extent: UInt64, input: &Slice<UInt8>) -> ()
        effects { read(input) }
        requires erased_byte_argument(local_history, extent)
        requires extent == 0 and input.len == 1
        terminates
    {
        let mutable chain: [UInt32; 2] = [7, 11]
        proof {
            assert capture_bytes(joined, byte_concat(byte_window(captured_bytes(local_history), 0, extent), byte_window(input, 0, input.len)))
            assert block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(joined), 0, 1), 0, 1, 0)
        }
        step(&mutable chain, input)
        proof {
            assert block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(joined), 0, 1), 1, 1, 0)
            assert capture_bytes(extended, byte_concat(byte_window(captured_bytes(joined), 0, 1), byte_window(input, 0, input.len)))
            assert block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(extended), 0, 2), 1, 1, 0)
        }
    }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 1
        terminates
    {
        chain[0] = UInt32(chunk[0])
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = Some(fs::read(&proof).unwrap());
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    let consumer = fixture.0.join("history-consumer");
    for (name, directory, body) in [
        ("capture-history", &contract, "contract.truss"),
        ("inline-capture-history", &author, "provider.truss"),
    ] {
        let target = consumer.join("packages/example").join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(directory.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/history-consumer" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
    bind CaptureHistory to provider "example/inline-capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports H = CaptureHistory {
    let payload: [UInt8; 3] = [1, 7, 3]
    proof { assert capture_bytes(history, byte_window(payload, 0, payload.len)) }
    let suffix: [UInt8; 2] = [5, 9]
    with_erased(H.join(3, &suffix), erased_in(history), erased_out(joined));
    proof { assert captured_length(joined) == 5 }
    proof { assert capture_bytes(empty, arbitrary_bytes(0)) }
    let single: [UInt8; 1] = [5]
    with_erased(H.seed(0, &single), erased_in(empty));
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
    for (from, to, member) in [
        (
            "assert capture_bytes(joined, byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(input, 0, input.len)))",
            "assert capture_bytes(joined, byte_concat(byte_window(input, 0, input.len), byte_window(captured_bytes(history), 0, extent)))",
            "join",
        ),
        (
            "seen = seen + 1",
            "proof { assert capture_bytes(joined, arbitrary_bytes(0)) }\n            seen = seen + 1",
            "join",
        ),
        (
            "step(&mutable chain, input)",
            "let other: [UInt8; 1] = [17]\n        step(&mutable chain, &other)",
            "seed_private",
        ),
    ] {
        assert_eq!(implementation.matches(from).count(), 1);
        fs::write(&source, implementation.replacen(from, to, 1)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", member],
            );
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_checked_word_count_observation() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [c0, self_hosted.as_path()];
    let owner = fixture.0.join("inline-checked-read");
    let contract = owner.join("packages/example/checked-read/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "example/inline-checked-read" {
    requires ReadWindow from "example/checked-read" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "example/checked-read" {}
"#,
    )
    .unwrap();
    let interface = r#"record Slot { start: UInt64 }
record Span { index: UInt64, start: UInt64 }
record Owners { rows: Storage<Slot>, bytes: Storage<UInt8> }
record FoundSpan { owners: Owners, index: UInt64, start: UInt64 }
enum Observation { Found(FoundSpan), Missing(Owners) }

record Rejected { owners: Owners, reason: UInt64 }

contract ReadWindow {
    function observe(rows: Storage<Slot>, bytes: Storage<UInt8>, index: UInt64, width: UInt64)
        -> Observation
        ensures match result {
            Found(found) => same_bytes(found.owners.bytes, found.start, found.owners.bytes, found.start, width)
                and width <= found.owners.bytes.len
                and exists(i, old(rows.len), old(rows[i].start) == found.start, found.index),
            Missing(_) => true,
        }
        terminates
    function forward(owners: Owners, index: UInt64, width: UInt64)
        -> Result<Owners, Rejected> terminates
}
"#;
    let contract_source = contract.join("contract.truss");
    fs::write(&contract_source, interface).unwrap();
    let implementation = r#"implementation InlineReadWindow of ReadWindow {
    private function inspect(rows: &Slice<Slot>, bytes: &Slice<UInt8>, index: UInt64, width: UInt64)
        -> Option<Span> effects { read(rows), read(bytes) }
        ensures match result {
            Some(span) => if span.index < rows.len {
                span.start == rows[span.index].start and same_bytes(bytes, span.start, bytes, span.start, width)
            } else { false },
            None => true,
        }
        terminates
    {
        if index < rows.len {
            let start = rows[index].start
            if start <= bytes.len and width <= bytes.len - start { return Some(Span { index: index, start: start }) }
        }
        None
    }

    function observe(rows: Storage<Slot>, bytes: Storage<UInt8>, index: UInt64, width: UInt64) -> Observation {
        match inspect(&rows, &bytes, index, width) {
            Some(span) => Found(FoundSpan { owners: Owners { rows: rows, bytes: bytes }, index: span.index, start: span.start }),
            None => Missing(Owners { rows: rows, bytes: bytes }),
        }
    }
    function forward(owners: Owners, index: UInt64, width: UInt64)
        -> Result<Owners, Rejected>
    {
        match observe(owners.rows, owners.bytes, index, width) {
            Found(found) => Success(found.owners),
            Missing(missed) => Error(Rejected { owners: missed, reason: 0 }),
        }
    }
}
"#;
    let source = owner.join("provider.truss");
    fs::write(&source, implementation).unwrap();

    let run = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let published = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&published), (3, 1));
        if !accepted.is_empty() {
            assert_eq!(published, accepted);
        }
        accepted = published;
        for reader in compilers {
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();

    for (old, new) in [
        (
            " and same_bytes(bytes, span.start, bytes, span.start, width)",
            "",
        ),
        (
            "index: span.index, start: span.start",
            "index: 0, start: span.start",
        ),
    ] {
        assert_eq!(implementation.matches(old).count(), 1);
        fs::write(&source, implementation.replace(old, new)).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof", "observe"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }

    fs::write(&source, implementation).unwrap();
    fs::write(
        &contract_source,
        interface.replace(
            "-> Result<Owners, Rejected> terminates",
            r#"-> Result<Owners, Rejected>
        ensures match result {
            Success(pair) => same_allocation(pair.bytes, old(owners.bytes)),
            Error(_) => true,
        }
        terminates"#,
        ),
    )
    .unwrap();
    succeed(run(c0, &contract, &["lock"]));
    succeed(run(c0, &contract, &["proof", "update"]));
    for compiler in compilers {
        succeed(run(compiler, &owner, &["lock"]));
        assert_rejected(
            &run(compiler, &owner, &["proof", "update"]),
            &["package.proof", "forward"],
        );
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_replay_whole_private_byte_frames() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let author = fixture.0.join("history-author");
    let contract = author.join("packages/example/capture-history/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/capture-history\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        r#"contract CaptureHistory {
    opaque owned type State

    function mutate(state: &mutable State, permit: Bool) -> Bool
        effects { read(state), write(state) }
        ensures result == permit and if result { true } else { unchanged(state) }
        terminates

    function first(state: &State) -> UInt8 effects { read(state) } terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-capture-history" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineCaptureHistory of CaptureHistory {
    representation State { bytes: [UInt8; 3] }

    function mutate(state: &mutable State, permit: Bool) -> Bool {
        update(state, permit)
    }

    private function update(state: &mutable State, permit: Bool) -> Bool
        effects { read(state), write(state) }
        ensures result == permit and if result { true } else { unchanged(state) }
        terminates
    {
        if permit == false { return false }
        store(&mutable state.bytes)
        true
    }

    private function store(bytes: &mutable Slice<UInt8>) -> ()
        effects { write(bytes) }
        requires bytes.len == 3
        terminates
    {
        bytes[0] = 9
    }

    function first(state: &State) -> UInt8 { inspect(&state.bytes) }

    private function inspect(bytes: &Slice<UInt8>) -> UInt8
        effects { read(bytes) }
        requires bytes.len == 3
        terminates
    { bytes[0] }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let written = fs::read(&proof).unwrap();
        if let Some(expected) = &evidence {
            assert_eq!(expected, &written);
        }
        evidence = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    let altered = implementation.replacen(
        "if permit == false { return false }",
        "if permit == false { store(&mutable state.bytes); return false }",
        1,
    );
    fs::write(&source, altered).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "update"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_frame_readonly_rows_at_a_byte_writer_call() {
    const CONTRACT: &str = include_str!("../fixtures/mixed-byte-writer/contract.truss");
    const PROVIDER: &str = include_str!("../fixtures/mixed-byte-writer/provider.truss");
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("mixed-byte-writer");
    let contract = package.join("packages/example/row-byte/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/row-byte\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("contract.truss"), CONTRACT).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "example/inline-row-byte" {
    requires RowsToBytes from "example/row-byte" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = package.join("provider.truss");
    fs::write(&source, PROVIDER).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(directory)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock", "--offline"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, &package, &["lock", "--offline"]));
    for compiler in compilers {
        succeed(command(compiler, &package, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &package, &["proof", "check"]));
        }
        fs::remove_file(package.join("package.proof")).unwrap();
    }

    let stale_output = PROVIDER.replace(
        "            assert count <= 1\n",
        "            assert count <= 1\n            assert scratch[0] == 19\n",
    );
    fs::write(&source, stale_output).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &package, &["proof", "update"]),
            &["package.proof", "encode"],
        );
    }
}

#[test]
fn both_compilers_replay_first_match_from_a_checked_locator() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let author = fixture.0.join("first-match-author");
    let contract = author.join("packages/example/owning-set/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let api = include_str!("../../../library/collections/owning-set/owning_set.truss");
    let implementation =
        include_str!("../../../library/collections/owning-set/linear/linear_owning_set.truss");
    let prefix = api.split_once("    function empty(").unwrap().0;
    let find = api
        .split_once("    function find(")
        .unwrap()
        .1
        .split_once("    function at(")
        .unwrap()
        .0;
    let head = implementation.split_once("    function empty(").unwrap().0;
    let body = implementation
        .split_once("    private function locate(")
        .unwrap()
        .1
        .split_once("    function at(")
        .unwrap()
        .0;
    fs::write(
        contract.join("package.truss"),
        "package \"example/owning-set\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("owning_set.truss"),
        format!("{prefix}    function find({find}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/linear-owning-set" {
    requires OwningSet from "example/owning-set" version "1.0.0"
}
"#,
    )
    .unwrap();
    let provider = author.join("linear_owning_set.truss");
    let source = format!("{head}    private function locate({body}}}\n");
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut prior = None;
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let exact = fs::read(&proof).unwrap();
        if let Some(previous) = &prior {
            assert_eq!(previous, &exact);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        prior = Some(exact);
        fs::remove_file(&proof).unwrap();
    }
    let approved = prior.unwrap();
    assert_eq!(proof_claim_count(&approved), 2);
    fs::write(&proof, &approved).unwrap();
    for (needle, replacement, member) in [
        (
            "Some(index) } else { None }",
            "Some(index + 1) } else { None }",
            "find",
        ),
        (
            "keys[index].key == key { return index }",
            "keys[index].key != key { return index }",
            "locate",
        ),
    ] {
        assert_eq!(source.matches(needle).count(), 1);
        fs::write(&provider, source.replace(needle, replacement)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &author, &["proof", "update"]), &[member]);
            assert_eq!(fs::read(&proof).unwrap(), approved);
        }
    }
}

#[test]
fn both_compilers_replay_record_reserve_with_entry_prefix() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let compilers = [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ];
    let author = fixture.0.join("record-reserve-author");
    let packages = author.join("packages/truss");
    let contract = packages.join("collections/owning-set/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    for (name, source, body) in [
        ("collections/vec", "vec", "vec.truss"),
        ("collections/vec/inline", "vec/inline", "inline_vec.truss"),
    ] {
        let destination = packages.join(name).join("1.0.0");
        fs::create_dir_all(&destination).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(source).join(file), destination.join(file)).unwrap();
        }
    }
    let api = include_str!("../../../library/collections/owning-set/owning_set.truss");
    let implementation =
        include_str!("../../../library/collections/owning-set/linear/linear_owning_set.truss");
    let region = |text: &'static str, start: &str, end: &str| {
        text.split_once(start).unwrap().1.split_once(end).unwrap().0
    };
    let declarations = api.split_once("    function empty(").unwrap().0;
    let insert = region(api, "    function insert(", "    function remove(");
    let head = implementation.split_once("    function empty(").unwrap().0;
    let locate = region(
        implementation,
        "    private function locate(",
        "    function find(",
    );
    let body = region(
        implementation,
        "    function insert(",
        "    function remove(",
    );
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/owning-set\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("owning_set.truss"),
        format!("{declarations}    function insert({insert}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/owning-set/linear" {
    requires OwningSet from "truss/collections/owning-set" version "1.0.0"
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source =
        format!("{head}    private function locate({locate}    function insert({body}}}\n");
    let provider = author.join("linear_owning_set.truss");
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut approved = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        approved = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&approved), 2);
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        assert_eq!(fs::read(&proof).unwrap(), approved);
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &approved).unwrap();
    for (expected, replacement) in [
        (
            "initialize_next(ready, SetEntry { key: key })",
            "initialize_next(ready, SetEntry { key: 0 })",
        ),
        (
            "InsertFailed(failure.original, reason)",
            "InsertFailed(failure.original, SizeOverflow)",
        ),
    ] {
        assert_eq!(source.matches(expected).count(), 1);
        fs::write(&provider, source.replace(expected, replacement)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["insert"],
            );
            assert_eq!(fs::read(&proof).unwrap(), approved);
        }
    }
}

#[test]
fn both_compilers_replay_computed_digest_after_checked_copy() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256-definition");
    let author = fixture.0.join("reference-digest-provider");
    let contract = author.join("packages/example/reference-digest/1.0.0");
    let consumer = fixture.0.join("reference-digest-consumer");
    let copy_release = |source: &Path, destination: &Path, body: &str| {
        fs::create_dir_all(destination).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(source.join(file), destination.join(file)).unwrap();
        }
    };
    for package in [&author, &contract, &consumer] {
        let local = package.join("packages/truss");
        copy_release(
            &library,
            &local.join("crypto/sha256-definition/1.0.0"),
            "sha256_definition.truss",
        );
        copy_release(
            &library.join("inline"),
            &local.join("crypto/sha256-definition/inline/1.0.0"),
            "inline_sha256_definition.truss",
        );
    }
    let reference = r#"    requires Sha256VerifiedDefinition from "truss/crypto/sha256-definition" version "1.0.0"
    bind Sha256VerifiedDefinition to provider "truss/crypto/sha256-definition/inline" version "1.0.0"
"#;
    fs::write(
        contract.join("package.truss"),
        format!("package \"example/reference-digest\" {{\n{reference}}}\n"),
    )
    .unwrap();
    let identity = "61ace81f3aee09555acece1cd93b81fa65834f16ab2d822841c6b3e6a566e996";
    fs::write(
        contract.join("reference_digest.truss"),
        format!(
            r#"contract ReferenceDigest {{
    model predicate digest_bytes(output: &Slice<UInt8>, input: &Slice<UInt8>) {{
        computed_bytes(Sha256VerifiedDefinition.emit_reference, "{identity}",
            byte_window(output, 0, 32), byte_window(input, 0, input.len))
    }}
    function compute(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> ()
        effects {{ write(output), read(input) }}
        requires output.len == 32 and input.len <= 2305843009213693951
        ensures digest_bytes(output, input)
        terminates
}}
"#,
        ),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        format!(
            "package \"example/inline-reference-digest\" {{\n    requires ReferenceDigest from \"example/reference-digest\" version \"1.0.0\"\n{reference}}}\n"
        ),
    )
    .unwrap();
    let implementation = r#"implementation InlineReferenceDigest of ReferenceDigest {
    function compute(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> () {
        compute_private(output, input)
    }

    private function compute_private(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> () imports Ref = Sha256VerifiedDefinition
        effects { write(output), read(input) }
        requires output.len == 32 and input.len <= 2305843009213693951
        ensures digest_bytes(output, input)
        terminates
    {
        let mutable scratch: [UInt8; 32] = [0; 32]
        Ref.emit_reference(&mutable scratch, input)
        copy(&scratch, output)
    }

    private function copy(source: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
        effects { write(output), read(source) }
        requires output.len == 32 and source.len == 32
        ensures same_bytes(output, 0, source, 0, 32)
        terminates
    {
        let mutable at: UInt64 = 0
        while at < output.len
            invariant at <= output.len
            invariant same_bytes(output, 0, source, 0, at)
            decreases output.len - at
        {
            output[at] = source[at]
            at = at + 1
        }
    }

    private function overwrite(source: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
        effects { write(output) }
        requires output.len == 32
        terminates
    {
        output[0] = 0
    }
}
"#;
    let source = author.join("inline_reference_digest.truss");
    fs::write(&source, implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let written = fs::read(&proof).unwrap();
        if let Some(expected) = &evidence {
            assert_eq!(expected, &written);
        }
        evidence = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    for (name, directory, body) in [
        ("reference-digest", &contract, "reference_digest.truss"),
        (
            "inline-reference-digest",
            &author,
            "inline_reference_digest.truss",
        ),
    ] {
        copy_release(
            directory,
            &consumer.join("packages/example").join(name).join("1.0.0"),
            body,
        );
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/checked-digest-consumer" {
    requires ReferenceDigest from "example/reference-digest" version "1.0.0"
    bind ReferenceDigest to provider "example/inline-reference-digest" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports D = ReferenceDigest {
    let mutable digest: [UInt8; 32] = [11; 32]
    let expected: [UInt8; 32] = [
        186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
        176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173,
    ]
    D.compute(&mutable digest, &"abc")
    let mutable index: UInt64 = 0
    while index < expected.len {
        if digest[index] != expected[index] { return 1 }
        index = index + 1
    }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["check", "--replay-only"]));
        succeed(command(compiler, &consumer, &["run"]));
    }
    let wrong = implementation.replacen("copy(&scratch, output)", "overwrite(&scratch, output)", 1);
    assert_ne!(wrong, implementation);
    fs::write(&source, wrong).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "compute"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_typed_scalar_pop_loop() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let owner = fixture.0.join("inline-clear-index");
    let contract = owner.join("packages/example/clear-index/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-clear-index\" { requires ClearIndex from \"example/clear-index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/clear-index\" {}\n",
    )
    .unwrap();

    let provider =
        include_str!("../../../library/collections/word-counts/linear/linear_word_counts.truss");
    let partial = provider
        .split_once("    private function empty_index(")
        .unwrap()
        .1
        .split_once("    function observe_bounded_entry(")
        .unwrap()
        .0;
    fs::write(
        contract.join("contract.truss"),
        r#"record Row { count: UInt64 }
record Owners { rows: Storage<Row>, words: Storage<UInt64> }

contract ClearIndex {
    function clear(rows: Storage<Row>, words: Storage<UInt64>) -> Owners
        ensures result.words.len == 0 and same_elements(result.rows, old(rows))
        terminates
}
"#,
    )
    .unwrap();
    let implementation = format!(
        r#"implementation InlineClearIndex of ClearIndex {{
    private function empty_index({partial}
    function clear(rows: Storage<Row>, words: Storage<UInt64>) -> Owners {{
        Owners {{ rows: rows, words: empty_index(words) }}
    }}
}}
"#
    );
    let source = owner.join("provider.truss");
    fs::write(&source, &implementation).unwrap();
    let run = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    let proof = owner.join("package.proof");
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&evidence), (2, 0));
        if !expected.is_empty() {
            assert_eq!(evidence, expected);
        }
        expected = evidence;
        for reader in compilers {
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();
    for (old, new) in [
        ("slots.len > 0", "slots.len > 1"),
        ("decreases slots.len", "decreases slots.capacity"),
    ] {
        assert_eq!(implementation.matches(old).count(), 1);
        fs::write(&source, implementation.replace(old, new)).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &owner, &["lock"]));
            assert_rejected(
                &run(compiler, &owner, &["proof", "update"]),
                &["package.proof", "empty_index"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
}

#[test]
fn both_compilers_replay_owned_inline_workspace_result() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let author = fixture.0.join("history-author");
    let contract = author.join("packages/example/capture-history/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/capture-history\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        r#"contract CaptureHistory {
    opaque owned type State

    model predicate initialized(state: &State) { abstract }

    function start() -> State
        ensures initialized(result)
        terminates

    function first(state: &State) -> UInt8 effects { read(state) } terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "example/inline-capture-history" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/crypto/sha256/inline/inline_sha256.truss");
    let original = fs::read_to_string(library).unwrap();
    let mut implementation = r#"implementation InlineCaptureHistory of CaptureHistory {
    representation State { workspace: [UInt8; 104] }

    const COUNT_BYTES: UInt64 = 8
    const WORKSPACE_BYTES: UInt64 = 104
    const DIGEST_BYTES: UInt64 = 32

    function first(state: &State) -> UInt8 { inspect(&state.workspace) }

    private function inspect(workspace: &Slice<UInt8>) -> UInt8
        effects { read(workspace) }
        requires workspace.len == 104
        terminates
    { workspace[8] }

"#
    .to_owned();
    for (first, next) in [
        ("    model predicate initialized(", "    function absorb("),
        (
            "    private function store_word(",
            "    private function load_chain(",
        ),
        (
            "    private function store_chain(",
            "    private function copy_pending(",
        ),
        (
            "    private function store_count(",
            "    private function read_count(",
        ),
        (
            "    private function encode_big_endian(",
            "    private function write_padding(",
        ),
    ] {
        let start = original.find(first).unwrap();
        let end = start + original[start..].find(next).unwrap();
        // This isolated contract retains the actual byte initialization
        // property. Its separate erased output is exercised by the capture tests.
        implementation.push_str(&original[start..end].replace(
            "        proof { assert capture_bytes(history, arbitrary_bytes(0)) }\n",
            "",
        ));
    }
    implementation.push_str("}\n");
    let source = author.join("provider.truss");
    fs::write(&source, &implementation).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    let proof = author.join("package.proof");
    let mut evidence = None;
    for compiler in compilers {
        succeed(command(compiler, &author, &["lock"]));
        succeed(command(compiler, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let written = fs::read(&proof).unwrap();
        if let Some(expected) = &evidence {
            assert_eq!(expected, &written);
        }
        evidence = Some(written);
        fs::remove_file(&proof).unwrap();
    }
    let published = evidence.unwrap();
    fs::write(&proof, &published).unwrap();
    let consumer = fixture.0.join("history-consumer");
    for (name, directory, body) in [
        ("capture-history", &contract, "contract.truss"),
        ("inline-capture-history", &author, "provider.truss"),
    ] {
        let target = consumer.join("packages/example").join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [body, "package.truss", "package.lock", "package.proof"] {
            fs::copy(directory.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "example/history-consumer" {
    requires CaptureHistory from "example/capture-history" version "1.0.0"
    bind CaptureHistory to provider "example/inline-capture-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports H = CaptureHistory {
    let owner = H.start()
    if H.first(&owner) != 106 { return 1 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
    let changed = implementation.replacen("initialize_workspace(&mutable state.workspace)", "", 1);
    assert_ne!(changed, implementation);
    fs::write(&source, changed).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "start"],
        );
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_keep_owner_products_through_value_branches() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let client = fixture.0.join("owner-products");
    let store = client.join("packages");
    let author = store.join("test/inline-choose/1.0.0");
    let contract = author.join("packages/test/choose/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "test/choose" {}
"#,
    )
    .unwrap();
    fs::write(contract.join("choose.truss"), r#"record Row<Value> { value: Value }
record Bucket { tag: UInt64 }
record Ready<Value> { data: Storage<Row<Value>>, flags: Storage<Bucket> }
record Kept<Value> { flags: Storage<Bucket>, data: Storage<Row<Value>> }
contract Chooser {
    function choose<Value: Integer>(data: Storage<Row<Value>>, flags: Storage<Bucket>, ordered: Bool) -> Kept<Value>
        ensures same_allocation(result.data, old(data)) and same_allocation(result.flags, old(flags))
            and same_elements(result.data, old(data)) and same_elements(result.flags, old(flags))
        terminates
}
"#).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/inline-choose" { requires Chooser from "test/choose" version "1.0.0" }
"#,
    )
    .unwrap();
    let source = author.join("inline.truss");
    let implementation = r#"implementation InlineChoose of Chooser {
    function choose<Value: Integer>(data: Storage<Row<Value>>, flags: Storage<Bucket>, ordered: Bool) -> Kept<Value> {
        let ready: Ready<Value> = if ordered {
            Ready { data: data, flags: flags }
        } else { Ready { flags: flags, data: data } }
        let selected = ready.data
        let cache = ready.flags
        Kept { flags: cache, data: selected }
    }
}
"#;
    fs::write(&source, implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    for package in [&contract, &author] {
        succeed(run(compilers[0], package, &["lock"]));
        succeed(run(compilers[0], package, &["proof", "update"]));
    }
    let proof = author.join("package.proof");
    let expected = fs::read(&proof).unwrap();
    succeed(run(compilers[1], &author, &["check", "--replay-only"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(run(compilers[0], &author, &["check", "--replay-only"]));
    for (old, forged) in [
        (
            "let cache = ready.flags",
            "let duplicate = ready.data\n        let cache = ready.flags",
        ),
        (
            "else { Ready { flags: flags, data: data } }",
            "else { Kept { flags: flags, data: data } }",
        ),
    ] {
        assert_eq!(implementation.matches(old).count(), 1);
        fs::write(&source, implementation.replace(old, forged)).unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &author, &["proof", "update"]), &["choose"]);
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, implementation).unwrap();
    let installed = store.join("test/choose/1.0.0");
    fs::create_dir_all(&installed).unwrap();
    for file in [
        "choose.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(contract.join(file), installed.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/chooser-user" {
    requires Chooser from "test/choose" version "1.0.0"
    bind Chooser to provider "test/inline-choose" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function exercise(order: Bool) -> UInt8 imports C = Chooser effects { host_io } {
    let mutable rows = match allocate<C.Row<Int8>>(1) {
        Success(value) => value, Error(_) => { return 1 },
    }
    let mutable buckets = match allocate<C.Bucket>(1) {
        Success(value) => value, Error(_) => { release_storage(rows); return 2 },
    }
    let row = initialize_next(rows, C.Row { value: -128 })
    let bucket = initialize_next(buckets, C.Bucket { tag: 9 })
    if row == false or bucket == false { release_storage(rows); release_storage(buckets); return 3 }
    let selected = C.choose<Int8>(rows, buckets, order)
    let observed_rows = selected.data
    let observed_buckets = selected.flags
    let ok = if observed_rows.len == 1 and observed_buckets.len == 1 {
        observed_rows[0].value == -128 and observed_buckets[0].tag == 9
    } else { false }
    release_storage(observed_rows)
    release_storage(observed_buckets)
    if ok { 0 } else { 4 }
}
function main() -> UInt8 effects { host_io } {
    if exercise(false) != 0 { return 1 }
    exercise(true)
}
"#,
    )
    .unwrap();
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_checked_fresh_record_owner_call() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let client = fixture.0.join("fresh-record-owner-client");
    let registry = client.join("packages");
    let author = registry.join("test/inline-record-grow/1.0.0");
    let interface = author.join("packages/test/record-grow/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    let vec = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/vec");
    for (name, directory, source) in [
        ("collections/vec", ".", "vec.truss"),
        ("collections/vec/inline", "inline", "inline_vec.truss"),
    ] {
        for store in [author.join("packages"), registry.clone()] {
            let release = store.join("truss").join(name).join("1.0.0");
            fs::create_dir_all(&release).unwrap();
            for file in [source, "package.truss", "package.lock", "package.proof"] {
                fs::copy(vec.join(directory).join(file), release.join(file)).unwrap();
            }
        }
    }
    let declared = r#"record Entry<Key, Value> { key: Key, value: Value }
record Bucket { head: UInt64, next: UInt64 }
record Table<Key, Value> { rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket> }
record Failure<Key, Value> { original: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, reason: AllocationError }
contract Grow {
    function expand<Key: Integer, Value: Integer>(rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, minimum: UInt64)
        -> Result<Table<Key, Value>, Failure<Key, Value>> effects { host_io }
        requires minimum >= 2
        ensures match result {
            Success(table) => same_elements(table.rows, old(rows)) and table.rows.len == old(rows.len)
                and table.rows.capacity >= minimum and table.buckets.len == 0 and table.buckets.capacity == minimum,
            Error(failure) => same_allocation(failure.original, old(rows)) and same_elements(failure.original, old(rows))
                and same_allocation(failure.buckets, old(buckets)) and same_elements(failure.buckets, old(buckets)),
        }
}
"#;
    fs::write(
        interface.join("package.truss"),
        "package \"test/record-grow\" {}\n",
    )
    .unwrap();
    fs::write(interface.join("grow.truss"), declared).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/inline-record-grow" {
    requires Grow from "test/record-grow" version "1.0.0"
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineGrow of Grow {
    private function reserve_buckets(capacity: UInt64) -> Result<Storage<Bucket>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(owner) => owner.len == 0 and owner.capacity == capacity,
            Error(_) => true,
        }
    { allocate<Bucket>(capacity) }

    function expand<Key: Integer, Value: Integer>(rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, minimum: UInt64)
        -> Result<Table<Key, Value>, Failure<Key, Value>> imports V = Vec
    {
        let fresh = match reserve_buckets(minimum) {
            Success(owner) => owner,
            Error(reason) => { return Error(Failure { original: rows, buckets: buckets, reason: reason }) },
        }
        let current = match V.grow<Entry<Key, Value>>(rows, minimum) {
            Success(owner) => owner,
            Error(failure) => { release_storage(fresh); return Error(Failure { original: failure.original, buckets: buckets, reason: failure.reason }) },
        }
        release_storage(buckets)
        Success(Table { rows: current, buckets: fresh })
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    for package in [&interface, &author] {
        succeed(run(compilers[0], package, &["lock"]));
        succeed(run(compilers[0], package, &["proof", "update"]));
    }
    let proof = author.join("package.proof");
    let expected = fs::read(&proof).unwrap();
    assert_eq!(proof_inventory(&expected), (2, 0));
    succeed(run(compilers[1], &author, &["check", "--replay-only"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(run(compilers[0], &author, &["check", "--replay-only"]));
    for moved in [
        "        release_storage(buckets)\n",
        "release_storage(fresh); ",
    ] {
        assert_eq!(implementation.matches(moved).count(), 1);
        fs::write(&source, implementation.replace(moved, "")).unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &author, &["proof", "update"]), &["expand"]);
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, implementation).unwrap();
    let installed = registry.join("test/record-grow/1.0.0");
    fs::create_dir_all(&installed).unwrap();
    for file in [
        "grow.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), installed.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/fresh-owner-client" {
    requires Grow from "test/record-grow" version "1.0.0"
    bind Grow to provider "test/inline-record-grow" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function exercise(start: UInt64, minimum: UInt64) -> UInt8 imports M = Grow effects { host_io }
    requires minimum >= 2
{
    let mutable rows = match allocate<M.Entry<Int8, UInt64>>(start) {
        Success(candidate) => candidate, Error(_) => { return 1 },
    }
    let mutable buckets = match allocate<M.Bucket>(1) {
        Success(candidate) => candidate, Error(_) => { release_storage(rows); return 2 },
    }
    let row_added = initialize_next(rows, M.Entry { key: -128, value: 18446744073709551615 })
    let cache_added = initialize_next(buckets, M.Bucket { head: 7, next: 5 })
    if row_added == false or cache_added == false { release_storage(rows); release_storage(buckets); return 3 }
    match M.expand<Int8, UInt64>(rows, buckets, minimum) {
        Error(failed) => {
            let old = failed.original
            let cache = failed.buckets
            let preserved = if cache.len == 1 { cache[0].head == 7 and cache[0].next == 5 } else { false }
            release_storage(old)
            release_storage(cache)
            if preserved and minimum == 18446744073709551615 { 0 } else { 4 }
        },
        Success(updated) => {
            let current = updated.rows
            let cache = updated.buckets
            let intact = if current.len == 1 { current[0].key == -128 and current[0].value == 18446744073709551615 } else { false }
            let shape = cache.len == 0 and cache.capacity == minimum and current.capacity >= minimum
            release_storage(current)
            release_storage(cache)
            if intact and shape { 0 } else { 5 }
        },
    }
}
function main() -> UInt8 effects { host_io } {
    if exercise(1, 2) != 0 { return 1 }
    if exercise(4, 2) != 0 { return 2 }
    exercise(1, 18446744073709551615)
}
"#).unwrap();
    succeed(run(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &client, &["run"]));
    }

    let wrong_identity = declared.replace(
        "and table.buckets.capacity == minimum",
        "and table.buckets.capacity == minimum and same_allocation(table.buckets, old(buckets))",
    );
    assert_ne!(wrong_identity, declared);
    fs::write(interface.join("grow.truss"), wrong_identity).unwrap();
    succeed(run(compilers[0], &interface, &["lock"]));
    succeed(run(compilers[0], &interface, &["proof", "update"]));
    succeed(run(compilers[0], &author, &["lock"]));
    for compiler in compilers {
        assert_rejected(&run(compiler, &author, &["proof", "update"]), &["expand"]);
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_apply_certified_growth_to_a_generic_record_owner() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let consumer = fixture.0.join("record-grow-consumer");
    let store = consumer.join("packages");
    let provider = store.join("test/inline-record-grow/1.0.0");
    let interface = provider.join("packages/test/record-grow/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    let vec = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/vec");
    for (name, path, source) in [
        ("collections/vec", ".", "vec.truss"),
        ("collections/vec/inline", "inline", "inline_vec.truss"),
    ] {
        for registry in [provider.join("packages"), store.clone()] {
            let release = registry.join("truss").join(name).join("1.0.0");
            fs::create_dir_all(&release).unwrap();
            for file in [source, "package.truss", "package.lock", "package.proof"] {
                fs::copy(vec.join(path).join(file), release.join(file)).unwrap();
            }
        }
    }
    fs::write(
        interface.join("package.truss"),
        "package \"test/record-grow\" {}\n",
    )
    .unwrap();
    fs::write(interface.join("grow.truss"), r#"record Entry<Key, Value> { key: Key, value: Value }
record Bucket { head: UInt64, next: UInt64 }
record Table<Key, Value> { rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket> }
record Failure<Key, Value> { original: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, reason: AllocationError }
contract Grow {
    function expand<Key: Integer, Value: Integer>(rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, minimum: UInt64)
        -> Result<Table<Key, Value>, Failure<Key, Value>> effects { host_io }
        requires minimum >= 2
        ensures match result {
            Success(table) => same_elements(table.rows, old(rows)) and table.rows.len == old(rows.len)
                and table.rows.capacity >= minimum and table.rows.capacity >= 1
                and same_allocation(table.buckets, old(buckets)) and same_elements(table.buckets, old(buckets)),
            Error(failure) => same_allocation(failure.original, old(rows))
                and same_elements(failure.original, old(rows)) and failure.original.capacity == old(rows.capacity)
                and same_allocation(failure.buckets, old(buckets)) and same_elements(failure.buckets, old(buckets)),
        }
}
"#).unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "test/inline-record-grow" {
    requires Grow from "test/record-grow" version "1.0.0"
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineGrow of Grow {
    private function requested(capacity: UInt64, minimum: UInt64) -> UInt64
        requires minimum >= 2
        ensures result >= minimum and result >= capacity
        terminates
    {
        if capacity >= minimum { capacity } else { minimum }
    }

    function expand<Key: Integer, Value: Integer>(rows: Storage<Entry<Key, Value>>, buckets: Storage<Bucket>, minimum: UInt64)
        -> Result<Table<Key, Value>, Failure<Key, Value>> imports V = Vec {
        let target = requested(rows.capacity, minimum)
        let current = match V.grow<Entry<Key, Value>>(rows, target) {
            Success(owner) => owner,
            Error(failure) => { return Error(Failure { original: failure.original, buckets: buckets, reason: failure.reason }) },
        }
        Success(Table { rows: current, buckets: buckets })
    }
}
"#;
    let source = provider.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let run = |compiler: &Path, root: &Path, arguments: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(root).args(arguments))
    };
    for package in [&interface, &provider] {
        succeed(run(compilers[0], package, &["lock"]));
        succeed(run(compilers[0], package, &["proof", "update"]));
    }
    let proof = provider.join("package.proof");
    let expected = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&expected), 2);
    succeed(run(compilers[1], &provider, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(compilers[1], &provider, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    for compiler in compilers {
        succeed(run(compiler, &provider, &["check", "--replay-only"]));
    }

    let installed = store.join("test/record-grow/1.0.0");
    fs::create_dir_all(&installed).unwrap();
    for file in [
        "grow.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), installed.join(file)).unwrap();
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "test/record-grow-consumer" {
    requires Grow from "test/record-grow" version "1.0.0"
    bind Grow to provider "test/inline-record-grow" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(consumer.join("main.truss"), r#"function exercise(start: UInt64, minimum: UInt64) -> UInt8
    imports M = Grow effects { host_io }
    requires minimum >= 2
{
    let mutable rows = match allocate<M.Entry<Int8, UInt64>>(start) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    let buckets = match allocate<M.Bucket>(0) {
        Success(owner) => owner, Error(_) => { release_storage(rows); return 2 },
    }
    if initialize_next(rows, M.Entry { key: -128, value: 18446744073709551615 }) == false {
        release_storage(rows)
        release_storage(buckets)
        return 3
    }
    match M.expand<Int8, UInt64>(rows, buckets, minimum) {
        Error(failed) => {
            let old = failed.original
            let cache = failed.buckets
            let intact = if old.len == 1 { old[0].key == -128 and old[0].value == 18446744073709551615 } else { false }
            release_storage(old)
            release_storage(cache)
            if intact and minimum == 18446744073709551615 { 0 } else { 4 }
        },
        Success(updated) => {
            let result = updated.rows
            let cache = updated.buckets
            let intact = if result.len == 1 { result[0].key == -128 and result[0].value == 18446744073709551615 } else { false }
            let cap = result.capacity
            release_storage(result)
            release_storage(cache)
            if intact and cap >= minimum and minimum < 18446744073709551615 { 0 } else { 5 }
        },
    }
}
function main() -> UInt8 effects { host_io } {
    if exercise(1, 2) != 0 { return 1 }
    if exercise(4, 2) != 0 { return 2 }
    exercise(1, 18446744073709551615)
}
"#).unwrap();
    succeed(run(compilers[0], &consumer, &["lock"]));
    for compiler in compilers {
        succeed(run(compiler, &consumer, &["run"]));
    }
    for (before, after, operation) in [
        ("(rows, target)", "(rows, 0)", "expand"),
        ("original: failure.original", "original: rows", "expand"),
        (
            "requested(rows.capacity, minimum)",
            "requested(rows.capacity, 1)",
            "expand",
        ),
        ("else { minimum }", "else { capacity }", "requested"),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &provider, &["proof", "update"]),
                &[operation],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, implementation).unwrap();
    let selected_vec = provider.join("packages/truss/collections/vec/inline/1.0.0/package.proof");
    fs::remove_file(&selected_vec).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &provider, &["proof", "check"]),
            &["package.proof"],
        );
    }
    fs::copy(vec.join("inline/package.proof"), selected_vec).unwrap();
    let declaration = interface.join("grow.truss");
    let public = fs::read_to_string(&declaration).unwrap();
    let (records, member) = public.split_once("    function expand<").unwrap();
    let (_, clauses) = member.split_once("        requires").unwrap();
    let clauses = clauses.rsplit_once('}').unwrap().0.trim_end();
    fs::write(
        &declaration,
        format!("{records}    function available() -> UInt64\n}}\n"),
    )
    .unwrap();
    let private = implementation
        .replacen(
            "    function expand<",
            r#"    function available() -> UInt64 { 1 }

    private function expand<"#,
            1,
        )
        .replacen(
            "imports V = Vec {",
            &format!("imports V = Vec effects {{ host_io }}\n        requires{clauses}\n    {{"),
            1,
        );
    fs::write(&source, &private).unwrap();
    succeed(run(compilers[0], &interface, &["lock"]));
    succeed(run(compilers[0], &interface, &["proof", "update"]));
    succeed(run(compilers[0], &provider, &["lock"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(compilers[0], &provider, &["proof", "update"]));
    let supporting = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&supporting), 3);
    succeed(run(compilers[1], &provider, &["check", "--replay-only"]));
    fs::remove_file(&proof).unwrap();
    succeed(run(compilers[1], &provider, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), supporting);
    succeed(run(compilers[0], &provider, &["check", "--replay-only"]));
    let wrong_premise = private.replace(
        "requested(rows.capacity, minimum)",
        "requested(rows.capacity, 1)",
    );
    assert_ne!(wrong_premise, private);
    fs::write(&source, wrong_premise).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &provider, &["proof", "update"]), &["expand"]);
        assert_eq!(fs::read(&proof).unwrap(), supporting);
    }
}

#[test]
fn both_compilers_replay_full_linear_scalar_map() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    let client = fixture.0.join("linear-scalar-map");
    let registry = client.join("packages/truss");
    let author = registry.join("collections/scalar-map/linear/1.0.0");
    let interface = author.join("packages/truss/collections/scalar-map/1.0.0");
    for (package, release, source) in [
        ("collections/vec", "vec", "vec.truss"),
        ("collections/vec/inline", "vec/inline", "inline_vec.truss"),
        (
            "collections/scalar-keys",
            "scalar-keys",
            "scalar_keys.truss",
        ),
        (
            "collections/scalar-keys/direct",
            "scalar-keys/direct",
            "direct_scalar_keys.truss",
        ),
    ] {
        for root in [&author, &client] {
            let installed = root.join("packages/truss").join(package).join("1.0.0");
            fs::create_dir_all(&installed).unwrap();
            for file in [source, "package.truss", "package.lock", "package.proof"] {
                fs::copy(library.join(release).join(file), installed.join(file)).unwrap();
            }
        }
    }
    for release in [&author, &interface] {
        fs::create_dir_all(release).unwrap();
    }
    let scalar_map = library.join("scalar-map");
    let bound_copyable = |source: &str, functions: &[&str]| {
        functions.iter().fold(source.to_owned(), |body, name| {
            body.replace(
                &format!("function {name}<Key, Value>"),
                &format!("function {name}<Key: Integer, Value: Integer>"),
            )
        })
    };
    let declared = fs::read_to_string(scalar_map.join("scalar_map.truss")).unwrap();
    fs::write(
        interface.join("scalar_map.truss"),
        bound_copyable(&declared, &["empty", "close"]),
    )
    .unwrap();
    fs::copy(
        scalar_map.join("package.truss"),
        interface.join("package.truss"),
    )
    .unwrap();
    let provider = scalar_map.join("linear");
    let source = fs::read_to_string(provider.join("linear_scalar_map.truss")).unwrap();
    let source = bound_copyable(&source, &["empty", "close", "locate", "write_at"]);
    let body = author.join("linear_scalar_map.truss");
    fs::write(&body, &source).unwrap();
    let manifest = fs::read_to_string(provider.join("package.truss")).unwrap();
    let manifest = if manifest.contains("requires ScalarMap") {
        manifest
    } else {
        manifest.replacen(
            "{\n",
            "{\n    requires ScalarMap from \"truss/collections/scalar-map\" version \"1.0.0\"\n",
            1,
        )
    };
    fs::write(author.join("package.truss"), manifest).unwrap();
    let command = |compiler: &Path, package: &Path, arguments: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(arguments))
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&authored), (8, 0));
        if !evidence.is_empty() {
            assert_eq!(authored, evidence);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = authored;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &evidence).unwrap();
    for (before, after) in [
        ("9223372036854775807 / 16", "9223372036854775807 / 32"),
        ("current, 1, MAX_ROWS)", "current, 0, MAX_ROWS)"),
        (
            "original: failure.original, buckets: buckets, reason: failure.reason",
            "original: current, buckets: buckets, reason: failure.reason",
        ),
        ("if current.len >= limit {", "if current.len > limit {"),
    ] {
        assert_eq!(source.matches(before).count(), 1);
        fs::write(&body, source.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &author, &["proof", "update"]), &["put"]);
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
    }
    fs::write(&body, source).unwrap();
    let installed_interface = registry.join("collections/scalar-map/1.0.0");
    fs::create_dir_all(&installed_interface).unwrap();
    for file in [
        "scalar_map.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), installed_interface.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/linear-scalar-map" {
    requires ScalarMap from "truss/collections/scalar-map" version "1.0.0"
    bind ScalarMap to provider "truss/collections/scalar-map/linear" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::copy(
        scalar_map.join("tests/indexed/generic-put/fixture.truss"),
        client.join("main.truss"),
    )
    .unwrap();
    succeed(command(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
    let vector = author.join("packages/truss/collections/vec/inline/1.0.0/package.proof");
    fs::remove_file(vector).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "check"]),
            &["package.proof"],
        );
    }
}

#[test]
fn both_compilers_replay_generic_record_owner_removal() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let consumer = fixture.0.join("generic-remove-caller");
    let provider = consumer.join("packages/test/generic-remover/1.0.0");
    let interface = provider.join("packages/test/generic-removal/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/generic-removal\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("remove.truss"),
        r#"record ScalarEntry<Key, Value> { key: Key, value: Value }
record ScalarBucket { head: UInt64, next: UInt64 }
record ScalarRemoval<Key, Value> {
    rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, key: Key, value: Value,
}

record Kept<Key, Value> {
    rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, index: UInt64,
}
record Unchanged<Key, Value> {
    original: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>,
}
contract ScalarMap {
    function put_existing<Key: Integer, Value: Integer>(
        rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, key: Key, value: Value, limit: UInt64,
    ) -> Result<Kept<Key, Value>, Unchanged<Key, Value>>
        ensures match result {
            Success(updated) => same_allocation(updated.rows, old(rows))
                and same_allocation(updated.buckets, old(buckets))
                and updated.rows.len == old(rows.len) and updated.buckets.len == old(buckets.len)
                and updated.index == limit and updated.index < updated.rows.len
                and updated.rows[updated.index].key == key and updated.rows[updated.index].value == value,
            Error(failure) => same_allocation(failure.original, old(rows))
                and same_allocation(failure.buckets, old(buckets))
                and failure.original.len == old(rows.len) and failure.buckets.len == old(buckets.len)
                and limit >= failure.original.len,
        }
        terminates

    function remove_at<Key: Integer, Value: Integer>(
        rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, index: UInt64,
    ) -> ScalarRemoval<Key, Value>
        requires index < rows.len
        ensures result.rows.len + 1 == old(rows.len)
            and same_allocation(result.rows, old(rows)) and result.rows.capacity == old(rows.capacity)
            and same_allocation(result.buckets, old(buckets)) and result.buckets.capacity == old(buckets.capacity)
            and result.buckets.len == old(buckets.len)
            and exists(chosen, old(rows.len), old(rows[chosen].key) == result.key, index)
            and exists(chosen, old(rows.len), old(rows[chosen].value) == result.value, index)
            and if index < result.rows.len {
                result.rows[index].key == old(rows[rows.len - 1].key)
                    and result.rows[index].value == old(rows[rows.len - 1].value)
            } else { true }
        terminates

}
"#,
    ).unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/generic-remover\" { requires ScalarMap from \"test/generic-removal\" version \"1.0.0\" }\n",
    ).unwrap();
    let source = provider.join("remover.truss");
    let implementation = r#"implementation LinearScalarMap of ScalarMap {
    private function write_at<Key: Integer, Value: Integer>(
        rows: &mutable Slice<ScalarEntry<Key, Value>>, index: UInt64, key: Key, value: Value,
    ) -> () effects { read(rows), write(rows) }
        requires index < rows.len
        ensures rows[index].key == key and rows[index].value == value and same_elements_except(rows, index)
        terminates
    {
        rows[index] = ScalarEntry { key: key, value: value }
    }

    function put_existing<Key: Integer, Value: Integer>(
        rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, key: Key, value: Value, limit: UInt64,
    ) -> Result<Kept<Key, Value>, Unchanged<Key, Value>> {
        let mutable current = rows
        if limit < current.len {
            write_at<Key, Value>(&mutable current, limit, key, value)
            return Success(Kept { rows: current, buckets: buckets, index: limit })
        }
        Error(Unchanged { original: current, buckets: buckets })
    }

    function remove_at<Key: Integer, Value: Integer>(
        rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, index: UInt64,
    ) -> ScalarRemoval<Key, Value>
    {
        let mutable current = rows
        let previous = current[index]
        let last = current.len - 1
        if index < last {
            let moved = current[last]
            write_at<Key, Value>(&mutable current, index, moved.key, moved.value)
        }
        pop_initialized(current);
        ScalarRemoval { rows: current, buckets: buckets, key: previous.key, value: previous.value }
    }

}
"#;
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, directory: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(directory)
                .args(arguments),
        )
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &provider, &["lock"]));
    let proof = provider.join("package.proof");
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(command(writer, &provider, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&authored), (3, 0));
        if !evidence.is_empty() {
            assert_eq!(authored, evidence);
        }
        for reader in compilers {
            succeed(command(reader, &provider, &["proof", "check"]));
        }
        evidence = authored;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &evidence).unwrap();
    for (before, after, expected) in [
        (
            "write_at<Key, Value>(&mutable current, index, moved.key, moved.value)",
            "write_at<Key, Value>(&mutable current, index, previous.key, moved.value)",
            "remove_at",
        ),
        (
            "key: previous.key, value: previous.value",
            "key: previous.value, value: previous.key",
            "remove_at",
        ),
        (
            "rows: current, buckets: buckets, key:",
            "rows: current, buckets: current, key:",
            "remove_at",
        ),
        (" and same_elements_except(rows, index)", "", "put_existing"),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &[expected],
            );
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
    }
    fs::write(
        &source,
        implementation.replace(
            "Error(Unchanged { original: current, buckets: buckets })",
            "Error(Unchanged { original: current, buckets: current })",
        ),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &provider, &["proof", "update"]),
            &["put_existing"],
        );
        assert_eq!(fs::read(&proof).unwrap(), evidence);
    }
    fs::write(&source, implementation).unwrap();
    let public_interface = consumer.join("packages/test/generic-removal/1.0.0");
    fs::create_dir_all(&public_interface).unwrap();
    for file in [
        "package.truss",
        "remove.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), public_interface.join(file)).unwrap();
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "test/generic-remove-caller" {
    requires ScalarMap from "test/generic-removal" version "1.0.0"
    bind ScalarMap to provider "test/generic-remover" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function run_case(at: UInt64) -> UInt8 imports R = ScalarMap effects { host_io } {
    let mutable rows = match allocate<R.ScalarEntry<Int8, UInt64>>(2) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    let mutable cache_input = match allocate<R.ScalarBucket>(1) {
        Success(owner) => owner, Error(_) => { release_storage(rows); return 2 },
    }
    let first = initialize_next(rows, R.ScalarEntry { key: -128, value: 18446744073709551615 })
    let last = initialize_next(rows, R.ScalarEntry { key: 127, value: 47 })
    let saved = initialize_next(cache_input, R.ScalarBucket { head: 42, next: 31 })
    proof { assert first and last and saved }
    if rows.len != 2 or cache_input.len != 1 or at >= rows.len {
        release_storage(rows); release_storage(cache_input); return 3
    }
    let removed = R.remove_at<Int8, UInt64>(rows, cache_input, at)
    let remainder = removed.rows
    let cache = removed.buckets
    if remainder.len != 1 or cache.len != 1 {
        release_storage(remainder); release_storage(cache); return 4
    }
    let kept = remainder[0]
    let cached = cache[0]
    let includes_last = if at == 0 {
        removed.key == -128 and removed.value == 18446744073709551615 and kept.key == 127 and kept.value == 47
    } else {
        removed.key == 127 and removed.value == 47 and kept.key == -128 and kept.value == 18446744073709551615
    }
    release_storage(remainder)
    release_storage(cache)
    if includes_last and cached.head == 42 and cached.next == 31 { 0 } else { 5 }
}

function main() -> UInt8 effects { host_io } {
    if run_case(0) != 0 { return 1 }
    run_case(1)
}
"#,
    ).unwrap();
    succeed(command(compilers[0], &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
}

#[test]
fn both_compilers_replay_signed_owned_record_removal() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let consumer = fixture.0.join("signed-pop-client");
    let author = consumer.join("packages/test/signed-removal/1.0.0");
    let contract = author.join("packages/test/removal/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/removal\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("remove.truss"),
        r#"record SignedRow { key: Int16, value: UInt8 }
record Table { rows: Storage<SignedRow>, cache: Storage<UInt8> }
enum RemovedRow { Removed(Table, Int16, UInt8), Absent(Table) }
contract Remove {
    function pop_at(input: Storage<SignedRow>, cache: Storage<UInt8>, at: UInt64, key: &Slice<UInt8>) -> RemovedRow
        effects { read(key) }
        ensures match result {
            Removed(result, found, payload) =>
                result.rows.len + 1 == old(input.len) and result.rows.capacity == old(input.capacity)
                and same_allocation(result.rows, old(input))
                and same_allocation(result.cache, old(cache)) and same_elements(result.cache, old(cache))
                and result.cache.capacity == old(cache.capacity)
                and exists(chosen, old(input.len), old(input[chosen].key) == found, at)
                and exists(chosen, old(input.len), old(input[chosen].value) == payload, at)
                and if at < result.rows.len {
                    result.rows[at].key == old(input[input.len - 1].key)
                        and result.rows[at].value == old(input[input.len - 1].value)
                } else { true },
            Absent(result) => same_allocation(result.rows, old(input)) and result.rows.len == old(input.len)
                and same_allocation(result.cache, old(cache)) and same_elements(result.cache, old(cache)),
        }
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        "package \"test/signed-removal\" { requires Remove from \"test/removal\" version \"1.0.0\" }\n",
    )
    .unwrap();
    let source = author.join("provider.truss");
    let implementation = r#"implementation SignedRemoval of Remove {
    private function write_at(rows: &mutable Slice<SignedRow>, at: UInt64, key: Int16, value: UInt8) -> ()
        effects { read(rows), write(rows) }
        requires at < rows.len
        ensures rows[at].key == key and rows[at].value == value and same_elements_except(rows, at)
        terminates
    {
        rows[at] = SignedRow { key: key, value: value }
    }

    function pop_at(input: Storage<SignedRow>, cache: Storage<UInt8>, at: UInt64, key: &Slice<UInt8>) -> RemovedRow {
        let mutable current = input
        if key.len == 0 or at >= current.len {
            return Absent(Table { rows: current, cache: cache })
        }
        let previous = current[at]
        let last = current.len - 1
        if at < last {
            let moved = current[last]
            write_at(&mutable current, at, moved.key, moved.value)
        }
        pop_initialized(current)
        Removed(Table { rows: current, cache: cache }, previous.key, previous.value)
    }
}
"#;
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, directory: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(directory)
                .args(arguments),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut evidence = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&authored), (2, 0));
        if !evidence.is_empty() {
            assert_eq!(authored, evidence);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        evidence = authored;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &evidence).unwrap();
    for (before, after) in [
        (
            "write_at(&mutable current, at, moved.key, moved.value)",
            "write_at(&mutable current, last, moved.key, moved.value)",
        ),
        (" and same_elements_except(rows, at)", ""),
        (
            "write_at(&mutable current, at, moved.key, moved.value)",
            "write_at(&mutable current, at, previous.key, moved.value)",
        ),
        (
            "        pop_initialized(current)\n        Removed(Table { rows: current, cache: cache }",
            "        pop_initialized(current)\n        let mutable shortened = cache\n        if shortened.len > 0 { pop_initialized(shortened); }\n        Removed(Table { rows: current, cache: shortened }",
        ),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["pop_at"],
            );
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
    }
    fs::write(&source, implementation).unwrap();
    let public_contract = consumer.join("packages/test/removal/1.0.0");
    fs::create_dir_all(&public_contract).unwrap();
    for file in [
        "package.truss",
        "remove.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(contract.join(file), public_contract.join(file)).unwrap();
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "test/signed-caller" {
    requires Remove from "test/removal" version "1.0.0"
    bind Remove to provider "test/signed-removal" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports R = Remove effects { host_io } {
    let mutable rows = match allocate<R.SignedRow>(2) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    let mutable cache_input = match allocate<UInt8>(1) {
        Success(owner) => owner, Error(_) => { release_storage(rows); return 2 },
    }
    let first = initialize_next(rows, R.SignedRow { key: -32768, value: 255 })
    let last = initialize_next(rows, R.SignedRow { key: 32767, value: 47 })
    let saved = initialize_next(cache_input, 42)
    proof { assert first and last and saved }
    if rows.len != 2 or cache_input.len != 1 {
        release_storage(rows); release_storage(cache_input); return 3
    }
    let key: [UInt8; 1] = [5]
    let result = R.pop_at(rows, cache_input, 0, &key)
    match result {
        Removed(table, found, payload) => {
            let rem = table.rows
            let cache = table.cache
            if rem.len != 1 or cache.len != 1 {
                release_storage(rem); release_storage(cache); return 4
            }
            let good = found == -32768 and payload == 255 and rem[0].key == 32767
                and rem[0].value == 47 and cache[0] == 42
            release_storage(rem)
            release_storage(cache)
            if good { return 0 }
            return 5
        },
        Absent(table) => {
            release_storage(table.rows)
            release_storage(table.cache)
            return 6
        },
    }
}
"#,
    )
    .unwrap();
    succeed(command(compilers[0], &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
}

#[test]
fn both_compilers_replay_ranked_record_fill() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("record-fill-author");
    let contract = author.join("packages/test/fill/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(contract.join("package.truss"), "package \"test/fill\" {}\n").unwrap();
    fs::write(
        contract.join("fill.truss"),
        r#"record Row { key: UInt64, value: UInt64 }
contract Fill {
    function fill(input: &Slice<Row>, output: Storage<Row>) -> Storage<Row> effects { read(input) }
        requires output.len == 0 and output.capacity == input.len
        ensures result.len == input.len and result.capacity == old(output.capacity)
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/fill-inline" {
    requires Fill from "test/fill" version "1.0.0"
}
"#,
    )
    .unwrap();
    let provider = author.join("fill_inline.truss");
    let source = r#"implementation FillInline of Fill {
    function fill(input: &Slice<Row>, output: Storage<Row>) -> Storage<Row> {
        let mutable packed = output
        let mutable index: UInt64 = 0
        while index < input.len
            invariant index <= input.len and packed.len == index and packed.capacity == input.len
            decreases input.len - index
        {
            let row = input[index]
            let added = initialize_next(packed, row)
            proof { assert added }
            index = index + 1
        }
        packed
    }
}
"#;
    fs::write(&provider, source).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut approved = None;
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        if let Some(previous) = &approved {
            assert_eq!(previous, &evidence);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        approved = Some(evidence);
        fs::remove_file(&proof).unwrap();
    }
    let approved = approved.unwrap();
    fs::write(&proof, &approved).unwrap();
    assert_eq!(source.matches("index = index + 1").count(), 1);
    fs::write(
        &provider,
        source.replace("index = index + 1", "index = index + 2"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &author, &["proof", "update"]), &["fill"]);
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_ranked_record_and_byte_lifetimes() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("ranked-owner-author");
    let interface = author.join("packages/test/fill-pair/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/fill-pair\" {}\n",
    )
    .unwrap();
    fs::write(interface.join("fill_pair.truss"), r#"record Row { key: UInt64, value: UInt64 }
record Table { rows: Storage<Row>, bytes: Storage<UInt8> }
contract FillPair {
    function fill(rows: Storage<Row>, bytes: Storage<UInt8>, count: UInt64, stop: UInt64) -> Option<Table> effects { host_io }
        requires rows.len == 0 and bytes.len == 0
            and count <= rows.capacity and count <= bytes.capacity
        ensures match result {
            Some(table) => table.rows.len == count and table.bytes.len == count
                and table.rows.capacity == old(rows.capacity) and table.bytes.capacity == old(bytes.capacity),
            None => true,
        }
}
"#).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/fill-pair-inline" {
    requires FillPair from "test/fill-pair" version "1.0.0"
}
"#,
    )
    .unwrap();
    let provider = author.join("fill_inline.truss");
    let source = r#"implementation FillPairInline of FillPair {
    private function pad(arena: Storage<UInt8>, extra: UInt64) -> Storage<UInt8>
        requires extra <= arena.capacity - arena.len
        ensures result.len == old(arena.len) + extra and result.capacity == old(arena.capacity)
            and same_elements_range(result, old(arena), 0, old(arena.len))
        terminates
    {
        let capacity = arena.capacity
        let start = arena.len
        let end = start + extra
        let mutable ready = arena
        while ready.len < end
            invariant start <= ready.len and ready.len <= end and ready.capacity == capacity
            invariant same_elements_range(ready, old(arena), 0, start)
            decreases end - ready.len
        {
            let added = initialize_next(ready, UInt8(0))
            proof { assert added }
        }
        ready
    }

    private function stamp_index(data: &mutable Slice<UInt8>, index: UInt64)
        -> () effects { write(data) }
        requires index < data.len
        ensures data[index] == 91
        terminates
    {
        data[index] = UInt8(91)
    }

    function fill(rows: Storage<Row>, bytes: Storage<UInt8>, count: UInt64, stop: UInt64) -> Option<Table> {
        let mutable packed = rows
        let mutable data = pad(bytes, count)
        let mutable index: UInt64 = 0
        while index < count
            invariant index <= count and packed.len == index and data.len == count
                and count <= packed.capacity and count <= data.capacity
            decreases count - index
        {
            if index == stop {
                release_storage(packed)
                release_storage(data)
                return None
            }
            let stored = initialize_next(packed, Row { key: index, value: 31 })
            stamp_index(&mutable data, index)
            proof { assert stored }
            index = index + 1
        }
        Some(Table { rows: packed, bytes: data })
    }
}
"#;
    fs::write(&provider, source).unwrap();
    let command = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut previous = None;
    for writer in compilers {
        if previous.is_some() {
            fs::remove_file(&proof).unwrap();
        }
        succeed(command(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        if let Some(previous) = previous.replace(evidence.clone()) {
            assert_eq!(evidence, previous);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        for (before, after, symptom) in [
            (
                "data[index] = UInt8(91)",
                "data[index] = UInt8(90)",
                "stamp_index",
            ),
            (
                "                release_storage(data)\n",
                "",
                "released or transferred",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&provider, source.replace(before, after)).unwrap();
            assert_rejected(&command(writer, &author, &["proof", "update"]), &[symptom]);
            assert_eq!(fs::read(&proof).unwrap(), evidence);
        }
        fs::write(&provider, source).unwrap();
    }
    let native = fixture.0.join("ranked-owner-native");
    for (name, package, module) in [
        ("fill-pair", &interface, "fill_pair.truss"),
        ("fill-pair-inline", &author, "fill_inline.truss"),
    ] {
        let release = native.join("packages/test").join(name).join("1.0.0");
        fs::create_dir_all(&release).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", module] {
            fs::copy(package.join(file), release.join(file)).unwrap();
        }
    }
    fs::write(
        native.join("package.truss"),
        r#"package "test/fill-pair-native" {
    requires FillPair from "test/fill-pair" version "1.0.0"
    bind FillPair to provider "test/fill-pair-inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(native.join("main.truss"), r#"function one(stop: UInt64) -> UInt8 imports F = FillPair effects { host_io } {
    let rows = match allocate<F.Row>(3) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    let bytes = match allocate<UInt8>(3) {
        Success(owner) => owner,
        Error(_) => { release_storage(rows); return 2 },
    }
    match F.fill(rows, bytes, 3, stop) {
        None => if stop < 3 { 0 } else { 3 },
        Some(table) => {
            let final_rows = table.rows
            let final_bytes = table.bytes
            let status: UInt8 = if stop < 3 or final_rows.len != 3 or final_bytes.len != 3 { 4 }
                else if final_rows[2].key != 2 or final_rows[2].value != 31 or final_bytes[2] != 91 { 5 }
                else { 0 }
            release_storage(final_rows)
            release_storage(final_bytes)
            status
        },
    }
}
function main() -> UInt8 effects { host_io } {
    let early = one(1)
    if early != 0 { early } else { one(4) }
}
"#).unwrap();
    succeed(command(compilers[0], &native, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &native, &["run"]));
    }
}

#[test]
fn both_compilers_replay_packed_row_windows() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("row-window-author");
    let local = author.join("packages/truss");
    let interface = local.join("collections/byte-map/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    for (name, source, module) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let release = local.join(name).join("1.0.0");
        fs::create_dir_all(&release).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", module] {
            fs::copy(library.join(source).join(file), release.join(file)).unwrap();
        }
    }
    let api = include_str!("../../../library/collections/byte-map/byte_map.truss");
    let production =
        include_str!("../../../library/collections/byte-map/linear/linear_byte_map.truss");
    let pad = production
        .split_once("    private function pad(")
        .unwrap()
        .1
        .split_once("    private function append(")
        .unwrap()
        .0;
    let provider_body = production
        .split_once("    private function footprint(")
        .unwrap()
        .1
        .split_once("    function close(")
        .unwrap()
        .0;
    let clauses = api
        .split_once("    function compact(")
        .unwrap()
        .1
        .split_once("    function close(")
        .unwrap()
        .0;
    assert!(clauses.contains("same_bytes(table.arena"));
    assert!(clauses.contains("old(arena)"));
    assert!(provider_body.contains("same_bytes(packed_bytes[0..at]"));
    let records = api.split_once("contract ByteMap").unwrap().0;
    fs::write(
        interface.join("package.truss"),
        "package \"truss/collections/byte-map\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("byte_map.truss"),
        format!("{records}contract ByteMap {{\n    function compact({clauses}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/byte-map/linear" {
    requires ByteMap from "truss/collections/byte-map" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = format!(
        "implementation LinearByteMap of ByteMap {{\n    private function pad({pad}    private function footprint({provider_body}}}\n"
    );
    let provider = author.join("linear_byte_map.truss");
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(directory).args(args))
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let artifact = author.join("package.proof");
    for (index, writer) in compilers.into_iter().enumerate() {
        if index != 0 {
            fs::remove_file(&artifact).unwrap();
        }
        succeed(command(writer, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let selected = fs::read(&artifact).unwrap();
        for (before, after) in [
            ("value: row.value", "value: row.hash"),
            (
                "compact_workspace(rows.len, used)",
                "compact_workspace(rows.len, used + 1)",
            ),
            (
                "footprint(rows, arena.len)",
                "footprint(rows, arena.len + 1)",
            ),
            (
                "let reclaimed = arena.len - compact_bytes.len",
                "let reclaimed = arena.len - compact_bytes.len + 1",
            ),
            (
                "copy_window(&mutable packed_bytes, at, arena, row.offset, row.length)",
                "copy_window(&mutable packed_bytes, at, arena, 0, row.length)",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&provider, source.replace(before, after)).unwrap();
            assert_rejected(
                &command(writer, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&artifact).unwrap(), selected);
        }
        fs::write(&provider, &source).unwrap();
    }

    // Check the packed contents and the original owners on invalid input.
    let client = fixture.0.join("row-window-client");
    let packages = client.join("packages");
    fs::create_dir_all(&client).unwrap();
    fs::rename(author.join("packages"), &packages).unwrap();
    let release = packages.join("truss/collections/byte-map/linear/1.0.0");
    fs::create_dir_all(&release).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "package.proof",
        "linear_byte_map.truss",
    ] {
        fs::copy(author.join(file), release.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/packed-rows" {
    requires ByteMap from "truss/collections/byte-map" version "1.0.0"
    bind ByteMap to provider "truss/collections/byte-map/linear" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function expect(invalid: Bool) -> UInt8 imports P = ByteMap effects { host_io } {
    let mutable rows = match allocate<P.ByteRow>(2) {
        Success(value) => value, Error(_) => { return 1 },
    }
    let mutable arena = match allocate<UInt8>(5) {
        Success(value) => value, Error(_) => { release_storage(rows); return 2 },
    }
    let first = if invalid { UInt64(6) } else { UInt64(2) }
    let row1 = initialize_next(rows, P.ByteRow { offset: first, length: 2, hash: 21, value: 71 })
    let row2 = initialize_next(rows, P.ByteRow { offset: 1, length: 1, hash: 22, value: 72 })
    let byte1 = initialize_next(arena, UInt8('x'))
    let byte2 = initialize_next(arena, UInt8('a'))
    let byte3 = initialize_next(arena, UInt8('b'))
    let byte4 = initialize_next(arena, UInt8('c'))
    let byte5 = initialize_next(arena, UInt8('!'))
    proof { assert row1 and row2 and byte1 and byte2 and byte3 and byte4 and byte5 }
    match P.compact(rows, arena) {
        CompactRejected(result, _) => {
            let out_rows = result.rows
            let out_bytes = result.arena
            let code: UInt8 = if invalid == false or out_rows.len != 2 or out_bytes.len != 5 { 3 }
                else if out_rows[0].offset != 6 or out_rows[0].value != 71 or out_bytes[4] != '!' { 4 }
                else { 0 }
            release_storage(out_rows)
            release_storage(out_bytes)
            code
        },
        Compacted(result, reclaimed) => {
            let out_rows = result.rows
            let out_bytes = result.arena
            let code: UInt8 = if invalid or reclaimed != 2 or out_rows.len != 2 or out_bytes.len != 3 { 5 }
                else if out_rows[0].offset != 0 or out_rows[0].length != 2
                    or out_rows[0].hash != 21 or out_rows[0].value != 71 { 6 }
                else if out_rows[1].offset != 2 or out_rows[1].length != 1
                    or out_rows[1].hash != 22 or out_rows[1].value != 72 { 7 }
                else if out_bytes[0] != 'b' or out_bytes[1] != 'c' or out_bytes[2] != 'a' { 8 }
                else { 0 }
            release_storage(out_rows)
            release_storage(out_bytes)
            code
        },
    }
}
function main() -> UInt8 effects { host_io } {
    let valid = expect(false)
    if valid != 0 { valid } else { expect(true) }
}
"#).unwrap();
    succeed(command(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_single_record_replacement() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("record-replace-author");
    let contract = author.join("packages/truss/collections/byte-map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let api = include_str!("../../../library/collections/byte-map/byte_map.truss");
    let implementation =
        include_str!("../../../library/collections/byte-map/linear/linear_byte_map.truss");
    let record = api.split_once("record ByteTable").unwrap().0;
    let (declaration, body) = implementation
        .split_once("    private function replace_slot(")
        .unwrap()
        .1
        .split_once("    function remove(")
        .unwrap()
        .0
        .split_once("    {\n")
        .unwrap();
    let signature = declaration
        .split_once(" effects { read(rows), write(rows) }")
        .unwrap()
        .0;
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/byte-map\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("byte_map.truss"),
        format!("{record}contract ByteMap {{\n    function replace_slot({declaration}}}\n"),
    )
    .unwrap();
    fs::write(author.join("package.truss"), "package \"truss/collections/byte-map/linear\" {\n    requires ByteMap from \"truss/collections/byte-map\" version \"1.0.0\"\n}\n").unwrap();
    let provider = author.join("linear_byte_map.truss");
    let source = format!(
        "implementation LinearByteMap of ByteMap {{\n    function replace_slot({signature}\n    {{\n{body}}}\n"
    );
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let proof = author.join("package.proof");
    let mut approved = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        approved = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &approved).unwrap();
    let store = "rows[index] = rows[source]";
    assert_eq!(source.matches(store).count(), 1);
    fs::write(
        provider,
        source.replace(store, "rows[source] = rows[index]"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["replace_slot"],
        );
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_byte_append_through_owned_view() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("byte-append-author");
    let contract = author.join("packages/truss/collections/byte-map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    for (name, release, body) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
        (
            "collections/byte-view-keys",
            "collections/byte-view-keys",
            "byte_view_keys.truss",
        ),
        (
            "collections/byte-view-keys/inline",
            "collections/byte-view-keys/inline",
            "inline_byte_view_keys.truss",
        ),
    ] {
        let destination = author.join("packages/truss").join(name).join("1.0.0");
        fs::create_dir_all(&destination).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(release).join(file), destination.join(file)).unwrap();
        }
    }
    let api = include_str!("../../../library/collections/byte-map/byte_map.truss");
    let implementation =
        include_str!("../../../library/collections/byte-map/linear/linear_byte_map.truss");
    let manifest = include_str!("../../../library/collections/byte-map/linear/package.truss");
    let region = |text: &'static str, start: &str, end: &str| {
        text.split_once(start).unwrap().1.split_once(end).unwrap().0
    };
    let records = api.split_once("record ByteHit").unwrap().0;
    let fingerprint = region(
        implementation,
        "    private function fingerprint(",
        "    function lookup(",
    );
    let pad = region(
        implementation,
        "    private function pad(",
        "    private function append(",
    );
    let append = region(
        implementation,
        "    private function append(",
        "    function put(",
    );
    let (declaration, body) = append.split_once("    {\n").unwrap();
    let signature = declaration.split_once(" effects { read(key) }").unwrap().0;
    let clause = declaration.replace(" imports B = Bytes", "");
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/byte-map\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("byte_map.truss"),
        format!("{records}contract ByteMap {{\n    function append({clause}}}\n"),
    )
    .unwrap();
    let requirement =
        "    requires ByteMap from \"truss/collections/byte-map\" version \"1.0.0\"\n";
    let manifest = if manifest.contains(requirement) {
        manifest.to_owned()
    } else {
        manifest.replacen("{\n", &format!("{{\n{requirement}"), 1)
    };
    fs::write(author.join("package.truss"), manifest).unwrap();
    let provider = author.join("linear_byte_map.truss");
    let source = format!(
        "implementation LinearByteMap of ByteMap {{\n    private function fingerprint({fingerprint}    private function pad({pad}    function append({signature}\n    {{\n{body}}}\n"
    );
    fs::write(&provider, &source).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &contract, &["lock"]));
    succeed(command(compilers[0], &contract, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    let artifact = author.join("package.proof");
    let mut approved = None;
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&artifact).unwrap();
        if let Some(previous) = &approved {
            assert_eq!(previous, &evidence);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        approved = Some(evidence);
        fs::remove_file(&artifact).unwrap();
    }
    let approved = approved.unwrap();
    fs::write(&artifact, &approved).unwrap();
    let original = "B.copy(&mutable ready[offset..ready.len], 0, key, 0, key.len)";
    let changed = "B.copy(&mutable ready[offset..ready.len], 0, key, 0, 0)";
    assert_eq!(source.matches(original).count(), 1);
    fs::write(provider, source.replace(original, changed)).unwrap();
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["append"],
        );
        assert_eq!(fs::read(&artifact).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_owned_record_prefix_bounds() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let other = fixture.stage_one();
    let compilers = [bootstrap, other.as_path()];
    let owner = fixture.0.join("inline-record-upper");
    let contract = owner.join("packages/example/record-upper/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "example/inline-record-upper" {
    requires RecordUpper from "example/record-upper" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/record-upper\" {}\n",
    )
    .unwrap();
    let interface = r#"record Row { value: UInt64 }

contract RecordUpper {
    function increment(rows: Storage<Row>, index: UInt64, bound: UInt64) -> Storage<Row>
        requires index < rows.len and bound < 18446744073709551615
        requires forall(row, rows.len, rows[row].value <= bound)
        ensures forall(row, result.len, result[row].value <= to_natural(bound) + 1)
        terminates
}
"#;
    let contract_source = contract.join("contract.truss");
    fs::write(&contract_source, interface).unwrap();
    let implementation = r#"implementation InlineRecordUpper of RecordUpper {
    function increment(rows: Storage<Row>, index: UInt64, bound: UInt64) -> Storage<Row> {
        let mutable table = rows
        proof { assert instantiate(row, table.len, table[row].value <= bound, index) }
        let previous = table[index].value
        table[index] = Row { value: previous + 1 }
        table
    }
}
"#;
    let source = owner.join("provider.truss");
    fs::write(&source, implementation).unwrap();

    let run = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    let proof = owner.join("package.proof");
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(run(writer, &owner, &["lock"]));
        succeed(run(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&evidence), (1, 0));
        if !expected.is_empty() {
            assert_eq!(evidence, expected);
        }
        expected = evidence;
        for reader in compilers {
            succeed(run(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();

    let invalid = implementation.replace(
        "table[row].value <= bound, index)",
        "table[row].value <= bound, index + 1)",
    );
    assert_ne!(invalid, implementation);
    fs::write(&source, invalid).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &owner, &["lock"]));
        assert_rejected(
            &run(compiler, &owner, &["proof", "update"]),
            &["package.proof", "increment"],
        );
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }

    fs::write(&source, implementation).unwrap();
    fs::write(
        &contract_source,
        interface.replace("to_natural(bound) + 1", "to_natural(bound)"),
    )
    .unwrap();
    succeed(run(bootstrap, &contract, &["lock"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    for compiler in compilers {
        succeed(run(compiler, &owner, &["lock"]));
        assert_rejected(
            &run(compiler, &owner, &["proof", "update"]),
            &["package.proof", "increment"],
        );
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_equal_values_of_same_radix_fold() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function agree(bytes: &Slice<UInt8>, left: UInt64, right: UInt64) -> ()
        effects { read(bytes) }
        requires bytes.len >= 2
        requires radix_fold(bytes, 0, 1, 0, 256, 0, left)
        requires radix_fold(bytes, 0, 1, 0, 256, 0, right)
        ensures left == right
        terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function agree(bytes: &Slice<UInt8>, left: UInt64, right: UInt64) -> () { () }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [
            (
                "radix_fold(bytes, 0, 1, 0, 256, 0, right)",
                "radix_fold(bytes, 1, 2, 0, 256, 0, right)",
            ),
            (
                "radix_fold(bytes, 0, 1, 0, 256, 0, right)",
                "radix_fold(bytes, 0, 1, 1, 256, 0, right)",
            ),
        ] {
            fs::write(&contract, declaration.replace(before, after)).unwrap();
            succeed(command(compiler, &interface, &["lock"]));
            succeed(command(compiler, &interface, &["proof", "update"]));
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "agree"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_equal_captured_history_extents() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function equal_transcript(chain: &Slice<UInt32>, count: UInt64, other_count: UInt64, extent: UInt64, other: UInt64) -> ()
        effects { read(chain) }
        requires chain.len == 2 and extent == other and count == other_count
        requires count > 0 and count <= extent
        requires erased_byte_argument(history, extent)
        requires block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 1, 0)
        ensures block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(history), 0, other), other_count, 1, 0)
        terminates
    { () }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 1
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        let (before, after) = (
            "byte_window(captured_bytes(history), 0, other), other_count",
            "byte_window(captured_bytes(history), 1, other - 1), other_count",
        );
        fs::write(&provider, source.replace(before, after)).unwrap();
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "equal_transcript"],
        );
        assert_eq!(fs::read(&proof).unwrap(), bytes);
    }
}

#[test]
fn both_compilers_replay_sha_pending_write_frames() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("pending-author");
    let contract = author.join("packages/test/copy-pending/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/copy-pending\" {}\n",
    )
    .unwrap();
    let actual = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../library/crypto/sha256/inline/inline_sha256.truss"),
    )
    .unwrap();
    let start = actual.find("    private function copy_pending(").unwrap();
    let end = start
        + actual[start..]
            .find("    private function store_count(")
            .unwrap();
    let (signature, body) = actual[start..end].split_once("    {\n").unwrap();
    let declaration = signature
        .replace("private function", "function")
        .replace("WORKSPACE_BYTES", "104")
        .replace("BLOCK_BYTES", "64")
        .replace("PENDING", "40");
    fs::write(
        contract.join("contract.truss"),
        format!("contract CopyPending {{\n{declaration}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/inline-copy-pending" {
    requires CopyPending from "test/copy-pending" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = format!(
        r#"implementation InlineCopyPending of CopyPending {{
    const PENDING: UInt64 = 40

    function copy_pending(workspace: &mutable Slice<UInt8>, at: UnsignedWord, input: &Slice<UInt8>) -> ()
    {{
{body}}}
"#
    );
    let provider = author.join("provider.truss");
    fs::write(&provider, &source).unwrap();
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let evidence = fs::read(&proof).unwrap();
        let safe_store = "workspace[PENDING + at + i] = input[i]";
        assert_eq!(source.matches(safe_store).count(), 1);
        fs::write(
            &provider,
            source.replace(safe_store, "workspace[PENDING + i] = input[i]"),
        )
        .unwrap();
        assert_rejected(
            &command(writer, &author, &["proof", "update"]),
            &["package.proof", "copy_pending"],
        );
        assert_eq!(fs::read(&proof).unwrap(), evidence);
        fs::write(&provider, &source).unwrap();
        fs::remove_file(&proof).unwrap();
    }
    succeed(command(bootstrap, &author, &["proof", "update"]));
    let consumer = fixture.0.join("pending-consumer");
    for (name, package, source_file) in [
        ("copy-pending", &contract, "contract.truss"),
        ("inline-copy-pending", &author, "provider.truss"),
    ] {
        let target = consumer.join("packages/test").join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in [
            "package.truss",
            "package.lock",
            "package.proof",
            source_file,
        ] {
            fs::copy(package.join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        consumer.join("package.truss"),
        r#"package "test/copy-pending-native" {
    requires CopyPending from "test/copy-pending" version "1.0.0"
    bind CopyPending to provider "test/inline-copy-pending" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports Copy = CopyPending {
    let mutable workspace: [UInt8; 104] = [7; 104]
    Copy.copy_pending(&mutable workspace, 2, &"hi")
    if workspace[40] != 7 or workspace[41] != 7 { return 1 }
    if workspace[42] != 'h' or workspace[43] != 'i' { return 2 }
    if workspace[0] != 7 or workspace[44] != 7 { return 3 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["run"]));
    }
}

#[test]
fn both_compilers_replay_same_backing_history_subview() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function equal_transcript(chain: &Slice<UInt32>, transcript: &Slice<UInt8>, count: UInt64, extent: UInt64) -> ()
        effects { read(chain), read(transcript) }
        requires chain.len == 2 and 1 <= extent and extent + 1 <= transcript.len
        requires count > 0 and 64 * count <= extent
        requires block_history(step, chain, [32, 7, 11], transcript, count, 64, 0)
        ensures block_history(step, chain, [32, 7, 11], byte_window(transcript, 0, extent), count, 64, 0)
        terminates
    { () }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 64
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [
            (
                "byte_window(transcript, 0, extent), count",
                "byte_window(transcript, 1, extent), count",
            ),
            (
                "byte_window(transcript, 0, extent), count",
                "byte_window(transcript, 0, extent - 1), count",
            ),
        ] {
            fs::write(&provider, source.replace(before, after)).unwrap();
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "equal_transcript"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_scaled_fold_result_aliases() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function agree(bytes: &Slice<UInt8>, left: UInt64, right: UInt64) -> ()
        effects { read(bytes) }
        requires bytes.len >= 2
        requires left == right
        requires radix_fold(bytes, 0, 1, 0, 256, 0, 8 * left)
        ensures radix_fold(bytes, 0, 1, 0, 256, 0, 8 * right)
        terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function agree(bytes: &Slice<UInt8>, left: UInt64, right: UInt64) -> () { () }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [
            (
                "radix_fold(bytes, 0, 1, 0, 256, 0, 8 * right)",
                "radix_fold(bytes, 1, 2, 0, 256, 0, 8 * right)",
            ),
            (
                "radix_fold(bytes, 0, 1, 0, 256, 0, 8 * right)",
                "radix_fold(bytes, 0, 1, 0, 256, 0, 7 * right)",
            ),
        ] {
            fs::write(&contract, declaration.replace(before, after)).unwrap();
            succeed(command(compiler, &interface, &["lock"]));
            succeed(command(compiler, &interface, &["proof", "update"]));
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "agree"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_processed_capture_prefixes() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function equal_transcript(chain: &Slice<UInt32>, suffix: &Slice<UInt8>, count: UInt64, extent: UInt64) -> ()
        effects { read(chain), read(suffix) }
        requires chain.len == 2 and 64 * count <= extent and count > 0
        requires extent + suffix.len <= 18446744073709551615 and suffix.len > 0
        requires erased_byte_argument(history, extent)
        requires block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 64, 0)
        ensures erased_byte_result(next_history, extent + suffix.len,
            block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(next_history), 0, extent + suffix.len), count, 64, 0))
        terminates
    {
        proof {
            assert capture_bytes(next_history, byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(suffix, 0, suffix.len)))
        }
    }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 64
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let (before, after) = (
            "byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(suffix, 0, suffix.len))",
            "byte_concat(byte_window(suffix, 0, suffix.len), byte_window(captured_bytes(history), 0, extent))",
        );
        fs::write(&provider, source.replace(before, after)).unwrap();
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "equal_transcript"],
        );
        assert_eq!(fs::read(&proof).unwrap(), bytes);
    }
}

#[test]
fn both_compilers_replay_bounded_remainder_equality() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function agree(numerator: UInt64, quotient: UInt64) -> UInt64
        requires 13 * quotient <= numerator and numerator - 13 * quotient < 13
        ensures result == numerator - 13 * quotient
        terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function agree(numerator: UInt64, quotient: UInt64) -> UInt64 { numerator modulo 13 }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [("< 13", "< 14"), ("13 * quotient <= numerator and ", "")] {
            fs::write(&contract, declaration.replace(before, after)).unwrap();
            succeed(command(compiler, &interface, &["lock"]));
            succeed(command(compiler, &interface, &["proof", "update"]));
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "agree"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_packed_history_through_call_frames() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function packed_agreement(left: &Slice<UInt8>, right: &mutable Slice<UInt8>,
        seed: &Slice<UInt32>, alternate: &Slice<UInt32>, input: &Slice<UInt8>, count: UInt64) -> ()
        effects { read(left), read(right), write(right), read(seed), read(alternate), read(input) }
        requires left.len == 8 and right.len == 8 and seed.len == 2 and alternate.len == 2 and count <= input.len
        requires block_history(step, left, seed, input, count, 1, packed_bytes(0))
        requires block_history(step, right, seed, input, count, 1, packed_bytes(0))
        ensures same_bytes(left, 0, right, 0, 8)
        terminates
    {
        proof { assert same_bytes(left, 0, right, 0, 8) }
    }

    private function equal_transcript(workspace: &mutable Slice<UInt8>, scratch: &mutable Slice<UInt8>, count: UInt64, extent: UInt64) -> ()
        effects { read(workspace), write(workspace), write(scratch) }
        requires workspace.len == 24 and scratch.len == 1 and extent <= 8 and count <= extent and count > 0
        requires erased_byte_argument(history, extent)
        requires block_history(step, workspace, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 1, 8)
        requires same_sequence(byte_window(workspace, 16, extent), byte_window(captured_bytes(history), 0, extent))
        terminates
    {
        let mutable i: UInt64 = 0
        while i < scratch.len
            invariant i <= scratch.len
            invariant block_history(step, workspace, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 1, 8)
            invariant same_sequence(byte_window(workspace, 16, extent), byte_window(captured_bytes(history), 0, extent))
            decreases scratch.len - i
        {
            scratch[i] = 5
            i = i + 1
        }
        write_first(workspace)
        proof {
            assert block_history(step, workspace, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 1, 8)
            assert same_sequence(byte_window(workspace, 16, extent), byte_window(captured_bytes(history), 0, extent))
        }
    }

    private function equal_readonly_transcript(workspace: &mutable Slice<UInt8>, scratch: &mutable Slice<UInt8>, seed: &Slice<UInt32>, tape: &Slice<UInt8>, count: UInt64, extent: UInt64) -> ()
        effects { read(workspace), write(workspace), write(scratch), read(seed), read(tape) }
        requires workspace.len == 24 and scratch.len == 1 and seed.len == 2 and extent <= tape.len and extent <= 8 and count <= extent and count > 0
        requires block_history(step, workspace, seed, byte_window(tape, 0, extent), count, 1, 8)
        requires same_sequence(byte_window(workspace, 16, extent), byte_window(tape, 0, extent))
        terminates
    {
        let mutable i: UInt64 = 0
        while i < scratch.len
            invariant i <= scratch.len
            invariant block_history(step, workspace, seed, byte_window(tape, 0, extent), count, 1, 8)
            invariant same_sequence(byte_window(workspace, 16, extent), byte_window(tape, 0, extent))
            decreases scratch.len - i
        {
            scratch[i] = 5
            i = i + 1
        }
        write_first(workspace)
        proof {
            assert block_history(step, workspace, seed, byte_window(tape, 0, extent), count, 1, 8)
            assert same_sequence(byte_window(workspace, 16, extent), byte_window(tape, 0, extent))
        }
    }

    private function write_first(workspace: &mutable Slice<UInt8>) -> ()
        effects { write(workspace) }
        requires workspace.len == 24
        ensures same_bytes(workspace, 1, old(workspace), 1, 23)
        terminates
    {
        proof { assert same_bytes(workspace, 1, old(workspace), 1, 23) }
        workspace[0] = 12
    }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 1
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [
            ("workspace[0] = 12", "workspace[8] = 12"),
            ("workspace[0] = 12", "workspace[16] = 12"),
        ] {
            fs::write(&provider, source.replace(before, after)).unwrap();
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "write_first"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
        for (before, after) in [
            (
                "block_history(step, right, seed, input, count, 1, packed_bytes(0))",
                "block_history(step, right, alternate, input, count, 1, packed_bytes(0))",
            ),
            (
                "proof { assert same_bytes(left, 0, right, 0, 8) }",
                "right[0] = 12\n        proof { assert same_bytes(left, 0, right, 0, 8) }",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&provider, source.replacen(before, after, 1)).unwrap();
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "packed_agreement"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_scaled_captured_history_bounds() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function equal_transcript(chain: &Slice<UInt32>, suffix: &Slice<UInt8>, count: UInt64, later: UInt64, extent: UInt64) -> ()
        effects { read(chain), read(suffix) }
        requires chain.len == 2 and 64 * count <= extent and count > 0 and count == later
        requires extent + suffix.len <= 18446744073709551615 and suffix.len > 0
        requires erased_byte_argument(history, extent)
        requires block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(history), 0, extent), count, 64, 0)
        ensures erased_byte_result(next_history, extent + suffix.len,
            block_history(step, chain, [32, 7, 11], byte_window(captured_bytes(next_history), 0, extent + suffix.len), later, 64, 0))
        terminates
    {
        proof {
            assert capture_bytes(next_history, byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(suffix, 0, suffix.len)))
        }
    }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 64
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        let (before, after) = (
            "byte_concat(byte_window(captured_bytes(history), 0, extent), byte_window(suffix, 0, suffix.len))",
            "byte_concat(byte_window(suffix, 0, suffix.len), byte_window(captured_bytes(history), 0, extent))",
        );
        fs::write(&provider, source.replace(before, after)).unwrap();
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "equal_transcript"],
        );
        assert_eq!(fs::read(&proof).unwrap(), bytes);
    }
}

#[test]
fn both_compilers_replay_equal_current_compression_block() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function ready() -> UInt8 ensures result == 7 terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function ready() -> UInt8 { 7 }

    private function equal_transcript(chain: &mutable Slice<UInt32>, transcript: &Slice<UInt8>, block: &Slice<UInt8>, count: UInt64) -> ()
        effects { read(chain), write(chain), read(transcript), read(block) }
        requires chain.len == 2 and block.len == 1 and count + 2 <= transcript.len
        requires block_history(step, chain, [32, 7, 11], transcript, count, 1, 0)
        requires same_bytes(block, 0, transcript, count, 1)
        ensures block_history(step, chain, [32, 7, 11], transcript, count + 1, 1, 0)
        terminates
    { step(chain, block) }

    private function step(chain: &mutable Slice<UInt32>, chunk: &Slice<UInt8>) -> ()
        effects { read(chunk), write(chain) }
        requires chain.len == 2 and chunk.len == 1
        terminates
    { chain[0] = UInt32(chunk[0]) }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        let (before, after) = (
            "same_bytes(block, 0, transcript, count, 1)",
            "same_bytes(block, 0, transcript, count + 1, 1)",
        );
        fs::write(&provider, source.replace(before, after)).unwrap();
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof", "equal_transcript"],
        );
        assert_eq!(fs::read(&proof).unwrap(), bytes);
    }
}

#[test]
fn both_compilers_replay_zero_and_scaled_window_aliases() {
    let fixture = Fixture::new();
    let second = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), second.as_path()];
    let command = |tool: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(package).args(args))
    };
    let declaration = r#"contract FoldAgreement {
    function agree(input: &Slice<UInt8>, tape: &Slice<UInt8>, begin: UInt64, other: UInt64, count: UInt64, empty: UInt64) -> ()
        effects { read(input), read(tape) }
        requires begin == other and empty == 0
        requires count + 1 <= input.len and 4 * begin + count + 1 <= tape.len
        requires same_bytes(input, 0, tape, 4 * begin, count)
        ensures same_bytes(input, 0, tape, 4 * other, count + empty)
        terminates
}
"#;
    let source = r#"implementation InlineFoldAgreement of FoldAgreement {
    function agree(input: &Slice<UInt8>, tape: &Slice<UInt8>, begin: UInt64, other: UInt64, count: UInt64, empty: UInt64) -> () { () }
}
"#;
    let mut witness = None;
    for (index, compiler) in compilers.into_iter().enumerate() {
        let author = fixture.0.join(format!("history-author-{index}"));
        let interface = author.join("packages/test/fold-agreement/1.0.0");
        fs::create_dir_all(&interface).unwrap();
        let contract = interface.join("contract.truss");
        let provider = author.join("provider.truss");
        fs::write(
            interface.join("package.truss"),
            "package \"test/fold-agreement\" {}\n",
        )
        .unwrap();
        fs::write(&contract, declaration).unwrap();
        fs::write(&provider, source).unwrap();
        fs::write(
            author.join("package.truss"),
            r#"package "test/inline-fold-agreement" {
    requires FoldAgreement from "test/fold-agreement" version "1.0.0"
}
"#,
        )
        .unwrap();
        for package in [&interface, &author] {
            succeed(command(compiler, package, &["lock"]));
            succeed(command(compiler, package, &["proof", "update"]));
        }
        let proof = author.join("package.proof");
        let bytes = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        if let Some(previous) = witness.replace(bytes.clone()) {
            assert_eq!(previous, bytes);
        }
        for (before, after) in [
            ("empty == 0", "empty == 1"),
            (
                "same_bytes(input, 0, tape, 4 * other, count + empty)",
                "same_bytes(input, 0, tape, 4 * other + 1, count + empty)",
            ),
        ] {
            fs::write(&contract, declaration.replace(before, after)).unwrap();
            succeed(command(compiler, &interface, &["lock"]));
            succeed(command(compiler, &interface, &["proof", "update"]));
            succeed(command(compiler, &author, &["lock"]));
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof", "agree"],
            );
            assert_eq!(fs::read(&proof).unwrap(), bytes);
        }
    }
}

#[test]
fn both_compilers_replay_integer_storage_product_release() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [c0, self_hosted.as_path()];
    let consumer = fixture.0.join("consumer");
    let provider = consumer.join("packages/example/storage-product/1.0.0");
    let contract = consumer.join("packages/example/storage-product-contract/1.0.0");
    let provider_contract = provider.join("packages/example/storage-product-contract/1.0.0");
    for path in [&contract, &provider_contract] {
        fs::create_dir_all(path).unwrap();
    }
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(root).args(args))
    };
    let declaration = r#"record Item<Key, Value> { key: Key, value: Value }
record Table<Key, Value> { rows: Storage<Item<Key, Value>>, slots: Storage<UInt64> }
contract Product {
    function empty<Key: Integer, Value: UnsignedInteger>() -> Result<Table<Key, Value>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(table) => table.rows.len == 0 and table.rows.capacity == 0
                and table.slots.len == 0 and table.slots.capacity == 0,
            Error(_) => false,
        }

    function close<Key: Integer, Value: UnsignedInteger>(table: Table<Key, Value>) -> () effects { host_io }
}
"#;
    fs::write(contract.join("definition.truss"), declaration).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/storage-product-contract\" {}\n",
    )
    .unwrap();
    succeed(command(c0, &contract, &["lock"]));
    succeed(command(c0, &contract, &["proof", "update"]));
    for file in [
        "definition.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(contract.join(file), provider_contract.join(file)).unwrap();
    }
    fs::write(
        provider.join("package.truss"),
        r#"package "example/storage-product" {
    requires Product from "example/storage-product-contract" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation LinearDrop of Product {
    function empty<K: Integer, V: UnsignedInteger>() -> Result<Table<K, V>, AllocationError> {
        let rows = try allocate<Item<K, V>>(0)
        let slots = match allocate<UInt64>(0) {
            Success(owner) => owner,
            Error(reason) => { release_storage(rows); return Error(reason) },
        }
        Success(Table { rows: rows, slots: slots })
    }

    function close<K: Integer, V: UnsignedInteger>(state: Table<K, V>) -> () {
        release_storage(state.rows)
        release_storage(state.slots)
    }
}
"#;
    let source = provider.join("implementation.truss");
    let proof = provider.join("package.proof");
    fs::write(&source, implementation).unwrap();
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &provider, &["lock"]));
        succeed(command(writer, &provider, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&artifact), (2, 0));
        if !accepted.is_empty() {
            assert_eq!(accepted, artifact);
        }
        for reader in compilers {
            succeed(command(reader, &provider, &["proof", "check"]));
        }
        accepted = artifact;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for replacement in [
        "",
        "release_storage(state.rows)",
        "release_storage(state.extra)",
    ] {
        fs::write(
            &source,
            implementation.replace("release_storage(state.slots)", replacement),
        )
        .unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    for (before, after) in [
        ("allocate<UInt64>(0)", "allocate<UInt64>(1)"),
        (
            "release_storage(rows); return Error(reason)",
            "return Error(reason)",
        ),
        ("return Error(reason)", "return Error(forged)"),
        ("rows: rows, slots: slots", "rows: slots, slots: rows"),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    fs::write(&source, implementation).unwrap();
    fs::write(
        consumer.join("package.truss"),
        r#"package "storage-product-consumer" {
    requires Product from "example/storage-product-contract" version "1.0.0"
    bind Product to provider "example/storage-product" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("main.truss"),
        r#"function main() -> UInt8 imports P = Product effects { host_io } {
    let empty = match P.empty<Int16, UInt8>() { Success(table) => table, Error(_) => { return 3 } }
    let fresh_rows = empty.rows
    let fresh_slots = empty.slots
    let sizes = fresh_rows.len == 0 and fresh_rows.capacity == 0
        and fresh_slots.len == 0 and fresh_slots.capacity == 0
    P.close<Int16, UInt8>(P.Table { rows: fresh_rows, slots: fresh_slots })
    if sizes == false { return 4 }
    let rows = match allocate<P.Item<Int16, UInt8>>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    let slots = match allocate<UInt64>(2) {
        Success(owner) => owner,
        Error(_) => { release_storage(rows); return 2 },
    }
    P.close<Int16, UInt8>(P.Table { rows: rows, slots: slots })
    0
}
"#,
    )
    .unwrap();
    succeed(command(c0, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &consumer, &["check", "--replay-only"]));
        succeed(command(compiler, &consumer, &["run"]));
    }

    fs::write(
        provider_contract.join("definition.truss"),
        declaration.replace("Key: Integer, Value: UnsignedInteger", "Key, Value"),
    )
    .unwrap();
    fs::write(
        &source,
        implementation.replace("K: Integer, V: UnsignedInteger", "K, V"),
    )
    .unwrap();
    succeed(command(c0, &provider_contract, &["lock"]));
    succeed(command(c0, &provider_contract, &["proof", "update"]));
    succeed(command(c0, &provider, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &provider, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_replay_versioned_model_facts() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("snapshot-author");
    let contract = owner.join("packages/example/snapshot-matrix/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-snapshot-matrix\" { requires SnapshotMatrix from \"example/snapshot-matrix\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/snapshot-matrix\" {}\n",
    )
    .unwrap();
    let declarations = r#"record Row { score: UInt64 }
record Owners { rows: Storage<Row>, words: Storage<UInt64> }

contract SnapshotMatrix {
    model predicate contains(rows: Seq<Row>, words: Seq<UInt64>, minimum: UInt64) {
        forall(row, rows.len, exists(i, words.len, rows[row].score <= words[i] and words[i] >= minimum))
    }

    function revise(rows: Storage<Row>, words: Storage<UInt64>, minimum: UInt64, other: UInt64) -> Owners
        requires rows.len > 0 and contains(snapshot(rows), snapshot(words), minimum)
        ensures contains(old(snapshot(rows)), snapshot(result.words), minimum)
        terminates
}
"#;
    let declaration_path = contract.join("matrix.truss");
    fs::write(&declaration_path, declarations).unwrap();
    fs::write(
        owner.join("matrix.truss"),
        r#"implementation InlineSnapshotMatrix of SnapshotMatrix {
    function revise(rows: Storage<Row>, words: Storage<UInt64>, minimum: UInt64, other: UInt64) -> Owners {
        let mutable edited = rows
        edited[0] = Row { score: 18446744073709551615 }
        Owners { rows: edited, words: words }
    }
}
"#,
    )
    .unwrap();

    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    let author_contract = |declarations: &str| {
        fs::write(&declaration_path, declarations).unwrap();
        succeed(command(bootstrap, &contract, &["lock"]));
        succeed(command(bootstrap, &contract, &["proof", "update"]));
    };
    author_contract(declarations);

    let proof = owner.join("package.proof");
    let mut released = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&evidence), (1, 0));
        if !released.is_empty() {
            assert_eq!(evidence, released);
        }
        released = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &released).unwrap();

    let old = "ensures contains(old(snapshot(rows)), snapshot(result.words), minimum)";
    for changed in [
        "ensures contains(snapshot(result.rows), snapshot(result.words), minimum)",
        "ensures contains(old(snapshot(rows)), snapshot(result.words), other)",
    ] {
        assert_eq!(declarations.matches(old).count(), 1);
        author_contract(&declarations.replace(old, changed));
        for writer in compilers {
            succeed(command(writer, &owner, &["lock"]));
            assert_rejected(&command(writer, &owner, &["proof", "update"]), &["revise"]);
            assert_eq!(fs::read(&proof).unwrap(), released);
        }
    }
}

#[test]
fn both_compilers_replay_private_record_search_with_imported_equality() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let author = fixture.0.join("author");
    let example = author.join("packages/example");
    let contract = example.join("example-map/1.0.0");
    let equality = example.join("equality/1.0.0");
    let direct = example.join("direct-equality/1.0.0");
    let direct_contract = direct.join("packages/example/equality/1.0.0");
    for item in [&contract, &equality, &direct_contract] {
        fs::create_dir_all(item).unwrap();
    }
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    for (item, name) in [(&contract, "example-map"), (&equality, "equality")] {
        fs::write(
            item.join("package.truss"),
            format!("package \"example/{name}\" {{}}\n"),
        )
        .unwrap();
    }
    let map = include_str!("../../../library/collections/scalar-map/scalar_map.truss");
    let entry = map.split_once("record ScalarTable").unwrap().0;
    let hit_start = map.find("record ScalarHit").unwrap();
    let hit_end = map.find("record ScalarPut").unwrap();
    let lookup_start = map.find("    function probe<").unwrap();
    let lookup_end = map.find("    function put<").unwrap();
    let hit = &map[hit_start..hit_end];
    let lookup = &map[lookup_start..lookup_end];
    fs::write(
        contract.join("contract.truss"),
        format!("{entry}{hit}contract ExampleMap {{\n{lookup}}}\n"),
    )
    .unwrap();
    let equality_spec = r#"contract ScalarKeys {
    function agree<T: Integer>(left: T, right: T) -> Bool
        ensures if result { left == right } else { left != right }
        terminates
}
"#;
    let equality_body = r#"implementation Direct of ScalarKeys {
    function agree<K: Integer>(one: K, two: K) -> Bool { one == two }
}
"#;
    fs::write(equality.join("equality.truss"), equality_spec).unwrap();
    fs::write(direct.join("direct.truss"), equality_body).unwrap();
    fs::write(
        direct.join("package.truss"),
        r#"package "example/direct-equality" {
    requires ScalarKeys from "example/equality" version "1.0.0"
}
"#,
    )
    .unwrap();
    let publish = |package: &Path| {
        succeed(command(bootstrap, package, &["lock"]));
        succeed(command(bootstrap, package, &["proof", "update"]));
    };
    let stage_equality = || {
        publish(&equality);
        for name in [
            "package.truss",
            "package.lock",
            "package.proof",
            "equality.truss",
        ] {
            fs::copy(equality.join(name), direct_contract.join(name)).unwrap();
        }
        publish(&direct);
    };
    publish(&contract);
    stage_equality();
    fs::write(
        author.join("package.truss"),
        r#"package "example/located-map" {
    requires ExampleMap from "example/example-map" version "1.0.0"
    requires ScalarKeys from "example/equality" version "1.0.0"
    bind ScalarKeys to provider "example/direct-equality" version "1.0.0"
}
"#,
    )
    .unwrap();
    let actual =
        include_str!("../../../library/collections/scalar-map/linear/linear_scalar_map.truss");
    let helper_start = actual.find("    private function locate<").unwrap();
    let helper_end = actual.find("    function put<").unwrap();
    let helper = actual[helper_start..helper_end].replace("K.equal<Key>", "K.agree<Key>");
    let definition = format!("implementation Located of ExampleMap {{\n{helper}}}\n",);
    let source = author.join("located.truss");
    let proof = author.join("package.proof");
    fs::write(&source, &definition).unwrap();
    succeed(command(bootstrap, &author, &["lock"]));
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&evidence), (4, 0));
        if !expected.is_empty() {
            assert_eq!(evidence, expected);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        expected = evidence;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();
    let client = fixture.0.join("client");
    let client_store = client.join("packages/example");
    for (name, path, source_name) in [
        ("example-map", &contract, "contract.truss"),
        ("equality", &equality, "equality.truss"),
        ("direct-equality", &direct, "direct.truss"),
        ("located-map", &author, "located.truss"),
    ] {
        let target = client_store.join(name).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for member in [
            "package.truss",
            "package.lock",
            "package.proof",
            source_name,
        ] {
            fs::copy(path.join(member), target.join(member)).unwrap();
        }
    }
    fs::write(
        client.join("package.truss"),
        r#"package "lookup-client" {
    requires ExampleMap from "example/example-map" version "1.0.0"
    bind ExampleMap to provider "example/located-map" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports M = ExampleMap {
    let minimum: Int64 = -9223372036854775808
    let maximum: Int64 = 9223372036854775807
    let signed: [M.ScalarEntry<Int64, UInt8>; 4] = [
        M.ScalarEntry { key: minimum, value: 17 },
        M.ScalarEntry { key: minimum, value: 24 },
        M.ScalarEntry { key: maximum, value: 31 },
        M.ScalarEntry { key: 0, value: 5 },
    ]
    let buckets: [M.ScalarBucket; 1] = [M.ScalarBucket { head: 0, next: 0 }]
    match M.lookup<Int64, UInt8>(&signed, &buckets, minimum) {
        Some(hit) => { if hit.index != 0 or hit.value != 17 { return 1 } },
        None => { return 2 },
    }
    match M.lookup<Int64, UInt8>(&signed, &buckets, maximum) {
        Some(hit) => { if hit.index != 2 or hit.value != 31 { return 3 } },
        None => { return 4 },
    }
    match M.lookup<Int64, UInt8>(&signed, &buckets, -3) {
        Some(_) => { return 5 },
        None => {},
    }
    let unsigned: [M.ScalarEntry<UInt64, UInt64>; 1] =
        [M.ScalarEntry { key: 18446744073709551615, value: 18446744073709551615 }]
    match M.probe<UInt64, UInt64>(&unsigned, &buckets, 18446744073709551615) {
        Some(hit) => { if hit.index != 0 or hit.value != 18446744073709551615 { return 6 } },
        None => { return 7 },
    }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    for (before, after) in [
        ("index: UInt64 = 0", "index: UInt64 = 1"),
        (
            "lookup<Key, Value>(rows, buckets, key)",
            "lookup<Value, Key>(rows, buckets, key)",
        ),
        ("rows[index] = ScalarEntry", "rows[index + 1] = ScalarEntry"),
        (
            "index: index, value: rows[index].value",
            "index: 0, value: rows[index].value",
        ),
        (
            "K.agree<Key>(rows[index].key, key)",
            "K.agree<Key>(key, key)",
        ),
    ] {
        assert_eq!(definition.matches(before).count(), 1);
        fs::write(&source, definition.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, definition).unwrap();
    fs::write(
        equality.join("equality.truss"),
        equality_spec.replace(
            "left == right } else { left != right",
            "left != right } else { left == right",
        ),
    )
    .unwrap();
    fs::write(
        direct.join("direct.truss"),
        equality_body.replace("one == two", "one != two"),
    )
    .unwrap();
    stage_equality();
    succeed(command(bootstrap, &author, &["lock"]));
    for compiler in compilers {
        // A different, independently valid dependency contract cannot stand in for equality.
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_checked_ranked_word_loops() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("fingerprint-author");
    let contract = owner.join("packages/example/fingerprint/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/hash\" { requires WordFingerprint from \"example/fingerprint\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/fingerprint\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("fingerprint.truss"), r#"contract WordFingerprint {
    model function key_fingerprint(key: Seq<UInt8>, length: UInt64) -> UInt64
        requires length <= key.len
        decreases length
    {
        if length == 0 { 14695981039346656037 } else {
            wrapping_multiply<UInt64>(
                bitwise_xor<UInt64>(key_fingerprint(key, length - 1), key[length - 1]),
                1099511628211,
            )
        }
    }

    function fingerprint(key: &Slice<UInt8>) -> UInt64 effects { read(key) }
        ensures result == key_fingerprint(snapshot(key), key.len)
        terminates

    function fingerprint_index_window(bytes: &Slice<UInt8>, start: UInt64, length: UInt64)
        -> UInt64 effects { read(bytes) }
        requires to_natural(start) + length <= bytes.len
        ensures result == key_fingerprint(slice(snapshot(bytes), start, to_natural(start) + length), length)
        terminates
}
"#).unwrap();
    let source = r#"implementation HashWordCounts of WordFingerprint {
    function fingerprint(key: &Slice<UInt8>) -> UInt64
    {
        let mutable hash: UInt64 = 14695981039346656037
        let mutable index: UInt64 = 0
        proof { assert unfold(key_fingerprint(snapshot(key), index)) }
        while index < key.len
            invariant index <= key.len
            invariant hash == key_fingerprint(snapshot(key), index)
            decreases key.len - index
        {
            let next = index + 1
            proof { assert unfold(key_fingerprint(snapshot(key), next)) }
            hash = wrapping_multiply(bitwise_xor(hash, UInt64(key[index])), 1099511628211)
            proof {
                assert hash == wrapping_multiply<UInt64>(
                    bitwise_xor<UInt64>(key_fingerprint(snapshot(key), index), key[index]), 1099511628211)
            }
            index = next
        }
        hash
    }

    function fingerprint_index_window(bytes: &Slice<UInt8>, start: UInt64, length: UInt64)
        -> UInt64
    {
        let mutable hash: UInt64 = 14695981039346656037
        let mutable index: UInt64 = 0
        proof { assert unfold(key_fingerprint(slice(snapshot(bytes), start, to_natural(start) + length), index)) }
        while index < length
            invariant index <= length
            invariant hash == key_fingerprint(slice(snapshot(bytes), start, to_natural(start) + length), index)
            decreases length - index
        {
            let at = start + index
            let next = index + 1
            proof { assert unfold(key_fingerprint(slice(snapshot(bytes), start, to_natural(start) + length), next)) }
            hash = wrapping_multiply(bitwise_xor(hash, UInt64(bytes[at])), 1099511628211)
            proof {
                assert bytes[at] == slice(snapshot(bytes), start, to_natural(start) + length)[index]
                assert hash == wrapping_multiply<UInt64>(
                    bitwise_xor<UInt64>(key_fingerprint(slice(snapshot(bytes), start, to_natural(start) + length), index),
                        slice(snapshot(bytes), start, to_natural(start) + length)[index]), 1099511628211)
            }
            index = next
        }
        hash
    }

}
"#;
    let source_path = owner.join("hash.truss");
    fs::write(&source_path, source).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));

    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        assert_eq!(proof_witness_count(&evidence), 8);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (old, new) in [
        (
            "UInt64(key[index])), 1099511628211)",
            "UInt64(key[index])), 1099511628213)",
        ),
        (
            "key_fingerprint(snapshot(key), index)) }",
            "key_fingerprint(snapshot(key), to_natural(key.len) + 1)) }",
        ),
    ] {
        assert_eq!(source.matches(old).count(), 1);
        fs::write(&source_path, source.replace(old, new)).unwrap();
        for writer in compilers {
            assert_rejected(
                &command(writer, &owner, &["proof", "update"]),
                &["fingerprint"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_check_loop_assignments_in_ranked_match_arms() {
    const CONTRACT: &str = include_str!("../fixtures/ranked-match-assignments/contract.truss");
    const PROVIDER: &str = include_str!("../fixtures/ranked-match-assignments/provider.truss");
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("ranked-match");
    let contract = owner.join("packages/example/ranked-match/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/ranked-match\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("contract.truss"), CONTRACT).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-ranked-match\" { requires RankedMatch from \"example/ranked-match\" version \"1.0.0\" }\n",
    )
    .unwrap();
    let source = owner.join("provider.truss");
    fs::write(&source, PROVIDER).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    succeed(command(bootstrap, &contract, &["lock", "--offline"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    succeed(command(bootstrap, &owner, &["lock", "--offline"]));
    for writer in compilers {
        succeed(command(writer, &owner, &["proof", "update"]));
        for reader in compilers {
            succeed(command(reader, &owner, &["proof", "check"]));
        }
        fs::remove_file(owner.join("package.proof")).unwrap();
    }

    // The selected arm now increments a loop-carried local past the bound.
    let assignment = "value = step.byte";
    assert_eq!(PROVIDER.matches(assignment).count(), 1);
    fs::write(
        &source,
        PROVIDER.replace(assignment, "value = value + step.byte"),
    )
    .unwrap();
    for writer in compilers {
        assert_rejected(&command(writer, &owner, &["proof", "update"]), &["sample"]);
    }
}

#[test]
fn both_compilers_replay_guarded_tagged_calls() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("owner");
    let contract = owner.join("packages/example/index/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-index\" { requires Index from \"example/index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/index\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("index.truss"),
        r#"record Hit { slot: UInt64, value: UInt64 }
contract Index {
    model predicate optional(n: UInt64) { if n == 0 { true } else { n > 5 } }
    function hit(n: UInt64) -> Option<Hit>
        requires optional(n)
        ensures match result {
            Some(value) => value.slot == 0 and value.value == n and n > 5,
            None => n == 0,
        }
        terminates
}
"#,
    )
    .unwrap();
    let original = r#"implementation InlineIndex of Index {
    function hit(n: UInt64) -> Option<Hit> {
        if n == 0 { return None }
        proof { assert n > 5 }
        locate(n)
    }
    private function locate(n: UInt64) -> Option<Hit> effects {}
        requires n > 5
        ensures match result {
            Some(value) => value.slot == 0 and value.value == n and n > 5,
            None => n == 0,
        }
        terminates
    {
        Some(Hit { slot: 0, value: n })
    }
}
"#;
    let source = owner.join("index.truss");
    fs::write(&source, original).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));

    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (old, new) in [
        ("if n == 0 { return None }", "if n == 1 { return None }"),
        ("requires n > 5", "requires n > 6"),
    ] {
        assert_eq!(original.matches(old).count(), 1);
        fs::write(&source, original.replace(old, new)).unwrap();
        for writer in compilers {
            assert_rejected(&command(writer, &owner, &["proof", "update"]), &["hit"]);
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_guarded_generic_integer_reinterpretation() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let client = fixture.0.join("client");
    let packages = client.join("packages/example");
    let contract = packages.join("generic-hash/1.0.0");
    let provider = packages.join("signed-hash/1.0.0");
    let dependency = provider.join("packages/example/generic-hash/1.0.0");
    for folder in [&contract, &dependency] {
        fs::create_dir_all(folder).unwrap();
    }
    let command = |tool: &Path, root: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(root).args(args))
    };
    fs::write(
        contract.join("package.truss"),
        "package \"example/generic-hash\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("definition.truss"),
        r#"contract GenericHash {
    function bucket<Key: Integer>(key: Key) -> UInt64 terminates
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));
    for file in [
        "package.truss",
        "definition.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(contract.join(file), dependency.join(file)).unwrap();
    }
    fs::write(
        provider.join("package.truss"),
        r#"package "example/signed-hash" {
    requires GenericHash from "example/generic-hash" version "1.0.0"
}
"#,
    )
    .unwrap();
    let conversion = "if key < 0 { reinterpret_bits<UInt64>(Int64(key)) } else { UInt64(key) }";
    let body = format!(
        r#"implementation SignedHash of GenericHash {{
    function bucket<Key: Integer>(key: Key) -> UInt64 {{
        {conversion}
    }}

    private function bucket_for<Key: Integer>(key: Key) -> UInt64 terminates {{
        {conversion}
    }}
}}
"#
    );
    let implementation = provider.join("implementation.truss");
    fs::write(&implementation, &body).unwrap();
    succeed(command(bootstrap, &provider, &["lock"]));
    let proof = provider.join("package.proof");
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(command(writer, &provider, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&artifact), (2, 0));
        if !expected.is_empty() {
            assert_eq!(artifact, expected);
        }
        for reader in compilers {
            succeed(command(reader, &provider, &["proof", "check"]));
        }
        expected = artifact;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();
    let valid = "reinterpret_bits<UInt64>(Int64(key))";
    for invalid in ["UInt64(key)", "reinterpret_bits<UInt64>(Int8(key))"] {
        // Fail the independently checked private declaration after the public body passes.
        let index = body.rfind(valid).unwrap();
        let mut changed = body.clone();
        changed.replace_range(index..index + valid.len(), invalid);
        fs::write(&implementation, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &provider, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&implementation, &body).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "hash-range-client" {
    requires GenericHash from "example/generic-hash" version "1.0.0"
    bind GenericHash to provider "example/signed-hash" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports H = GenericHash {
    if H.bucket<Int64>(-9223372036854775808) != 9223372036854775808 { return 1 }
    if H.bucket<Int16>(-3) != 18446744073709551613 { return 2 }
    if H.bucket<Int8>(0) != 0 { return 3 }
    if H.bucket<Int64>(9223372036854775807) != 9223372036854775807 { return 4 }
    if H.bucket<UInt8>(255) != 255 { return 5 }
    if H.bucket<UInt64>(18446744073709551615) != 18446744073709551615 { return 6 }
    0
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_certified_tagged_call_matches() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("owner");
    let contract = owner.join("packages/example/index/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-index\" { requires Index from \"example/index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/index\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("index.truss"),
        r#"record Hit { slot: UInt64, value: UInt64 }
contract Index {
    function hit(n: UInt64, extent: UInt64) -> Option<Hit>
        requires 0 < extent
        ensures match result {
            Some(value) => 0 < value.slot and value.slot < extent and value.value == n,
            None => true,
        }
        terminates
}
"#,
    )
    .unwrap();
    let original = r#"implementation InlineIndex of Index {
    function hit(n: UInt64, extent: UInt64) -> Option<Hit> {
        let home = n modulo extent
        match locate(n, home, extent) {
            Success(found) => Some(found),
            Error(_) => None,
        }
    }
    private function locate(n: UInt64, home: UInt64, extent: UInt64) -> Result<Hit, UInt64> effects {}
        requires home < extent
        ensures match result {
            Success(value) => 0 < value.slot and value.slot < extent and value.value == n,
            Error(seen) => seen == 0,
        }
        terminates
    {
        if home == 0 { return Error(0) }
        Success(Hit { slot: home, value: n })
    }
}
"#;
    let source = owner.join("index.truss");
    fs::write(&source, original).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));

    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (old, new) in [
        (
            "Success(found) => Some(found)",
            "Success(found) => Some(Hit { slot: extent, value: found.value })",
        ),
        ("requires home < extent", "requires home + 1 < extent"),
    ] {
        assert_eq!(original.matches(old).count(), 1);
        fs::write(&source, original.replace(old, new)).unwrap();
        for writer in compilers {
            assert_rejected(&command(writer, &owner, &["proof", "update"]), &["hit"]);
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_acyclic_generic_hash_lookup() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [bootstrap, stage_one.as_path()];
    let client = fixture.0.join("client");
    let store = client.join("packages");
    let author = store.join("example/hash-lookup/1.0.0");
    let author_store = author.join("packages");
    let contract = store.join("example/scalar-map/1.0.0");
    let command = |tool: &Path, root: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(root).args(args))
    };
    let map = include_str!("../../../library/collections/scalar-map/scalar_map.truss");
    let records = map.split_once("contract ScalarMap").unwrap().0;
    let first = map.find("    function probe<").unwrap();
    let last = map.find("    function put<").unwrap();
    let remove = map.find("    function remove_at<").unwrap();
    let close = map.find("    function close<").unwrap();
    let observed = r#"    function observe<Key: Integer, Value: Integer>(rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, key: Key)
        -> ScalarPut<Key, Value>
        ensures result.index <= old(rows.len)
            and forall(prior, result.index, old(rows[prior].key) != key)
            and same_allocation(result.rows, old(rows)) and same_allocation(result.buckets, old(buckets))
            and same_elements(result.rows, old(rows))
            and if result.index >= old(buckets.len) { same_elements(result.buckets, old(buckets)) } else { true }
        terminates
"#;
    let declaration = format!(
        "{records}contract ScalarMap {{\n{}{}{observed}}}\n",
        &map[first..last],
        &map[remove..close]
    );
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/scalar-map\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("scalar_map.truss"), &declaration).unwrap();
    succeed(command(bootstrap, &contract, &["lock"]));
    succeed(command(bootstrap, &contract, &["proof", "update"]));

    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/scalar-keys");
    let roles = [
        (
            library.to_path_buf(),
            "truss/collections/scalar-keys",
            "scalar_keys.truss",
        ),
        (
            library.join("ordered"),
            "truss/collections/scalar-keys/ordered",
            "ordered_scalar_keys.truss",
        ),
    ];
    for (path, coordinate, source) in roles {
        for package_store in [&store, &author_store] {
            let destination = package_store.join(coordinate).join("1.0.0");
            fs::create_dir_all(&destination).unwrap();
            for member in ["package.truss", "package.lock", "package.proof", source] {
                fs::copy(path.join(member), destination.join(member)).unwrap();
            }
        }
    }
    let vector = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/vec");
    for (directory, coordinate, source) in [
        (vector.to_path_buf(), "truss/collections/vec", "vec.truss"),
        (
            vector.join("inline"),
            "truss/collections/vec/inline",
            "inline_vec.truss",
        ),
    ] {
        for package_store in [&store, &author_store] {
            let destination = package_store.join(coordinate).join("1.0.0");
            fs::create_dir_all(&destination).unwrap();
            for member in ["package.truss", "package.lock", "package.proof", source] {
                fs::copy(directory.join(member), destination.join(member)).unwrap();
            }
        }
    }
    let own_contract = author_store.join("example/scalar-map/1.0.0");
    fs::create_dir_all(&own_contract).unwrap();
    for member in [
        "package.truss",
        "package.lock",
        "package.proof",
        "scalar_map.truss",
    ] {
        fs::copy(contract.join(member), own_contract.join(member)).unwrap();
    }
    fs::write(
        author.join("package.truss"),
        r#"package "example/hash-lookup" {
    requires ScalarMap from "example/scalar-map" version "1.0.0"
    requires ScalarKeys from "truss/collections/scalar-keys" version "1.0.0"
    bind ScalarKeys to provider "truss/collections/scalar-keys/ordered" version "1.0.0"
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
"#,
    )
    .unwrap();

    let complete =
        include_str!("../../../library/collections/scalar-map/hash/hash_scalar_map.truss");
    let first = complete
        .find("    private function locate_prefix<")
        .unwrap();
    let last = complete.find("    private function write_at<").unwrap();
    let mut body = complete[first..last].to_owned();
    for name in ["locate_prefix", "checked_hint", "hint", "locate"] {
        body = body.replacen(
            &format!("function {name}<Key, Value>"),
            &format!("function {name}<Key: Integer, Value: Integer>"),
            1,
        );
    }
    if body.contains("K.hash<Key>(key)") {
        let hint = body.find("    private function hint<").unwrap();
        body.insert_str(
            hint,
            r#"    private function bucket_hash<Key: Integer>(key: Key) -> UInt64 terminates {
        if key < 0 { reinterpret_bits<UInt64>(Int64(key)) } else { UInt64(key) }
    }

"#,
        );
        body = body.replacen("K.hash<Key>(key)", "bucket_hash<Key>(key)", 1);
    }
    let prepend = complete.find("    private function prepend<").unwrap();
    let certified = complete
        .find("    private function prepend_certified(")
        .unwrap();
    body.push_str(
        &complete[prepend..certified]
            .replacen("function prepend<Key>", "function prepend<Key: Integer>", 1)
            .replace("K.hash<Key>(key)", "bucket_hash<Key>(key)")
            .replace(
                "imports K = ScalarKeys effects { read(slots), write(slots) }",
                "effects { read(slots), write(slots) }",
            ),
    );
    let index_rows = complete.find("    private function index_rows<").unwrap();
    body.push_str(&complete[certified..index_rows]);
    let rebuild = complete.find("    private function rebuild<").unwrap();
    body.push_str(
        &complete[index_rows..rebuild]
            .replacen(
                "function index_rows<Key, Value>",
                "function index_rows<Key: Integer, Value: Integer>",
                1,
            )
            .replace("K.hash<Key>", "bucket_hash<Key>")
            .replace("imports K = ScalarKeys effects", "effects"),
    );
    let growth = complete.find("    private function growth(").unwrap();
    body.push_str(&complete[rebuild..growth].replacen(
        "function rebuild<Key, Value>",
        "function rebuild<Key: Integer, Value: Integer>",
        1,
    ));
    let write = complete.find("    private function write_at<").unwrap();
    let reserve = complete
        .find("    private function reserve_buckets(")
        .unwrap();
    body.push_str(&complete[write..reserve].replacen(
        "function write_at<Key, Value>",
        "function write_at<Key: Integer, Value: Integer>",
        1,
    ));
    let remove = complete.find("    function remove_at<").unwrap();
    let close = complete.find("    function close<").unwrap();
    body.push_str(&complete[remove..close]);
    let constants = complete.find("    const MAX_ROWS").unwrap();
    let open = complete.find("    function empty<").unwrap();
    let grow = complete.find("    private function grow<").unwrap();
    let put = complete.find("    function put<").unwrap();
    body.push_str(&complete[reserve..prepend]);
    body.push_str(&complete[growth..put].replacen(
        "function grow<Key, Value>",
        "function grow<Key: Integer, Value: Integer>",
        1,
    ));
    assert!(grow < put);
    body.push_str(r#"    function observe<Key: Integer, Value: Integer>(rows: Storage<ScalarEntry<Key, Value>>, buckets: Storage<ScalarBucket>, key: Key)
        -> ScalarPut<Key, Value>
    {
        let mutable updated_buckets = buckets
        let index = locate<Key, Value>(&rows, &updated_buckets, key)
        if index < updated_buckets.len { prepend<Key>(&mutable updated_buckets, index, key) }
        ScalarPut { rows: rows, buckets: updated_buckets, index: index, replaced: false }
    }
"#);
    let provider = format!(
        "implementation HashLookup of ScalarMap {{\n{}{body}}}\n",
        &complete[constants..open]
    );
    let source = author.join("hash_lookup.truss");
    let proof = author.join("package.proof");
    fs::write(&source, &provider).unwrap();
    succeed(command(bootstrap, &author, &["lock"]));
    let mut expected = Vec::new();
    for writer in compilers {
        succeed(command(writer, &author, &["proof", "update"]));
        let artifact = fs::read(&proof).unwrap();
        assert_eq!(proof_inventory(&artifact), (17, 0));
        if !expected.is_empty() {
            assert_eq!(artifact, expected);
        }
        for reader in compilers {
            succeed(command(reader, &author, &["proof", "check"]));
        }
        expected = artifact;
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();
    for (before, after) in [
        ("        if buckets.len == 0 { return rows.len }\n", ""),
        ("examined = examined + 1", "examined = examined + 0"),
        (
            "        }\n        checked_hint<Key, Value>(rows, key, first)",
            "        }\n        hint<Key, Value>(rows, buckets, key)",
        ),
    ] {
        assert_eq!(provider.matches(before).count(), 1);
        fs::write(&source, provider.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    let (previous, indexed) = provider
        .split_once("    private function prepend_certified")
        .unwrap();
    let old_read = "        let home_next = slots[home].next";
    let first_store = "        slots[row] = ScalarBucket";
    let stale = previous
        .replace(first_store, "        let before = slots[home].next\n        slots[row] = ScalarBucket")
        .replace(old_read, "        let home_next = slots[home].next\n        if home_next != before { let impossible = slots[slots.len].head }");
    let false_frame = previous.replace(
        "        requires row < slots.len\n",
        "        requires row < slots.len\n        ensures same_elements_except(slots, row)\n",
    );
    for changed in [stale, false_frame] {
        let invalid = format!("{changed}    private function prepend_certified{indexed}");
        assert_ne!(invalid, provider);
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    for (before, after) in [
        (
            "requires home < slots.len and row < slots.len",
            "requires row < slots.len",
        ),
        ("let next = slots[home].head", "let next = row + 1"),
        (
            "forall(index, to_natural(row) + 1, slots[index].next <= index)",
            "forall(index, to_natural(row) + 1, slots[index].next < index)",
        ),
    ] {
        assert_eq!(indexed.matches(before).count(), 1);
        let invalid = format!(
            "{previous}    private function prepend_certified{}",
            indexed.replace(before, after),
        );
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    let (before_loop, loop_body) = provider
        .split_once("    private function index_rows")
        .unwrap();
    let (loop_body, _) = loop_body
        .split_once("    private function rebuild")
        .unwrap();
    let (original_rebuild, after_rebuild) = provider
        .split_once("    private function rebuild")
        .unwrap()
        .1
        .split_once("    private function write_at")
        .unwrap();
    for (before, after) in [
        ("let home = hash modulo slots.len", "let home = slots.len"),
        ("index = index + 1", "index = index + 0"),
        (
            " and forall(bucket, slots.len, slots[bucket].head <= 0)",
            "",
        ),
        (
            "and forall(row, rows.len, slots[row].next <= row)",
            "and forall(row, rows.len, slots[row].next <= row)
            and (if slots.len > 0 { slots[0].head == old(slots[0].head) } else { true })",
        ),
    ] {
        assert_eq!(loop_body.matches(before).count(), 1);
        let invalid = format!(
            "{before_loop}    private function index_rows{}    private function rebuild{original_rebuild}    private function write_at{after_rebuild}",
            loop_body.replace(before, after),
        );
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    let previous = provider
        .split_once("    private function rebuild")
        .unwrap()
        .0;
    for (before, after) in [
        (
            "slots[index] = ScalarBucket { head: 0, next: 0 }",
            "slots[index] = ScalarBucket { head: 1, next: 0 }",
        ),
        ("index = index + 1", "index = index + 2"),
        ("        requires rows.len <= slots.len", ""),
    ] {
        assert_eq!(original_rebuild.matches(before).count(), 1);
        let invalid = format!(
            "{previous}    private function rebuild{}    private function write_at{after_rebuild}",
            original_rebuild.replace(before, after),
        );
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    for (before, after) in [
        ("if current.len <= updated_buckets.len {", "if true {"),
        (
            "rebuild<Key, Value>(&current, &mutable updated_buckets)",
            "rebuild<Key, Value>(&updated_buckets, &mutable updated_buckets)",
        ),
    ] {
        assert_eq!(provider.matches(before).count(), 1);
        fs::write(&source, provider.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["remove_at"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    let (before_growth, indexed_growth) =
        provider.split_once("    private function grow<").unwrap();
    for (before, after) in [
        (
            "        index_rows<Key, Value>(&current, &mutable fresh)\n",
            "",
        ),
        ("reserve_buckets(capacity)", "reserve_buckets(rows.len)"),
        ("                release_storage(fresh)\n", ""),
    ] {
        assert_eq!(indexed_growth.matches(before).count(), 1);
        let invalid = format!(
            "{before_growth}    private function grow<{}",
            indexed_growth.replace(before, after)
        );
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, &author, &["proof", "update"]), &["grow"]);
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    let (before_observe, observe) = provider.split_once("    function observe<").unwrap();
    for (before, after) in [
        (
            "locate<Key, Value>(&rows, &updated_buckets, key)",
            "locate<Key, Value>(&rows, &rows, key)",
        ),
        (
            "if index < updated_buckets.len { prepend<Key>(&mutable updated_buckets, index, key) }",
            "prepend<Key>(&mutable updated_buckets, index, key)",
        ),
    ] {
        assert_eq!(observe.matches(before).count(), 1);
        let invalid = format!(
            "{before_observe}    function observe<{}",
            observe.replace(before, after)
        );
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["observe"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, provider).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "hash-lookup-client" {
    requires ScalarMap from "example/scalar-map" version "1.0.0"
    bind ScalarMap to provider "example/hash-lookup" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports M = ScalarMap {
    let minimum: Int64 = -9223372036854775808
    let rows: [M.ScalarEntry<Int64, UInt8>; 2] = [
        M.ScalarEntry { key: minimum, value: 17 },
        M.ScalarEntry { key: minimum, value: 24 },
    ]
    let buckets: [M.ScalarBucket; 2] = [M.ScalarBucket { head: 2, next: 0 },
        M.ScalarBucket { head: 0, next: 0 }]
    match M.probe<Int64, UInt8>(&rows, &buckets, minimum) {
        Some(hit) => { if hit.index != 1 or hit.value != 24 { return 1 } },
        None => { return 2 },
    }
    match M.lookup<Int64, UInt8>(&rows, &buckets, minimum) {
        Some(hit) => { if hit.index != 0 or hit.value != 17 { return 3 } },
        None => { return 4 },
    }
    match M.lookup<Int64, UInt8>(&rows, &buckets, -3) { Some(_) => 5, None => 0 }
}
"#,
    )
    .unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
    fs::write(client.join("main.truss"), r#"function exercise(rebuild_cache: Bool) -> UInt8 imports M = ScalarMap effects { host_io } {
    let mutable rows = match allocate<M.ScalarEntry<Int8, UInt64>>(2) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    let mutable buckets = match allocate<M.ScalarBucket>(if rebuild_cache { 2 } else { 0 }) {
        Success(owner) => owner, Error(_) => { release_storage(rows); return 2 },
    }
    let first = initialize_next(rows, M.ScalarEntry { key: -128, value: 18446744073709551615 })
    let second = initialize_next(rows, M.ScalarEntry { key: -1, value: 7 })
    if first == false or second == false or rows.len < 2 {
        release_storage(rows); release_storage(buckets); return 3
    }
    if rebuild_cache {
        let first_bucket = initialize_next(buckets, M.ScalarBucket { head: 2, next: 1 })
        let second_bucket = initialize_next(buckets, M.ScalarBucket { head: 2, next: 1 })
        if first_bucket == false or second_bucket == false {
            release_storage(rows); release_storage(buckets); return 4
        }
    }
    let removed = M.remove_at<Int8, UInt64>(rows, buckets, 0)
    let current = removed.rows
    let updated = removed.buckets
    let row_ok = if current.len == 1 { current[0].key == -1 and current[0].value == 7 } else { false }
    let cache_ok = if rebuild_cache {
        if updated.len == 2 { updated[0].head == 0 and updated[0].next == 0 and updated[1].head == 1 } else { false }
    } else { updated.len == 0 }
    release_storage(current)
    release_storage(updated)
    if row_ok and cache_ok and removed.key == -128 and removed.value == 18446744073709551615 { 0 } else { 5 }
}
function main() -> UInt8 effects { host_io } {
    let rebuilt = exercise(true)
    if rebuilt != 0 { return rebuilt }
    exercise(false)
}
"#).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    fs::write(client.join("main.truss"), r#"function exercise(key: Int8, hit: Bool) -> UInt8 imports M = ScalarMap effects { host_io } {
    let mutable rows = match allocate<M.ScalarEntry<Int8, UInt64>>(1) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    let mutable buckets = match allocate<M.ScalarBucket>(1) {
        Success(owner) => owner, Error(_) => { release_storage(rows); return 2 },
    }
    let row = initialize_next(rows, M.ScalarEntry { key: -128, value: 18446744073709551615 })
    let bucket = initialize_next(buckets, M.ScalarBucket { head: 0, next: 0 })
    if row == false or bucket == false { release_storage(rows); release_storage(buckets); return 3 }
    let observed = M.observe<Int8, UInt64>(rows, buckets, key)
    let kept = observed.rows
    let changed = observed.buckets
    let same_row = if kept.len == 1 { kept[0].key == -128 and kept[0].value == 18446744073709551615 } else { false }
    let expected = if hit { 1 } else { 0 }
    let frame = if changed.len == 1 { changed[0].head == expected and changed[0].next == 0 } else { false }
    release_storage(kept)
    release_storage(changed)
    if same_row and frame and if hit { observed.index == 0 } else { observed.index == 1 } { 0 } else { 4 }
}
function main() -> UInt8 effects { host_io } {
    if exercise(-128, true) != 0 { return 1 }
    exercise(0, false)
}
"#).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }

    let strengthened = declaration.replace(
        "and result.buckets.len == old(buckets.len)",
        "and result.buckets.len == old(buckets.len) and same_elements(result.buckets, old(buckets))",
    );
    assert_ne!(strengthened, declaration);
    fs::write(own_contract.join("scalar_map.truss"), strengthened).unwrap();
    succeed(command(bootstrap, &own_contract, &["lock"]));
    succeed(command(bootstrap, &own_contract, &["proof", "update"]));
    succeed(command(bootstrap, &author, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &author, &["proof", "update"]),
            &["remove_at"],
        );
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_full_scalar_map_releases() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let tools = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections");
    let command = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    let shared = [
        (
            "scalar-map",
            "truss/collections/scalar-map",
            "scalar_map.truss",
        ),
        (
            "scalar-keys",
            "truss/collections/scalar-keys",
            "scalar_keys.truss",
        ),
        (
            "scalar-keys/direct",
            "truss/collections/scalar-keys/direct",
            "direct_scalar_keys.truss",
        ),
        (
            "scalar-keys/ordered",
            "truss/collections/scalar-keys/ordered",
            "ordered_scalar_keys.truss",
        ),
        ("vec", "truss/collections/vec", "vec.truss"),
        (
            "vec/inline",
            "truss/collections/vec/inline",
            "inline_vec.truss",
        ),
    ];
    let copy = |source: &Path, target: &Path, member: &str| {
        fs::create_dir_all(target).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", member] {
            fs::copy(source.join(file), target.join(file)).unwrap();
        }
    };
    for (provider, member, count) in [
        ("hash", "hash_scalar_map.truss", 19),
        ("linear", "linear_scalar_map.truss", 8),
    ] {
        let client = fixture.0.join(provider);
        let packages = client.join("packages");
        let coordinate = format!("truss/collections/scalar-map/{provider}");
        let author = packages.join(&coordinate).join("1.0.0");
        copy(
            &library.join(format!("scalar-map/{provider}")),
            &author,
            member,
        );
        for (path, coordinate, module) in shared {
            for store in [&packages, &author.join("packages")] {
                copy(
                    &library.join(path),
                    &store.join(coordinate).join("1.0.0"),
                    module,
                );
            }
        }
        let ledger = author.join("package.proof");
        let expected = fs::read(&ledger).unwrap();
        assert_eq!(proof_claim_count(&expected), count);
        fs::remove_file(&ledger).unwrap();
        for writer in tools {
            succeed(command(writer, &author, &["proof", "update"]));
            assert_eq!(fs::read(&ledger).unwrap(), expected);
            for reader in tools {
                succeed(command(reader, &author, &["check", "--replay-only"]));
            }
            fs::remove_file(&ledger).unwrap();
        }
        fs::write(&ledger, &expected).unwrap();
        if provider == "hash" {
            let source = author.join(member);
            let original = fs::read_to_string(&source).unwrap();
            let (head, put) = original.split_once("    function put<").unwrap();
            for (old, altered) in [
                (
                    "if current.len == current.capacity",
                    "if current.len != current.capacity",
                ),
                (
                    "Error(failure) => { return Error(failure) }",
                    "Error(failure) => { return Error(ScalarFailure { original: current, buckets: buckets, reason: SizeOverflow }) }",
                ),
            ] {
                assert_eq!(put.matches(old).count(), 1);
                fs::write(
                    &source,
                    format!("{head}    function put<{}", put.replace(old, altered)),
                )
                .unwrap();
                for writer in tools {
                    assert_rejected(&command(writer, &author, &["proof", "update"]), &["put"]);
                    assert_eq!(fs::read(&ledger).unwrap(), expected);
                }
            }
            fs::write(&source, original).unwrap();
        }
        fs::write(
            client.join("package.truss"),
            format!(
                r#"package "test/scalar-map-boundaries" {{
    requires ScalarMap from "truss/collections/scalar-map" version "1.0.0"
    bind ScalarMap to provider "{coordinate}" version "1.0.0"
}}
"#
            ),
        )
        .unwrap();
        fs::write(client.join("main.truss"), r#"function exercise<Key: Integer>(key: Key, absent: Key) -> UInt8 imports M = ScalarMap effects { host_io } {
    let initial = match M.empty<Key, UInt64>() {
        Success(table) => table, Error(_) => { return 1 },
    }
    let first = match M.put<Key, UInt64>(initial.rows, initial.buckets, key, 18446744073709551615, 1) {
        Success(updated) => updated,
        Error(failed) => { release_storage(failed.original); release_storage(failed.buckets); return 2 },
    }
    if first.replaced or first.index != 0 {
        release_storage(first.rows); release_storage(first.buckets); return 3
    }
    let replaced = match M.put<Key, UInt64>(first.rows, first.buckets, key, 17, 1) {
        Success(updated) => updated,
        Error(failed) => { release_storage(failed.original); release_storage(failed.buckets); return 4 },
    }
    if replaced.replaced == false or replaced.index != 0 {
        release_storage(replaced.rows); release_storage(replaced.buckets); return 5
    }
    let refused = match M.put<Key, UInt64>(replaced.rows, replaced.buckets, absent, 3, 1) {
        Error(failed) => failed,
        Success(updated) => { release_storage(updated.rows); release_storage(updated.buckets); return 6 },
    }
    let rows = refused.original
    let slots = refused.buckets
    let value = match M.lookup<Key, UInt64>(&rows, &slots, key) {
        Some(found) => found.value, None => 0,
    }
    let missing = match M.lookup<Key, UInt64>(&rows, &slots, absent) {
        Some(_) => false, None => true,
    }
    M.close<Key, UInt64>(M.ScalarTable { rows: rows, buckets: slots })
    if value == 17 and missing { 0 } else { 7 }
}
function main() -> UInt8 effects { host_io } {
    if exercise<Int64>(-9223372036854775808, -1) != 0 { return 1 }
    if exercise<Int64>(-1, 0) != 0 { return 2 }
    if exercise<Int64>(0, 9223372036854775807) != 0 { return 3 }
    if exercise<Int64>(9223372036854775807, -9223372036854775808) != 0 { return 4 }
    if exercise<UInt64>(18446744073709551615, 0) != 0 { return 5 }
    0
}
"#).unwrap();
        succeed(command(tools[0], &client, &["lock"]));
        for reader in tools {
            succeed(command(reader, &client, &["run"]));
        }
        let mut corrupt = expected;
        *corrupt.last_mut().unwrap() ^= 1;
        fs::write(&ledger, corrupt).unwrap();
        for reader in tools {
            assert_rejected(&command(reader, &client, &["check"]), &["package.proof"]);
        }
    }
}

#[test]
fn both_compilers_replay_typed_scalar_storage_initialization() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("owner");
    let contract = owner.join("packages/example/word-storage/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-word-storage\" { requires WordStorage from \"example/word-storage\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/word-storage\" {}\n",
    )
    .unwrap();
    let declaration = r#"contract WordStorage {
    function append_zero(input: Storage<UInt64>) -> Storage<UInt64>
        requires input.len < input.capacity
        ensures result.len == old(input.len) + 1 and result.capacity == old(input.capacity)
            and same_elements_range(result, old(input), 0, old(input.len))
            and result[old(input.len)] == 0
        terminates
}
"#;
    let original = r#"implementation HashWordCounts of WordStorage {
    function append_zero(input: Storage<UInt64>) -> Storage<UInt64> {
        let mutable slots = input
        let stored = initialize_next(slots, UInt64(0))
        proof { assert stored }
        slots
    }
}
"#;
    let source = owner.join("inline_storage.truss");
    let proof = owner.join("package.proof");
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for width in ["UInt64", "UInt16"] {
        fs::write(
            contract.join("word_storage.truss"),
            declaration.replace("UInt64", width),
        )
        .unwrap();
        fs::write(&source, original.replace("UInt64", width)).unwrap();
        succeed(command(bootstrap, &contract, &["lock"]));
        succeed(command(bootstrap, &contract, &["proof", "update"]));

        let mut accepted = Vec::new();
        for writer in compilers {
            succeed(command(writer, &owner, &["lock"]));
            succeed(command(writer, &owner, &["proof", "update"]));
            let evidence = fs::read(&proof).unwrap();
            assert_eq!(proof_claim_count(&evidence), 1);
            if !accepted.is_empty() {
                assert_eq!(evidence, accepted);
            }
            accepted = evidence;
            for reader in compilers {
                succeed(command(reader, &owner, &["check", "--replay-only"]));
            }
            fs::remove_file(&proof).unwrap();
        }
        fs::write(&proof, &accepted).unwrap();
        let changed = original
            .replace("UInt64(0)", &format!("{width}(1)"))
            .replace("UInt64", width);
        fs::write(&source, changed).unwrap();
        for writer in compilers {
            assert_rejected(
                &command(writer, &owner, &["proof", "update"]),
                &["append_zero"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
        fs::remove_file(&proof).unwrap();
    }
}

#[test]
fn both_compilers_replay_allocated_record_storage_fill() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let client = fixture.0.join("record-fill-client");
    let registry = client.join("packages/test");
    let author = registry.join("record-allocation-inline/1.0.0");
    let interface = author.join("packages/test/record-allocation/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/record-allocation\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"record Bucket { head: UInt64, next: UInt64 }
contract Reserve {
    function reserve(capacity: UInt64) -> Result<Storage<Bucket>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(owner) => owner.len == capacity and owner.capacity == capacity
                and forall(bucket, owner.len, owner[bucket].head <= 0)
                and forall(bucket, owner.len, owner[bucket].next <= 0),
            Error(_) => true,
        }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/record-allocation-inline" {
    requires Reserve from "test/record-allocation" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineReserve of Reserve {
    private function reserve_buckets(capacity: UInt64) -> Result<Storage<Bucket>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(owner) => owner.len == capacity and owner.capacity == capacity
                and forall(bucket, owner.len, owner[bucket].head <= 0)
                and forall(bucket, owner.len, owner[bucket].next <= 0),
            Error(_) => true,
        }
    {
        let mutable slots = try allocate<Bucket>(capacity)
        let zero = Bucket { head: 0, next: 0 }
        while slots.len < capacity
            invariant slots.len <= capacity and slots.capacity == capacity
            invariant forall(bucket, slots.len, slots[bucket].head <= 0)
            invariant forall(bucket, slots.len, slots[bucket].next <= 0)
            decreases capacity - slots.len
        {
            let added = initialize_next(slots, zero)
            proof { assert added }
        }
        Success(slots)
    }

    function reserve(capacity: UInt64) -> Result<Storage<Bucket>, AllocationError> {
        reserve_buckets(capacity)
    }
}
"#;
    let source = author.join("reserve.truss");
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));

    let proof = author.join("package.proof");
    succeed(command(compilers[0], &author, &["proof", "update"]));
    let expected = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&expected), 2);
    succeed(command(compilers[1], &author, &["check", "--replay-only"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(command(compilers[0], &author, &["check", "--replay-only"]));

    for (before, after) in [
        ("head: 0, next: 0", "head: 1, next: 0"),
        ("head: 0, next: 0", "head: 0, next: 1"),
        ("slots.len < capacity", "slots.len <= capacity"),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &["reserve_buckets"],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, implementation).unwrap();

    let installed = registry.join("record-allocation/1.0.0");
    fs::create_dir_all(&installed).unwrap();
    for file in [
        "contract.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), installed.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/record-allocation-client" {
    requires Reserve from "test/record-allocation" version "1.0.0"
    bind Reserve to provider "test/record-allocation-inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function exercise(capacity: UInt64) -> UInt8 imports R = Reserve effects { host_io } {
    match R.reserve(capacity) {
        Success(owner) => {
            defer release_storage(owner)
            if owner.len != capacity or owner.capacity != capacity { return 1 }
            let mutable index: UInt64 = 0
            while index < owner.len {
                if owner[index].head != 0 or owner[index].next != 0 { return 2 }
                index = index + 1
            }
            0
        },
        Error(reason) => if capacity == 18446744073709551615 and reason == AllocationError.SizeOverflow { 0 } else { 3 },
    }
}

function main() -> UInt8 effects { host_io } {
    if exercise(0) != 0 or exercise(3) != 0 { return 1 }
    exercise(18446744073709551615)
}
"#).unwrap();
    succeed(command(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_allocated_record_replacement() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("record-replacement");
    let interface = author.join("packages/test/record-replacement/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/record-replacement\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"enum Replacement { Replaced(Owner), Retained(Owner) }

contract RecordReplacement {
    opaque resource type Owner
    model predicate starts_with(owner: &Owner, value: UInt64) { abstract }
    model predicate same_owner(next: &Owner, before: &Owner) { abstract }

    function replace(input: Owner, capacity: UInt64, value: UInt64) -> Replacement effects { host_io }
        ensures match result {
            Replaced(next) => starts_with(next, value),
            Retained(original) => same_owner(original, old(input)),
        }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/record-replacement-inline" {
    requires RecordReplacement from "test/record-replacement" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineRecordReplacement of RecordReplacement {
    private record Cell { tag: UInt64, value: UInt64 }
    representation Owner { cells: Storage<Cell> }

    model predicate starts_with(owner: &Owner, value: UInt64) {
        owner.cells.len > 0 and owner.cells[0].value == value
    }

    model predicate same_owner(next: &Owner, before: &Owner) {
        same_allocation(next.cells, before.cells) and same_elements(next.cells, before.cells)
            and next.cells.capacity == before.cells.capacity
    }

    private function fill(capacity: UInt64, value: UInt64) -> Result<Storage<Cell>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(cells) => cells.len > 0 and cells[0].value == value,
            Error(_) => true,
        }
    {
        if capacity == 0 { return Error(SizeOverflow) }
        let mutable cells = try allocate<Cell>(capacity)
        while cells.len < capacity
            invariant cells.len <= capacity and cells.capacity == capacity
            invariant if cells.len > 0 { cells[0].value == value } else { true }
            decreases capacity - cells.len
        {
            let added = initialize_next(cells, Cell { tag: 0, value: value })
            proof { assert added }
        }
        Success(cells)
    }

    function replace(input: Owner, capacity: UInt64, value: UInt64) -> Replacement {
        let original = input.cells
        match fill(capacity, value) {
            Success(cells) => {
                release_storage(original);
                Replaced(Owner { cells: cells })
            },
            Error(_) => Retained(Owner { cells: original }),
        }
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    succeed(command(compilers[0], &author, &["proof", "update"]));
    let proof = author.join("package.proof");
    let expected = fs::read(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(command(compilers[0], &author, &["proof", "check"]));

    let stored = "Cell { tag: 0, value: value }";
    assert_eq!(implementation.matches(stored).count(), 1);
    fs::write(
        &source,
        implementation.replace(stored, "Cell { tag: value, value: 0 }"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(&command(compiler, &author, &["proof", "update"]), &["fill"]);
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_checked_packed_owners() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let author = fixture.0.join("packed-owners");
    let interface = author.join("packages/test/owner-pack/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/owner-pack\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"record Row { count: UInt64 }
record Table { rows: Storage<Row>, data: Storage<UInt8>, buckets: Storage<UInt64> }
record Failure { original: Table, reason: AllocationError }
contract Pack {
    function wrap(table: Table, reason: AllocationError) -> Result<Table, Failure>
        requires table.rows.len <= table.data.len
        ensures match result {
            Success(_) => false,
            Error(failure) => same_elements(failure.original.rows, old(table.rows))
                and same_elements(failure.original.data, old(table.data))
                and same_elements(failure.original.buckets, old(table.buckets)),
        }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/inline-owner-pack" {
    requires Pack from "test/owner-pack" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlinePack of Pack {
    private function failed(table: Table, reason: AllocationError) -> Result<Table, Failure>
        requires table.rows.len <= table.data.len
        ensures match result {
            Success(_) => false,
            Error(failure) => same_elements(failure.original.rows, old(table.rows))
                and same_elements(failure.original.data, old(table.data))
                and same_elements(failure.original.buckets, old(table.buckets)),
        }
    {
        Error(Failure { original: table, reason: reason })
    }

    function wrap(table: Table, reason: AllocationError) -> Result<Table, Failure> {
        failed(table, reason)
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));
    succeed(command(compilers[0], &author, &["proof", "update"]));
    let proof = author.join("package.proof");
    let expected = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&expected), 2);
    succeed(command(compilers[1], &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(command(compilers[0], &author, &["proof", "check"]));

    let strengthened = implementation.replacen(
        "requires table.rows.len <= table.data.len",
        "requires table.rows.len < table.data.len",
        1,
    );
    fs::write(&source, strengthened).unwrap();
    for compiler in compilers {
        let rejected = command(compiler, &author, &["proof", "update"]);
        assert!(!rejected.status.success());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("wrap"));
        assert_eq!(fs::read(&proof).unwrap(), expected);
    }
}

#[test]
fn both_compilers_replay_checked_word_owner_replacement() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()];
    let client = fixture.0.join("word-reservation-client");
    let registry = client.join("packages/test");
    let author = registry.join("inline-word-reservation/1.0.0");
    let interface = author.join("packages/test/word-reservation/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::write(
        interface.join("package.truss"),
        "package \"test/word-reservation\" {}\n",
    )
    .unwrap();
    fs::write(
        interface.join("contract.truss"),
        r#"record Failure { original: Storage<UInt64>, reason: AllocationError }
contract Reserve {
    function reserve(input: Storage<UInt64>, requested: UInt64) -> Result<Storage<UInt64>, Failure>
        effects { host_io }
        ensures match result {
            Success(_) => true,
            Error(failure) => same_elements(failure.original, old(input))
                and same_allocation(failure.original, old(input)),
        }
}
"#,
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "test/inline-word-reservation" {
    requires Reserve from "test/word-reservation" version "1.0.0"
}
"#,
    )
    .unwrap();
    let implementation = r#"implementation InlineReserve of Reserve {
    private function replace_checked(input: Storage<UInt64>, requested: UInt64) -> Result<Storage<UInt64>, Failure>
        effects { host_io }
        ensures match result {
            Success(_) => true,
            Error(failure) => same_elements(failure.original, old(input))
                and same_allocation(failure.original, old(input)),
        }
    {
        if requested <= input.capacity { return Success(input) }
        match allocate<UInt64>(requested) {
            Success(fresh) => { release_storage(input); Success(fresh) },
            Error(reason) => Error(Failure { original: input, reason: reason }),
        }
    }

    function reserve(input: Storage<UInt64>, requested: UInt64) -> Result<Storage<UInt64>, Failure> {
        replace_checked(input, requested)
    }
}
"#;
    let source = author.join("provider.truss");
    fs::write(&source, implementation).unwrap();
    let command = |compiler: &Path, dir: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(dir)
                .args(args),
        )
    };
    succeed(command(compilers[0], &interface, &["lock"]));
    succeed(command(compilers[0], &interface, &["proof", "update"]));
    succeed(command(compilers[0], &author, &["lock"]));

    let proof = author.join("package.proof");
    succeed(command(compilers[0], &author, &["proof", "update"]));
    let expected = fs::read(&proof).unwrap();
    assert_eq!(proof_claim_count(&expected), 2);
    succeed(command(compilers[1], &author, &["check", "--replay-only"]));
    fs::remove_file(&proof).unwrap();
    succeed(command(compilers[1], &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), expected);
    succeed(command(compilers[0], &author, &["check", "--replay-only"]));

    for (before, after, routine) in [
        (
            "release_storage(input); Success(fresh)",
            "release_storage(input); Error(Failure { original: fresh, reason: SizeOverflow })",
            "replace_checked",
        ),
        (
            "same_elements(failure.original, old(input))",
            "true",
            "reserve",
        ),
    ] {
        assert_eq!(implementation.matches(before).count(), 1);
        fs::write(&source, implementation.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &author, &["proof", "update"]),
                &[routine],
            );
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, implementation).unwrap();

    let installed = registry.join("word-reservation/1.0.0");
    fs::create_dir_all(&installed).unwrap();
    for file in [
        "contract.truss",
        "package.truss",
        "package.lock",
        "package.proof",
    ] {
        fs::copy(interface.join(file), installed.join(file)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "test/word-reservation-client" {
    requires Reserve from "test/word-reservation" version "1.0.0"
    bind Reserve to provider "test/inline-word-reservation" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function exercise(requested: UInt64) -> UInt8 imports R = Reserve effects { host_io } {
    let mutable input = match allocate<UInt64>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    if initialize_next(input, UInt64(71)) == false { release_storage(input); return 2 }
    match R.reserve(input, requested) {
        Success(owner) => {
            defer release_storage(owner)
            if requested == 1 {
                if owner.len == 1 and owner[0] == 71 { 0 } else { 3 }
            } else if requested == 4 and owner.len == 0 and owner.capacity == 4 { 0 } else { 4 }
        },
        Error(failure) => {
            let original = failure.original
            defer release_storage(original)
            if requested == 18446744073709551615 and original.len == 1 and original[0] == 71
                and failure.reason == AllocationError.SizeOverflow { 0 } else { 5 }
        },
    }
}

function main() -> UInt8 effects { host_io } {
    if exercise(1) != 0 or exercise(4) != 0 { return 1 }
    exercise(18446744073709551615)
}
"#,
    )
    .unwrap();
    succeed(command(compilers[0], &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_allocated_scalar_storage_fill() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-word-storage/1.0.0");
    let contract = owner.join("packages/example/word-storage/1.0.0");
    let client_contract = client.join("packages/example/word-storage/1.0.0");
    for directory in [&contract, &client_contract] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-storage\" {}\n",
        )
        .unwrap();
        fs::write(
            directory.join("word_storage.truss"),
            r#"contract WordStorage {
    function zeros(count: UInt64) -> Result<Storage<UInt64>, AllocationError> effects { host_io }
        ensures match result {
            Success(owner) => owner.len == count and forall(slot, owner.len, owner[slot] <= 0),
            Error(_) => true,
        }
}
"#,
        )
        .unwrap();
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-word-storage\" { requires WordStorage from \"example/word-storage\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/word-storage-client" {
    requires WordStorage from "example/word-storage" version "1.0.0"
    bind WordStorage to provider "example/inline-word-storage" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordStorage effects { host_io } {
    match W.zeros(0) {
        Success(owner) => {
            defer release_storage(owner)
            if owner.len != 0 { return 1 }
        },
        Error(_) => { return 2 },
    }
    match W.zeros(3) {
        Success(owner) => {
            defer release_storage(owner)
            if owner.len != 3 { return 3 }
            if owner[0] != 0 or owner[1] != 0 or owner[2] != 0 { return 4 }
        },
        Error(_) => { return 5 },
    }
    match W.zeros(UInt64(18446744073709551615)) {
        Success(owner) => { release_storage(owner); 6 },
        Error(reason) => if reason == AllocationError.SizeOverflow { 0 } else { 7 },
    }
}
"#,
    )
    .unwrap();
    let provider = r#"implementation HashWordCounts of WordStorage {
    private function append_zero(input: Storage<UInt64>) -> Storage<UInt64>
        requires input.len < input.capacity
        ensures result.len == old(input.len) + 1 and result.capacity == old(input.capacity)
            and same_elements_range(result, old(input), 0, old(input.len))
            and result[old(input.len)] == 0
        terminates
    {
        let mutable slots = input
        let stored = initialize_next(slots, UInt64(0))
        proof { assert stored }
        slots
    }

    function zeros(count: UInt64) -> Result<Storage<UInt64>, AllocationError>
    {
        let mutable slots = try allocate<UInt64>(count)
        while slots.len < count
            invariant slots.capacity == count and slots.len <= count
            invariant forall(slot, slots.len, slots[slot] <= 0)
            decreases count - slots.len
        {
            slots = append_zero(slots)
        }
        Success(slots)
    }

}
"#;
    let source = owner.join("inline_storage.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, provider).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&contract, &client_contract] {
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }

    let mut expected = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        if !expected.is_empty() {
            assert_eq!(evidence, expected);
        }
        expected = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &expected).unwrap();
    for (before, after, rejected) in [
        ("UInt64(0)", "UInt64(1)", "append_zero"),
        ("slots.len < count", "slots.len <= count", "zeros"),
    ] {
        assert_eq!(provider.matches(before).count(), 1);
        fs::write(&source, provider.replace(before, after)).unwrap();
        for writer in compilers {
            assert_rejected(&command(writer, &owner, &["proof", "update"]), &[rejected]);
            assert_eq!(fs::read(&proof).unwrap(), expected);
        }
    }
    fs::write(&source, provider).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["check", "--replay-only"]));
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_immutable_scalar_snapshot_prefix() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-index/1.0.0");
    let contract = owner.join("packages/example/word-index/1.0.0");
    let client_contract = client.join("packages/example/word-index/1.0.0");
    for directory in [&contract, &client_contract] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-index\" {}\n",
        )
        .unwrap();
        fs::write(
            directory.join("word_counts.truss"),
            r#"contract WordCounts {
    function first_empty_segment(slots: &Slice<UInt64>, start: UInt64, extent: UInt64)
        -> Option<UInt64> effects { read(slots) }
        requires to_natural(start) + extent <= slots.len
        ensures match result {
            Some(found) => if found < extent {
                slots[start + found] == 0 and forall(i, found, slots[start + i] > 0)
                and snapshot(slots)[start + found] == 0
                and forall(i, found, snapshot(slots)[start + i] > 0)
            } else { false },
            None => forall(i, extent, slots[start + i] > 0)
                and forall(i, extent, snapshot(slots)[start + i] > 0),
        }
        terminates
}
"#,
        )
        .unwrap();
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-index\" { requires WordCounts from \"example/word-index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/index-client" {
    requires WordCounts from "example/word-index" version "1.0.0"
    bind WordCounts to provider "example/inline-index" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordCounts {
    let cells: [UInt64; 6] = [91, 21, 73, 0, 6, 7]
    match W.first_empty_segment(&cells, 1, 4) {
        Some(index) => { if index != 2 { return 1 } },
        None => { return 2 },
    };
    match W.first_empty_segment(&cells, 0, 3) { Some(_) => { return 3 }, None => () };
    match W.first_empty_segment(&cells, 6, 0) { Some(_) => 4, None => 0 }
}
"#,
    )
    .unwrap();
    let original = r#"implementation HashWordCounts of WordCounts {
    function first_empty_segment(slots: &Slice<UInt64>, start: UInt64, extent: UInt64)
        -> Option<UInt64>
    {
        let mutable seen: UInt64 = 0
        while seen < extent
            invariant seen <= extent
            invariant forall(i, seen, slots[start + i] > 0)
            invariant forall(i, seen, snapshot(slots)[start + i] > 0)
            decreases extent - seen
        {
            let cell = slots[start + seen]
            proof { assert snapshot(slots)[start + seen] == cell }
            if cell == 0 { return Some(seen) }
            let next = seen + 1
            proof {
                assert prove_forall(i, next, snapshot(slots)[start + i] > 0,
                    if i < seen {
                        instantiate(j, seen, snapshot(slots)[start + j] > 0, i)
                    } else {
                        i == seen and snapshot(slots)[start + i] == cell
                    })
            }
            seen = next
        }
        None
    }
}
"#;
    let source = owner.join("hash_word_counts.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, original).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&contract, &client_contract] {
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }

    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 1);
        assert!(proof_witness_count(&evidence) > 0);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (before, after) in [
        ("i == seen and snapshot", "i == seen + 1 and snapshot"),
        ("start + j] > 0, i)", "start + j] > 0, i + 1)"),
    ] {
        assert_eq!(original.matches(before).count(), 1);
        fs::write(&source, original.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &owner, &["proof", "update"]),
                &["first_empty_segment"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    fs::write(&source, original).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_guarded_immutable_word_models() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-index/1.0.0");
    let contract = owner.join("packages/example/word-index/1.0.0");
    let client_contract = client.join("packages/example/word-index/1.0.0");
    for directory in [&contract, &client_contract] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-index\" {}\n",
        )
        .unwrap();
        fs::write(
            directory.join("word_counts.truss"),
            r#"record Vacancy { home: UInt64, distance: UInt64, at: UInt64 }

contract WordCounts {
    model predicate bucket_occupied(buckets: Seq<UInt64>, home: UInt64, distance: UInt64) {
        if distance < buckets.len - home { buckets[home + distance] > 0 }
        else { buckets[distance - (buckets.len - home)] > 0 }
    }

    model predicate bucket_vacant(buckets: Seq<UInt64>, home: UInt64, distance: UInt64) {
        if distance < buckets.len - home { buckets[home + distance] == 0 }
        else { buckets[distance - (buckets.len - home)] == 0 }
    }

    model lemma occupied_suffix(buckets: Seq<UInt64>, home: UInt64, distance: UInt64) {
        requires home < buckets.len and distance <= buckets.len - home
        requires forall(i, distance, buckets[home + i] > 0)
        ensures forall(i, distance, bucket_occupied(buckets, home, i))
        proof {
            assert prove_forall(i, distance, bucket_occupied(buckets, home, i),
                instantiate(j, distance, buckets[home + j] > 0, i))
        }
    }

    model lemma occupied_wrap(buckets: Seq<UInt64>, home: UInt64, head: UInt64, distance: UInt64) {
        requires home < buckets.len and head <= home and distance == buckets.len - home + head
        requires forall(i, buckets.len - home, buckets[home + i] > 0)
        requires forall(i, head, buckets[i] > 0)
        ensures forall(i, distance, bucket_occupied(buckets, home, i))
        proof {
            assert prove_forall(i, distance, bucket_occupied(buckets, home, i),
                if i < buckets.len - home {
                    instantiate(j, buckets.len - home, buckets[home + j] > 0, i)
                } else {
                    instantiate(j, head, buckets[j] > 0, i - (buckets.len - home))
                })
        }
    }

    function first_vacancy(slots: &Slice<UInt64>, home: UInt64) -> Option<Vacancy>
        effects { read(slots) }
        requires home < slots.len
        ensures match result {
            Some(found) => if found.at < slots.len and found.distance < slots.len {
                found.home == home and slots[found.at] == 0 and snapshot(slots)[found.at] == 0
                    and (if found.distance < slots.len - home {
                        found.at == home + found.distance
                    } else { found.at == found.distance - (slots.len - home) })
                    and bucket_vacant(snapshot(slots), home, found.distance)
                    and forall(k, found.distance, bucket_occupied(snapshot(slots), home, k))
                    and if home <= found.at {
                        forall(prior, found.at - home, slots[home + prior] > 0)
                    } else {
                        forall(prior, slots.len - home, slots[home + prior] > 0)
                            and forall(prior, found.at, slots[prior] > 0)
                    }
            } else { false },
            None => true,
        }
        terminates
}
"#,
        )
        .unwrap();
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-index\" { requires WordCounts from \"example/word-index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/index-client" {
    requires WordCounts from "example/word-index" version "1.0.0"
    bind WordCounts to provider "example/inline-index" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordCounts {
    let wrap: [UInt64; 4] = [7, 0, 9, 4]
    match W.first_vacancy(&wrap, 2) {
        Some(found) => {
            if found.home != 2 or found.distance != 3 or found.at != 1 { return 1 }
        },
        None => { return 2 },
    };
    let direct: [UInt64; 4] = [7, 4, 0, 9]
    match W.first_vacancy(&direct, 1) {
        Some(found) => {
            if found.home != 1 or found.distance != 1 or found.at != 2 { return 3 }
        },
        None => { return 4 },
    };
    let full: [UInt64; 4] = [7, 4, 7, 9]
    match W.first_vacancy(&full, 0) { Some(_) => 5, None => 0 }
}
"#,
    )
    .unwrap();
    let provider = r#"implementation HashWordCounts of WordCounts {
    function first_vacancy(slots: &Slice<UInt64>, home: UInt64) -> Option<Vacancy>
    {
        let tail = slots.len - home
        match first_empty_segment(slots, home, tail) {
            Some(visited) => {
                let at = home + visited
                proof {
                    apply occupied_suffix(snapshot(slots), home, visited)
                    assert snapshot(slots)[at] == 0
                    assert bucket_vacant(snapshot(slots), home, visited)
                }
                return Some(Vacancy { home: home, distance: visited, at: at })
            },
            None => (),
        };
        proof { assert forall(prior, tail, slots[home + prior] > 0) }
        let zero: UInt64 = 0
        let at = match first_empty_segment(slots, zero, home) {
            Some(position) => position,
            None => { return None },
        }
        let distance = tail + at
        proof {
            assert snapshot(slots)[at] == 0
            assert forall(prior, at, slots[prior] > 0)
            assert prove_forall(k, at, snapshot(slots)[k] > 0,
                instantiate(j, at, snapshot(slots)[zero + j] > 0, k))
            apply occupied_wrap(snapshot(slots), home, at, distance)
            assert bucket_vacant(snapshot(slots), home, distance)
        }
        Some(Vacancy { home: home, distance: distance, at: at })
    }


    private function first_empty_segment(slots: &Slice<UInt64>, start: UInt64, extent: UInt64)
        -> Option<UInt64> effects { read(slots) }
        requires to_natural(start) + extent <= slots.len
        ensures match result {
            Some(found) => if found < extent {
                slots[start + found] == 0 and forall(i, found, slots[start + i] > 0)
                and snapshot(slots)[start + found] == 0
                and forall(i, found, snapshot(slots)[start + i] > 0)
            } else { false },
            None => forall(i, extent, slots[start + i] > 0)
                and forall(i, extent, snapshot(slots)[start + i] > 0),
        }
        terminates
    {
        let mutable seen: UInt64 = 0
        while seen < extent
            invariant seen <= extent
            invariant forall(i, seen, slots[start + i] > 0)
            invariant forall(i, seen, snapshot(slots)[start + i] > 0)
            decreases extent - seen
        {
            let cell = slots[start + seen]
            proof { assert snapshot(slots)[start + seen] == cell }
            if cell == 0 { return Some(seen) }
            let next = seen + 1
            proof {
                assert prove_forall(i, next, snapshot(slots)[start + i] > 0,
                    if i < seen {
                        instantiate(j, seen, snapshot(slots)[start + j] > 0, i)
                    } else {
                        i == seen and snapshot(slots)[start + i] == cell
                    })
            }
            seen = next
        }
        None
    }

}
"#;
    let source = owner.join("hash_word_counts.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, provider).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&contract, &client_contract] {
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }

    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        assert!(proof_witness_count(&evidence) > 0);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (before, after) in [
        (
            "distance: distance, at: at",
            "distance: distance, at: distance",
        ),
        (
            "apply occupied_wrap(snapshot(slots), home, at, distance)",
            "apply occupied_wrap(snapshot(slots), home, at, tail)",
        ),
    ] {
        assert_eq!(provider.matches(before).count(), 1);
        fs::write(&source, provider.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &owner, &["proof", "update"]),
                &["first_vacancy"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    fs::write(&source, provider).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_versioned_scalar_point_store() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-index/1.0.0");
    let contract = owner.join("packages/example/word-index/1.0.0");
    let client_contract = client.join("packages/example/word-index/1.0.0");
    for directory in [&contract, &client_contract] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-index\" {}\n",
        )
        .unwrap();
        fs::write(directory.join("word_counts.truss"), r#"contract WordCounts {
    model predicate bucket_equals(buckets: Seq<UInt64>, home: UInt64, distance: UInt64, marker: UInt64) {
        if distance < buckets.len - home { buckets[home + distance] == marker }
        else { buckets[distance - (buckets.len - home)] == marker }
    }

    model predicate bucket_occupied(buckets: Seq<UInt64>, home: UInt64, distance: UInt64) {
        if distance < buckets.len - home { buckets[home + distance] > 0 }
        else { buckets[distance - (buckets.len - home)] > 0 }
    }

    model predicate bucket_vacant(buckets: Seq<UInt64>, home: UInt64, distance: UInt64) {
        if distance < buckets.len - home { buckets[home + distance] == 0 }
        else { buckets[distance - (buckets.len - home)] == 0 }
    }

    model predicate marker_reached(buckets: Seq<UInt64>, home: UInt64, distance: UInt64, marker: UInt64) {
        bucket_equals(buckets, home, distance, marker)
            and forall(prior, distance, bucket_occupied(buckets, home, prior))
    }

    model predicate occupied_cells_unchanged(before: Seq<UInt64>, after: Seq<UInt64>) {
        forall(i, before.len, if before[i] > 0 { after[i] == before[i] } else { true })
    }

    model lemma fill_first_vacancy(before: Seq<UInt64>, after: Seq<UInt64>, home: UInt64,
                                  distance: UInt64, at: UInt64, marker: UInt64) {
        requires home < before.len and distance < before.len and marker > 0
        requires if distance < before.len - home { at == home + distance }
            else { at == distance - (before.len - home) }
        requires bucket_vacant(before, home, distance)
        requires forall(prior, distance, bucket_occupied(before, home, prior))
        requires after.len == before.len and at < after.len and after[at] == marker
        requires forall(i, before.len, if i != at { after[i] == before[i] } else { true })
        ensures after.len == before.len
            and occupied_cells_unchanged(before, after)
            and marker_reached(after, home, distance, marker)
        proof {
            assert before[at] == 0
            assert prove_forall(i, before.len, if before[i] > 0 { after[i] == before[i] } else { true },
                if i == at { before[i] == before[at] and before[i] == 0 } else {
                    instantiate(slot, before.len, if slot != at { after[slot] == before[slot] } else { true }, i)
                })
            assert prove_forall(i, distance, bucket_occupied(after, home, i),
                if i < before.len - home {
                    instantiate(prior, distance, bucket_occupied(before, home, prior), i)
                    and instantiate(slot, before.len,
                        if before[slot] > 0 { after[slot] == before[slot] } else { true }, home + i)
                } else {
                    instantiate(prior, distance, bucket_occupied(before, home, prior), i)
                    and instantiate(slot, before.len,
                        if before[slot] > 0 { after[slot] == before[slot] } else { true },
                        i - (before.len - home))
                })
            assert if distance < after.len - home {
                home + distance == at and after[home + distance] == after[at]
            } else {
                distance - (after.len - home) == at and after[distance - (after.len - home)] == after[at]
            }
            assert bucket_equals(after, home, distance, marker)
        }
    }

    function advance_index(reference: &Slice<UInt64>, buckets: &mutable Slice<UInt64>, home: UInt64,
                                     distance: UInt64, at: UInt64, marker: UInt64) -> ()
        effects { read(reference), read(buckets), write(buckets) }
        requires reference.len != 0
        requires home < buckets.len and distance < buckets.len and at < buckets.len and marker > 0
        requires if distance < snapshot(buckets).len - home { at == home + distance }
            else { at == distance - (snapshot(buckets).len - home) }
        requires bucket_vacant(snapshot(buckets), home, distance)
        requires forall(k, distance, bucket_occupied(snapshot(buckets), home, k))
        ensures reference[0] == old(reference[0]) and snapshot(buckets)[at] == marker
            and same_elements_range(buckets, old(buckets), 0, at)
            and same_elements_range(buckets, old(buckets), to_natural(at) + 1, buckets.len - to_natural(at) - 1)
            and occupied_cells_unchanged(old(snapshot(buckets)), snapshot(buckets))
            and marker_reached(snapshot(buckets), home, distance, marker)
        terminates
}
"#).unwrap();
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-index\" { requires WordCounts from \"example/word-index\" version \"1.0.0\" }\n",
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/index-update-client" {
    requires WordCounts from "example/word-index" version "1.0.0"
    bind WordCounts to provider "example/inline-index" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordCounts {
    let reference: [UInt64; 1] = [79; 1]
    let mutable slots: [UInt64; 3] = [7, 0, 3]
    W.advance_index(&reference, &mutable slots, 1, 0, 1, 69)
    if reference[0] != 79 or slots[0] != 7 or slots[1] != 69 or slots[2] != 3 { return 1 }
    let mutable wrapped: [UInt64; 3] = [0, 5, 3]
    W.advance_index(&reference, &mutable wrapped, 2, 1, 0, 31)
    if reference[0] != 79 or wrapped[0] != 31 or wrapped[1] != 5 or wrapped[2] != 3 { 2 } else { 0 }
}
"#,
    )
    .unwrap();
    let provider = r#"implementation HashWordCounts of WordCounts {
    function advance_index(reference: &Slice<UInt64>, buckets: &mutable Slice<UInt64>, home: UInt64,
                           distance: UInt64, at: UInt64, marker: UInt64) -> () {
        publish_vacancy(buckets, home, distance, at, marker)
    }

    private function publish_vacancy(buckets: &mutable Slice<UInt64>, home: UInt64,
                                     distance: UInt64, at: UInt64, marker: UInt64) -> ()
        effects { read(buckets), write(buckets) }
        requires home < buckets.len and distance < buckets.len and at < buckets.len and marker > 0
        requires if distance < snapshot(buckets).len - home { at == home + distance }
            else { at == distance - (snapshot(buckets).len - home) }
        requires bucket_vacant(snapshot(buckets), home, distance)
        requires forall(k, distance, bucket_occupied(snapshot(buckets), home, k))
        ensures snapshot(buckets)[at] == marker
            and same_elements_range(buckets, old(buckets), 0, at)
            and same_elements_range(buckets, old(buckets), to_natural(at) + 1, buckets.len - to_natural(at) - 1)
            and occupied_cells_unchanged(old(snapshot(buckets)), snapshot(buckets))
            and marker_reached(snapshot(buckets), home, distance, marker)
        terminates

    {
        buckets[at] = marker
        proof {
            assert prove_forall(i, snapshot(buckets).len,
                if i != at { snapshot(buckets)[i] == old(snapshot(buckets))[i] } else { true },
                if i != at { snapshot(buckets)[i] == old(snapshot(buckets))[i] } else { true })
            apply fill_first_vacancy(old(snapshot(buckets)), snapshot(buckets), home, distance, at, marker)
        }
    }


}
"#;
    let source = owner.join("hash_word_counts.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, provider).unwrap();
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&contract, &client_contract] {
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }

    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        assert_eq!(proof_witness_count(&evidence), 6);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    for (before, after, count, operation) in [
        (
            "buckets[at] = marker",
            "buckets[home] = marker",
            1,
            "publish_vacancy",
        ),
        (
            "publish_vacancy(buckets, home, distance, at, marker)",
            "publish_vacancy(buckets, home, distance, home, marker)",
            1,
            "advance_index",
        ),
        (
            "if i != at { snapshot(buckets)[i]",
            "if i != home { snapshot(buckets)[i]",
            2,
            "publish_vacancy",
        ),
    ] {
        assert_eq!(provider.matches(before).count(), count);
        fs::write(&source, provider.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &owner, &["proof", "update"]),
                &[operation],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    fs::write(&source, provider).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        succeed(command(compiler, &client, &["run"]));
    }
}

#[test]
fn both_compilers_replay_checked_word_point_bound() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-word-bound/1.0.0");
    let selected = owner.join("packages/example/word-bound/1.0.0");
    let public = client.join("packages/example/word-bound/1.0.0");
    let contract = r#"contract WordBound {
    function replace(words: &mutable Slice<UInt16>, at: UInt64, value: UInt16, ceiling: UInt16) -> ()
        effects { read(words), write(words) }
        requires at < words.len and value <= ceiling
        requires forall(index, words.len, words[index] <= ceiling)
        ensures snapshot(words)[at] == value and forall(index, words.len, words[index] <= ceiling)
        terminates

    function replace_all(words: &mutable Slice<UInt16>, value: UInt16, ceiling: UInt16) -> ()
        effects { read(words), write(words) }
        requires value <= ceiling and forall(index, words.len, words[index] <= ceiling)
        ensures forall(index, words.len, words[index] <= ceiling)
        terminates
}
"#;
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&selected, &public] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-bound\" {}\n",
        )
        .unwrap();
        fs::write(directory.join("word_bound.truss"), contract).unwrap();
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-word-bound\" { requires WordBound from \"example/word-bound\" version \"1.0.0\" }\n",
    ).unwrap();
    fs::write(owner.join("inline_word_bound.truss"), r#"implementation InlineWordBound of WordBound {
    function replace(words: &mutable Slice<UInt16>, at: UInt64, value: UInt16, ceiling: UInt16) -> () {
        put_word(words, at, value)
    }

    private function put_word(words: &mutable Slice<UInt16>, at: UInt64, value: UInt16) -> ()
        effects { read(words), write(words) }
        requires at < words.len
        ensures snapshot(words)[at] == value
            and same_elements_range(words, old(words), 0, at)
            and same_elements_range(words, old(words), to_natural(at) + 1, words.len - to_natural(at) - 1)
        terminates
    {
        words[at] = value
    }

    function replace_all(words: &mutable Slice<UInt16>, value: UInt16, ceiling: UInt16) -> () {
        let mutable i: UInt64 = 0
        while i < words.len
            invariant i <= words.len
            invariant forall(index, words.len, words[index] <= ceiling)
            decreases words.len - i
        {
            replace(words, i, value, ceiling)
            i = i + 1
        }
    }
}
"#).unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports W = WordBound {
    let mutable words: [UInt16; 3] = [100, 200, 300]
    let mutable empty: [UInt16; 0] = [0; 0]
    W.replace_all(&mutable empty, 255, 300)
    W.replace_all(&mutable words, 255, 300)
    if words[0] != 255 or words[1] != 255 or words[2] != 255 { 1 } else { 0 }
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/bounded-point-native" {
    requires WordBound from "example/word-bound" version "1.0.0"
    bind WordBound to provider "example/inline-word-bound" version "1.0.0"
}
"#,
    )
    .unwrap();
    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 3);
        assert_eq!(proof_witness_count(&evidence), 0);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for reader in compilers {
        succeed(command(reader, &client, &["run"]));
    }

    let old = "requires forall(index, words.len, words[index] <= ceiling)";
    let weaker = "requires forall(index, words.len, words[index] <= to_natural(ceiling) + 1)";
    assert_eq!(contract.matches(old).count(), 1);
    fs::write(
        selected.join("word_bound.truss"),
        contract.replace(old, weaker),
    )
    .unwrap();
    succeed(command(bootstrap, &selected, &["proof", "update"]));
    succeed(command(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        assert_rejected(&command(writer, &owner, &["proof", "update"]), &["replace"]);
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
    let loop_bound = "ensures forall(index, words.len, words[index] <= ceiling)";
    let stale_bound = format!(
        "{loop_bound}\n            and same_elements_range(words, old(words), 0, words.len)"
    );
    assert_eq!(contract.matches(loop_bound).count(), 1);
    fs::write(
        selected.join("word_bound.truss"),
        contract.replace(loop_bound, &stale_bound),
    )
    .unwrap();
    succeed(command(bootstrap, &selected, &["proof", "update"]));
    succeed(command(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        assert_rejected(
            &command(writer, &owner, &["proof", "update"]),
            &["replace_all"],
        );
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_reject_strengthened_mutable_prefix() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let owner = fixture.0.join("word-prefix-strength");
    let selected = owner.join("packages/example/word-prefix-strength/1.0.0");
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    fs::create_dir_all(&selected).unwrap();
    fs::write(
        selected.join("package.truss"),
        "package \"example/word-prefix-strength\" {}\n",
    )
    .unwrap();
    let contract = r#"contract WordPrefixStrength {
    function bounded(words: &mutable Slice<UInt64>, limit: UInt64, count: UInt64) -> ()
        effects { read(words), write(words) }
        requires count <= words.len
        requires forall(index, words.len, words[index] <= limit)
        ensures forall(index, count, words[index] <= limit)
        terminates

    function equal(words: &mutable Slice<UInt64>, value: UInt64, count: UInt64) -> ()
        effects { read(words), write(words) }
        requires count <= words.len
        requires forall(index, words.len, words[index] == value)
        ensures forall(index, count, words[index] == value)
        terminates
}
"#;
    let selected_source = selected.join("word_prefix_strength.truss");
    fs::write(&selected_source, contract).unwrap();
    succeed(command(bootstrap, &selected, &["lock"]));
    succeed(command(bootstrap, &selected, &["proof", "update"]));
    fs::write(
        owner.join("package.truss"),
        r#"package "example/inline-word-prefix-strength" {
    requires WordPrefixStrength from "example/word-prefix-strength" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        owner.join("inline_word_prefix_strength.truss"),
        r#"implementation InlineWordPrefixStrength of WordPrefixStrength {
    function bounded(words: &mutable Slice<UInt64>, limit: UInt64, count: UInt64) -> () { () }
    function equal(words: &mutable Slice<UInt64>, value: UInt64, count: UInt64) -> () { () }
}
"#,
    )
    .unwrap();
    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 2);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    let bounded = "ensures forall(index, count, words[index] <= limit)";
    let strengthened = "ensures forall(index, count, words[index] == limit)";
    assert_eq!(contract.matches(bounded).count(), 1);
    fs::write(&selected_source, contract.replace(bounded, strengthened)).unwrap();
    succeed(command(bootstrap, &selected, &["proof", "update"]));
    succeed(command(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        assert_rejected(&command(writer, &owner, &["proof", "update"]), &["bounded"]);
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_replay_owned_word_loans() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-word-builder/1.0.0");
    let selected = owner.join("packages/example/word-builder/1.0.0");
    let public = client.join("packages/example/word-builder/1.0.0");
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    let contract = r#"contract WordBuilder {
    function build(count: UInt64) -> Result<Storage<UInt64>, AllocationError>
        effects { host_io }
        ensures match result {
            Success(owner) => owner.len == count and forall(index, owner.len, owner[index] <= 0),
            Error(_) => true,
        }
}
"#;
    for directory in [&selected, &public] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/word-builder\" {}\n",
        )
        .unwrap();
        fs::write(directory.join("word_builder.truss"), contract).unwrap();
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-word-builder\" { requires WordBuilder from \"example/word-builder\" version \"1.0.0\" }\n",
    ).unwrap();
    let source = owner.join("inline_word_builder.truss");
    let provider = r#"implementation InlineWordBuilder of WordBuilder {
    function build(count: UInt64) -> Result<Storage<UInt64>, AllocationError> {
        let mutable words = try zeros(count)
        if fill(&mutable words) == false {
            release_storage(words)
            return Error(SizeOverflow)
        }
        Success(words)
    }

    private function fill(words: &mutable Slice<UInt64>) -> Bool
        effects { read(words), write(words) }
        requires forall(index, words.len, words[index] <= 0)
        ensures if result { forall(index, words.len, words[index] <= 0) } else { true }
        terminates
    {
        if words.len == 0 { return false }
        let mutable at: UInt64 = 0
        while at < words.len
            invariant at <= words.len
            invariant forall(index, words.len, words[index] <= 0)
            decreases words.len - at
        {
            put(words, at)
            at = at + 1
        }
        true
    }

    private function put(words: &mutable Slice<UInt64>, at: UInt64) -> ()
        effects { read(words), write(words) }
        requires at < words.len
        requires forall(index, words.len, words[index] <= 0)
        ensures forall(index, words.len, words[index] <= 0)
        terminates
    {
        words[at] = 0
    }

    private function append_zero(input: Storage<UInt64>) -> Storage<UInt64>
        requires input.len < input.capacity
        ensures result.len == old(input.len) + 1 and result.capacity == old(input.capacity)
            and same_elements_range(result, old(input), 0, old(input.len))
            and result[old(input.len)] == 0
        terminates
    {
        let mutable slots = input
        let stored = initialize_next(slots, UInt64(0))
        proof { assert stored }
        slots
    }

    private function zeros(count: UInt64) -> Result<Storage<UInt64>, AllocationError> effects { host_io }
        ensures match result {
            Success(owner) => owner.len == count and forall(slot, owner.len, owner[slot] <= 0),
            Error(_) => true,
        }
    {
        let mutable slots = try allocate<UInt64>(count)
        while slots.len < count
            invariant slots.capacity == count and slots.len <= count
            invariant forall(slot, slots.len, slots[slot] <= 0)
            decreases count - slots.len
        {
            slots = append_zero(slots)
        }
        Success(slots)
    }

    private record ReservationFailure { original: Storage<UInt64>, reason: AllocationError }

    private function reserve(input: Storage<UInt64>, count: UInt64)
        -> Result<Storage<UInt64>, ReservationFailure> effects { host_io }
        ensures match result {
            Success(_) => true,
            Error(failure) => same_elements(failure.original, old(input))
                and same_allocation(failure.original, old(input)),
        }
    {
        if input.len >= count { return Success(input) }
        match build(count) {
            Success(owner) => { release_storage(input); Success(owner) },
            Error(reason) => Error(ReservationFailure { original: input, reason: reason }),
        }
    }
}
"#;
    fs::write(&source, provider).unwrap();
    fs::write(client.join("main.truss"), r#"function main() -> UInt8 imports W = WordBuilder effects { host_io } {
    let native = match W.build(3) {
        Success(words) => {
            let correct = if words.len == 3 { words[0] == 0 and words[1] == 0 and words[2] == 0 } else { false }
            release_storage(words)
            correct
        },
        Error(_) => false,
    }
    let empty = match W.build(0) {
        Success(words) => { release_storage(words); false },
        Error(reason) => reason == SizeOverflow,
    }
    if native and empty { 0 } else { 1 }
}
"#).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/word-loan-native" {
    requires WordBuilder from "example/word-builder" version "1.0.0"
    bind WordBuilder to provider "example/inline-word-builder" version "1.0.0"
}
"#,
    )
    .unwrap();
    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for author in compilers {
        succeed(command(author, &owner, &["lock"]));
        succeed(command(author, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 6);
        assert_eq!(proof_witness_count(&evidence), 0);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for reader in compilers {
        succeed(command(reader, &client, &["run"]));
    }

    let correct = "words[at] = 0";
    assert_eq!(provider.matches(correct).count(), 1);
    fs::write(&source, provider.replace(correct, "words[at] = 1")).unwrap();
    for author in compilers {
        assert_rejected(&command(author, &owner, &["proof", "update"]), &["put"]);
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }

    let original =
        "Error(reason) => Error(ReservationFailure { original: input, reason: reason }),";
    let replaced = r#"Error(reason) => match allocate<UInt64>(1) {
                Success(other) => { release_storage(input); Error(ReservationFailure { original: other, reason: reason }) },
                Error(_) => Error(ReservationFailure { original: input, reason: reason }),
            },"#;
    assert_eq!(provider.matches(original).count(), 1);
    fs::write(&source, provider.replace(original, replaced)).unwrap();
    for author in compilers {
        assert_rejected(&command(author, &owner, &["proof", "update"]), &["reserve"]);
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_replay_checked_variable_remainder() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let client = fixture.0.join("client");
    let owner = client.join("packages/example/inline-remainder/1.0.0");
    let selected = owner.join("packages/example/remainder/1.0.0");
    let public = client.join("packages/example/remainder/1.0.0");
    let contract = r#"contract Remainder {
    function mark(words: &mutable Slice<UInt64>, input: UInt64) -> UInt64
        effects { read(words), write(words) }
        requires words.len > 0
        ensures result < words.len and snapshot(words)[result] == 51
            and result == word_remainder<UInt64>(input, snapshot(words).len)
            and same_elements_range(words, old(words), 0, result)
            and same_elements_range(words, old(words), to_natural(result) + 1, words.len - to_natural(result) - 1)
        terminates
}
"#;
    let command = |tool: &Path, directory: &Path, args: &[&str]| {
        bounded_output(Command::new(tool).current_dir(directory).args(args))
    };
    for directory in [&selected, &public] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            "package \"example/remainder\" {}\n",
        )
        .unwrap();
        fs::write(directory.join("remainder.truss"), contract).unwrap();
        succeed(command(bootstrap, directory, &["lock"]));
        succeed(command(bootstrap, directory, &["proof", "update"]));
    }
    fs::write(
        owner.join("package.truss"),
        "package \"example/inline-remainder\" { requires Remainder from \"example/remainder\" version \"1.0.0\" }\n",
    ).unwrap();
    let source = owner.join("inline_remainder.truss");
    let provider = r#"implementation InlineRemainder of Remainder {
    function mark(words: &mutable Slice<UInt64>, input: UInt64) -> UInt64 {
        let at = input modulo words.len
        proof { assert at == word_remainder<UInt64>(input, snapshot(words).len) }
        words[at] = 51
        at
    }
}
"#;
    fs::write(&source, provider).unwrap();
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports R = Remainder {
    let mutable words: [UInt64; 3] = [4, 8, 15]
    let at = R.mark(&mutable words, 14)
    if at != 2 or words[0] != 4 or words[1] != 8 or words[2] != 51 { 1 } else { 0 }
}
"#,
    )
    .unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/remainder-native" {
    requires Remainder from "example/remainder" version "1.0.0"
    bind Remainder to provider "example/inline-remainder" version "1.0.0"
}
"#,
    )
    .unwrap();
    let proof = owner.join("package.proof");
    let mut accepted = Vec::new();
    for writer in compilers {
        succeed(command(writer, &owner, &["lock"]));
        succeed(command(writer, &owner, &["proof", "update"]));
        let evidence = fs::read(&proof).unwrap();
        assert_eq!(proof_claim_count(&evidence), 1);
        assert_eq!(proof_witness_count(&evidence), 0);
        if !accepted.is_empty() {
            assert_eq!(evidence, accepted);
        }
        accepted = evidence;
        for reader in compilers {
            succeed(command(reader, &owner, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &accepted).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for reader in compilers {
        succeed(command(reader, &client, &["run"]));
    }
    let observed = "assert at == word_remainder<UInt64>(input,";
    let unrelated = "assert at == word_remainder<UInt64>(0,";
    assert_eq!(provider.matches(observed).count(), 1);
    fs::write(&source, provider.replace(observed, unrelated)).unwrap();
    for writer in compilers {
        assert_rejected(&command(writer, &owner, &["proof", "update"]), &["mark"]);
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_preserve_affine_row_index_identity() {
    let fixture = Fixture::new();
    let package = fixture.0.join("affine-row-index");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let source = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function saved_compiler_main()",
        1,
    );
    fs::write(
        main,
        source + include_str!("../fixtures/affine-row-index.truss"),
    )
    .unwrap();
    let bootstrap_image = fixture.0.join("affine-row-index-bootstrap");
    fixture.bootstrap(&package, &bootstrap_image);
    succeed(bounded_output(&mut Command::new(bootstrap_image)));

    let self_hosted = fixture.stage_one();
    let self_hosted_image = fixture.0.join("affine-row-index-self-hosted");
    succeed(bounded_output(
        Command::new(self_hosted)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(["build", "--output"])
            .arg(&self_hosted_image),
    ));
    succeed(bounded_output(&mut Command::new(self_hosted_image)));
}

#[test]
fn both_compilers_replay_affine_premise_subsumption() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("bounded-index");
    let contract = package.join("packages/check/bounds/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"check/bounds\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("bounds.truss"),
        r#"contract Bounds {
    function pick(keys: &Slice<UInt8>, points: &Slice<UInt64>, a: UInt64, b: UInt64, select: Bool)
        -> UInt8 effects { read(keys), read(points) }
        requires a <= 32 and b <= 32 and keys.len >= 65 and points.len >= 6
        terminates
}
"#,
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "check/bounded-index" { requires Bounds from "check/bounds" version "1.0.0" }"#,
    )
    .unwrap();

    // Six independent comparisons yield 64 paths with extra premises
    // about the same index. The path with no comparisons covers them all.
    let comparisons = (0..6)
        .map(|point| format!("            if points[{point}] > a {{ () }} else {{ () }}\n"))
        .collect::<String>();
    let source = format!(
        r#"implementation BoundedIndex of Bounds {{
    function pick(keys: &Slice<UInt8>, points: &Slice<UInt64>, a: UInt64, b: UInt64, select: Bool)
        -> UInt8 {{
        if select {{
{comparisons}        }}
        keys[a + b]
    }}
}}
"#,
    );
    let body = package.join("bounded_index.truss");
    fs::write(&body, &source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(at)
                .args(args),
        )
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &package, &["lock"]));
    let evidence = package.join("package.proof");
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &package, &["proof", "update"]));
        succeed(invoke(reader, &package, &["proof", "check"]));
        let bytes = fs::read(&evidence).unwrap();
        proof_text(&bytes);
        assert_eq!(proof_witness_count(&bytes), 3);
        fs::remove_file(&evidence).unwrap();
    }
    let interface = contract.join("bounds.truss");
    let weaker = fs::read_to_string(&interface)
        .unwrap()
        .replace("keys.len >= 65", "keys.len >= 64");
    fs::write(&interface, weaker).unwrap();
    fs::remove_file(contract.join("package.proof")).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &package, &["lock"]));
    for (compiler, diagnostic) in [
        (compilers[0], "could not prove an affine source obligation"),
        (
            compilers[1],
            "could not derive a required package.proof witness",
        ),
    ] {
        assert_rejected(
            &invoke(compiler, &package, &["proof", "update"]),
            &[diagnostic],
        );
        assert!(!evidence.exists());
    }
}

#[test]
fn both_compilers_replay_published_unsigned_remainder_lowering() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    let compilers = [bootstrap, host.as_path()];
    let command = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
        )
    };
    let write = |root: &Path, filename: &str, source: &str| {
        fs::write(root.join(filename), source).unwrap();
    };
    fn lowering_choices(bytes: &[u8]) -> impl Iterator<Item = &str> {
        proof_records(bytes).filter(|record| record.starts_with("claim lowering "))
    }
    let author = |root: &Path| {
        let proof = root.join("package.proof");
        let mut reference = None;
        for writer in compilers {
            succeed(command(writer, root, &["lock"]));
            succeed(command(writer, root, &["proof", "update"]));
            let bytes = fs::read(&proof).unwrap();
            if let Some(expected) = &reference {
                assert_eq!(&bytes, expected);
            } else {
                reference = Some(bytes);
            }
            for reader in compilers {
                succeed(command(reader, root, &["proof", "check"]));
            }
            fs::remove_file(&proof).unwrap();
        }
        let bytes = reference.unwrap();
        fs::write(proof, &bytes).unwrap();
        bytes
    };
    let app = fixture.0.join("application");
    fs::create_dir_all(&app).unwrap();
    write(&app, "package.truss", "package \"mask-rule-demo\" {}\n");
    write(
        &app,
        "main.truss",
        r#"function cycle(value: UInt8) -> UInt8 { value modulo 8 }
function word(value: UInt64) -> UInt64 { value modulo 9223372036854775808 }
function main() -> UInt8 {
    if cycle(255) != 7 or cycle(128) != 0 or cycle(15) != 7 { return 1 }
    if word(18446744073709551615) != 9223372036854775807 { return 2 }
    0
}
"#,
    );
    let bytes = author(&app);
    for compiler in compilers {
        succeed(command(compiler, &app, &["build"]));
        let build = app.join("build/aarch64-apple-darwin");
        assert!(!build.join(".proof-cache").exists());
        succeed(bounded_output(&mut Command::new(
            build.join("mask-rule-demo"),
        )));
    }
    let choices: Vec<_> = lowering_choices(&bytes).collect();
    assert_eq!(
        choices
            .iter()
            .map(|record| {
                assert!(!record.lines().any(|line| line.starts_with("  root ")));
                record.lines().next().unwrap()
            })
            .collect::<Vec<_>>(),
        [
            "claim lowering cycle at 2 unsigned-remainder-mask retain 3 {",
            "claim lowering word at 2 unsigned-remainder-mask retain 63 {",
        ]
    );
    let proof = app.join("package.proof");
    for compiler in compilers {
        let report =
            String::from_utf8(succeed(command(compiler, &app, &["proof", "inspect"]))).unwrap();
        assert!(
            report.contains("cycle remainder at site 2, retain 3 low bits"),
            "{report}"
        );
        assert!(
            report.contains("word remainder at site 2, retain 63 low bits"),
            "{report}"
        );
        succeed(command(
            compiler,
            &app,
            &["build", "--replay-only", "-o", "native"],
        ));
        succeed(bounded_output(&mut Command::new(app.join("native"))));
    }
    let subject = choices[0]
        .lines()
        .find_map(|line| line.strip_prefix("  subject "))
        .unwrap();
    let changed_subject = format!(
        "{}{}",
        if subject.starts_with('0') { '1' } else { '0' },
        &subject[1..]
    );
    for altered in [
        choices[0].replacen(" at 2 ", " at 3 ", 1),
        choices[0].replacen(" retain 3 ", " retain 2 ", 1),
        choices[0].replacen(subject, &changed_subject, 1),
    ] {
        assert_ne!(altered, choices[0]);
        let changed = proof_text(&bytes).replacen(choices[0], &altered, 1);
        fs::write(&proof, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &command(compiler, &app, &["proof", "check"]),
                &["package.proof"],
            );
            assert_rejected(
                &command(compiler, &app, &["build", "--replay-only", "-o", "invalid"]),
                &["package.proof"],
            );
        }
        assert!(!app.join("invalid").exists());
    }
    let ordinary =
        proof_from_records(proof_records(&bytes).filter(|record| !choices.contains(record)));
    fs::write(&proof, ordinary).unwrap();
    for compiler in compilers {
        succeed(command(
            compiler,
            &app,
            &["build", "--replay-only", "-o", "ordinary"],
        ));
        succeed(bounded_output(&mut Command::new(app.join("ordinary"))));
    }

    let client = fixture.0.join("consumer");
    let contract = client.join("packages/example/cycle/1.0.0");
    let provider = client.join("packages/example/inline-cycle/1.0.0");
    let author_contract = provider.join("packages/example/cycle/1.0.0");
    for root in [&contract, &author_contract] {
        fs::create_dir_all(root).unwrap();
        write(root, "package.truss", "package \"example/cycle\" {}\n");
        write(
            root,
            "cycle.truss",
            r#"contract Cycle {
    function reduce(value: UInt64) -> UInt64
        ensures result < 8
        terminates
        effects {}
}
"#,
        );
        author(root);
    }
    write(
        &provider,
        "package.truss",
        r#"package "example/inline-cycle" {
    requires Cycle from "example/cycle" version "1.0.0"
}
"#,
    );
    write(
        &provider,
        "inline_cycle.truss",
        r#"implementation InlineCycle of Cycle {
    function reduce(value: UInt64) -> UInt64 { value modulo 8 }
}
"#,
    );
    let evidence = author(&provider);
    assert_eq!(lowering_choices(&evidence).count(), 1);
    write(
        &client,
        "package.truss",
        r#"package "example/cycle-client" {
    requires Cycle from "example/cycle" version "1.0.0"
    bind Cycle to provider "example/inline-cycle" version "1.0.0"
}
"#,
    );
    write(
        &client,
        "main.truss",
        r#"function main() -> UInt8 imports C = Cycle {
    if C.reduce(18446744073709551615) == 7 { 0 } else { 1 }
}
"#,
    );
    author(&client);
    for compiler in compilers {
        succeed(command(
            compiler,
            &client,
            &["build", "--replay-only", "-o", "native"],
        ));
        succeed(bounded_output(&mut Command::new(client.join("native"))));
        succeed(command(compiler, &client, &["build", "-o", "regular"]));
        succeed(bounded_output(&mut Command::new(client.join("regular"))));
    }
    let approved = proof_text(&evidence);
    let corrupt = approved.replacen(
        "unsigned-remainder-mask retain 3 {",
        "unsigned-remainder-mask retain 2 {",
        1,
    );
    assert_ne!(corrupt, approved);
    fs::write(provider.join("package.proof"), corrupt).unwrap();
    succeed(command(bootstrap, &client, &["lock"]));
    for compiler in compilers {
        assert_rejected(
            &command(compiler, &client, &["build", "-o", "invalid"]),
            &["package.proof"],
        );
    }
    assert!(!client.join("invalid").exists());
}

#[test]
fn both_compilers_reuse_present_root_package_proof_before_search() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let host = fixture.stage_one();
    for (index, compiler) in [bootstrap, host.as_path()].into_iter().enumerate() {
        let root = fixture.0.join(format!("root-proof-{index}"));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("package.truss"), MANIFEST).unwrap();
        fs::write(root.join("package.lock"), LOCK).unwrap();
        let source = root.join("replace.truss");
        fs::write(&source, SOURCE).unwrap();
        let proof = root.join("package.proof");
        fs::write(&proof, EVIDENCE).unwrap();
        let command = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&root)
                    .args(args),
            )
        };
        let build = root.join("build/aarch64-apple-darwin");
        let cached = build.join(".proof-cache");
        let native = build.join("replace");
        succeed(command(&["check"]));
        succeed(command(&["build"]));
        succeed(bounded_output(&mut Command::new(&native)));
        assert!(
            !cached.exists(),
            "checked-in replay produced a private receipt"
        );

        let edited = SOURCE.replace("main() -> UInt8 { 0 }", "main() -> UInt8 { 1 }");
        fs::write(&source, &edited).unwrap();
        assert_rejected(&command(&["check", "--replay-only"]), &["package.proof"]);
        succeed(command(&["check"]));
        succeed(command(&["build"]));
        assert_eq!(
            bounded_output(&mut Command::new(&native)).status.code(),
            Some(1)
        );
        assert!(
            cached.is_file(),
            "edited source did not use the ordinary checker"
        );

        fs::write(
            &source,
            edited.replace("words[other] = value", "words[place] = value"),
        )
        .unwrap();
        assert_rejected(&command(&["check"]), &["postcondition"]);
        assert_eq!(fs::read(&proof).unwrap(), EVIDENCE);
    }
}

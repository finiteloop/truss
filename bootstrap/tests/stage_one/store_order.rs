use std::os::unix::process::ExitStatusExt;

use super::*;

fn package(fixture: &Fixture, name: &str, source: &str) -> PathBuf {
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        format!("package \"{name}\" {{}}\n"),
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    package
}

#[test]
fn both_compilers_check_a_runtime_store_index_before_evaluating_the_value() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
external function receive(descriptor: UInt32, data: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(data) } = "read"
external function send(descriptor: UInt32, data: &Slice<UInt8>) -> UnsignedWord
    effects { host_io, read(data) } = "write"

function runtime_index() -> UnsignedWord effects { host_io } {
    let mutable index: [UInt8; 1] = [0]
    if receive(0, &mutable index) != 1 { return 255 }
    let logged = send(1, &"I")
    UnsignedWord(index[0])
}

function store_value() -> UInt8 effects { host_io } {
    let logged = send(1, &"R")
    29
}

function write_at(bytes: &mutable Slice<UInt8>) -> () effects { host_io, write(bytes) } {
    bytes[runtime_index()] = store_value()
}

function main() -> UInt8 effects { host_io } {
    let mutable bytes: [UInt8; 2] = [17, 19]
    write_at(&mutable bytes)
    if bytes[0] == 17 and bytes[1] == 29 { 0 } else { 1 }
}
"#;
    let package = package(&fixture, "store-order", source);
    let bootstrap = fixture.0.join("store-order-bootstrap");
    fixture.bootstrap(&package, &bootstrap);
    let bytes = succeed(fixture.compile(&compiler, source.as_bytes()));
    let self_hosted = fixture.save_executable(&bytes, "store-order-self-hosted");

    for (name, executable) in [("bootstrap", bootstrap), ("self-hosted", self_hosted)] {
        assert_eq!(succeed(fixture.compile(&executable, &[1])), b"IR", "{name}");
        let invalid = fixture.compile(&executable, &[2]);
        assert_eq!(invalid.status.signal(), Some(5), "{name}: {invalid:?}");
        assert_eq!(
            invalid.stdout, b"I",
            "{name} must skip the value after an invalid index"
        );
    }
}

#[test]
fn scoped_verifier_checks_the_trapping_store_before_value_side_effects() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
function store_value(bytes: &mutable Slice<UInt8>, at: UnsignedWord) -> UInt8
    effects { write(bytes) }
    requires at < bytes.len
    terminates
{
    bytes[0] = 17
    29
}

function write_at(bytes: &mutable Slice<UInt8>, at: UnsignedWord) -> () effects { write(bytes) } {
    bytes[at] = store_value(bytes, at)
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 2] = [0; 2]
    write_at(&mutable bytes, 1)
    if bytes[0] == 17 and bytes[1] == 29 { 0 } else { 1 }
}
"#;
    let package = package(&fixture, "scoped-store-order", source);
    let executable = fixture.0.join("scoped-store-order-image");
    succeed(provider_cli(&package, "lock", &[]));
    succeed(
        Command::new(compiler)
            .current_dir(&package)
            .env("PATH", "/nonexistent")
            .args(["build", "-o"])
            .arg(&executable)
            .output()
            .unwrap(),
    );
    succeed(Command::new(&executable).output().unwrap());
    let report = String::from_utf8(succeed(provider_cli(
        &package,
        "verify",
        &[
            "--image".as_ref(),
            executable.as_os_str(),
            "--function".as_ref(),
            "write_at".as_ref(),
        ],
    )))
    .unwrap();
    assert!(
        report.contains("verified linked ARM64 body of write_at at __text+"),
        "{report}"
    );
}

#[test]
fn only_a_dominating_guard_on_the_same_slice_and_index_can_replace_the_access_check() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
function guarded(src: &Slice<UInt8>, dst: &mutable Slice<UInt8>, i: UInt64) -> UInt8
    effects { read(src), write(dst) } {
    if i >= src.len { return 81 }
    if i >= dst.len { return 82 }
    let value = src[i]
    dst[i] = value
    value
}
function changed(src: &Slice<UInt8>, init: UInt64, next: UInt64) -> UInt8 effects { read(src) } {
    let mutable at = init
    if at >= src.len { return 81 }
    at = next
    let value = src[at]
    value
}
function other(src: &Slice<UInt8>, dst: &mutable Slice<UInt8>, i: UInt64) -> UInt8 effects { read(src), write(dst) } {
    if i >= src.len { return 81 }
    dst[i] = 99
    99
}
function bypass(src: &Slice<UInt8>, at: UInt64, check: Bool) -> UInt8 effects { read(src) } {
    if check { if at >= src.len { return 81 } }
    let value = src[at]
    value
}
function main() -> UInt8 effects { read_stdin, write_stdout } {
    let mode = read_byte()
    let i = UInt64(read_byte())
    let src: [UInt8; 2] = [11, 17]
    let mutable dst: [UInt8; 1] = [0]
    if mode == 0 {
        write_byte(guarded(&src, &mutable dst, i))
        write_byte(dst[0])
    } else if mode == 1 { write_byte(changed(&src, 0, i)) }
    else if mode == 2 { write_byte(other(&src, &mutable dst, i)) }
    else { write_byte(bypass(&src, i, mode == 3)) };
    0
}
"#;
    let pkg = package(&fixture, "guarded-index", source);
    let bootstrap = fixture.0.join("guarded-index-bootstrap");
    fixture.bootstrap(&pkg, &bootstrap);
    let bytes = succeed(fixture.compile(&compiler, source.as_bytes()));
    let native = fixture.save_executable(&bytes, "guarded-index-native");
    for executable in [&bootstrap, &native] {
        for (input, expected) in [
            ([0, 0], &[11, 11][..]),
            ([0, 1], &[82, 0]),
            ([0, 2], &[81, 0]),
            ([1, 1], &[17]),
            ([3, 2], &[81]),
        ] {
            assert_eq!(succeed(fixture.compile(executable, &input)), expected);
        }
        for input in [[1, 2], [2, 1], [4, 2]] {
            assert_eq!(fixture.compile(executable, &input).status.signal(), Some(5));
        }
    }
}

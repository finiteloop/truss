use super::*;
use std::{fmt::Write, os::unix::process::ExitStatusExt};

fn locked_package(fixture: &Fixture, name: &str, source: &str) -> PathBuf {
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        format!("package \"{name}\" {{}}\n"),
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    package
}

fn command(compiler: &Path, package: &Path, args: &[&str]) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .args(args),
    )
}

#[test]
fn package_entry_point_requires_a_parameterless_uint8_function() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let cases = [
        ("valid", "function main() -> UInt8 { 37 }", Some(37)),
        ("unit", "function main() -> () {}", None),
        (
            "parameter",
            "function main(code: UInt8) -> UInt8 { code }",
            None,
        ),
        ("wide_result", "function main() -> UInt16 { 37 }", None),
        (
            "precondition",
            "function main() -> UInt8 requires true { 37 }",
            None,
        ),
        ("generic", "function main<T>() -> UInt8 { 37 }", None),
        ("missing", "function status() -> UInt8 { 37 }", None),
    ];

    for (name, source, exit_code) in cases {
        let package = locked_package(&fixture, name, source);
        for (stage, compiler) in [
            ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
            ("c1", stage_one.as_path()),
        ] {
            let run = |args: &[&str]| command(compiler, &package, args);
            let check = run(&["check"]);
            let image = package.join(stage);
            let build = run(&["build", "-o", stage]);
            if let Some(code) = exit_code {
                succeed(check);
                succeed(build);
                let output = bounded_output(&mut Command::new(image));
                assert_eq!(
                    output.status.code(),
                    Some(code),
                    "{stage} {name}: {output:?}"
                );
                assert!(output.stdout.is_empty());
                assert!(output.stderr.is_empty());
            } else {
                let expected = if stage == "c0" && name == "generic" {
                    ["type parameters require a Truss function other than the process entry"]
                } else {
                    ["expected a main() -> UInt8 entry point"]
                };
                if name == "missing" {
                    // Source-only check still validates the package. Image
                    // production requires a process entry point.
                    succeed(check);
                } else {
                    assert_rejected(&check, &expected);
                }
                assert_rejected(&build, &expected);
                assert!(!image.exists(), "{stage} published an image for {name}");
            }
        }
        if name == "missing" {
            fs::write(
                package.join("main.truss"),
                "function status() -> UInt8 ensures result == 38 { 37 }",
            )
            .unwrap();
            for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
                assert_rejected(
                    &command(compiler, &package, &["check", "--diagnostic-format=json"]),
                    &["proof.postcondition"],
                );
            }
        }
    }
}

const COMPOSITION: &str = r#"
record Pair<T> { first: T, second: T }

function pair<T>(first: T, second: T) -> Pair<T> {
    Pair { first: first, second: second }
}

function labeled(value: UInt8) -> UInt8 effects { write_stdout } {
    write_byte(value)
    value
}

function cleanup(owner: Storage<UInt8>) -> () effects { host_io, write_stdout } {
    write_byte('D')
    release_storage(owner)
}

function decrement<T>(value: T) -> T
    requires value > 0
    ensures result == value - 1
    terminates
{
    value - T(1)
}

function store(first: &mutable Slice<UInt8>, second: &mutable Slice<UInt8>, value: UInt8) -> ()
    effects { write(first), write(second) }
    requires first.len > 0 and second.len > 0
    terminates
{
    first[0] = value
    second[0] = 25
}

function scoped() -> UInt8 effects { host_io, write_stdout } {
    let allocated = match allocate<UInt8>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    let moved = allocated
    defer cleanup(moved)
    let bytes = pair<UInt8>(labeled('A'), labeled('B'))
    let wide = pair<UInt16>(decrement<UInt16>(257), 512)
    let mutable buffer: [UInt8; 4] = [0; 4]
    let value = labeled('C')
    store(&mutable buffer[1..2], &mutable buffer[2..3], value)
    if bytes.first != 'A' or bytes.second != 'B' or wide.first != 256 or wide.second != 512 {
        return 2
    }
    if buffer[0] != 0 or buffer[1] != 'C' or buffer[2] != 25 or buffer[3] != 0 { return 3 }
    return 37
}

function main() -> UInt8 effects { host_io, read_stdin, write_stdout, write_stderr } {
    let input = UInt8(read_byte())
    if input == 'T' {
        write_error_byte('X')
        return input + 255
    }
    scoped()
}
"#;

#[test]
fn edition_composition_checks_replays_and_runs_with_specified_effects() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    for (case, compiler) in [
        ("composition-c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("composition-c1", stage_one.as_path()),
    ] {
        let package = locked_package(&fixture, case, COMPOSITION);
        let run = |args: &[&str]| command(compiler, &package, args);
        succeed(run(&["check"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin").join(case);

        let normal = fixture.compile(&image, b"N");
        assert_eq!(normal.status.code(), Some(37), "{case}: {normal:?}");
        assert_eq!(normal.stdout, b"ABCD");
        let trapped = fixture.compile(&image, b"T");
        assert_eq!(trapped.status.signal(), Some(5), "{case}: {trapped:?}");
        assert!(trapped.stdout.is_empty());
        assert_eq!(trapped.stderr, b"X");

        for (from, to) in [
            ("defer cleanup(moved)", "defer cleanup(allocated)"),
            ("&mutable buffer[2..3]", "&mutable buffer[1..2]"),
            (
                "function labeled(value: UInt8) -> UInt8 effects { write_stdout }",
                "function labeled(value: UInt8) -> UInt8 effects {}",
            ),
            ("decrement<UInt16>(257)", "decrement<UInt16>(0)"),
        ] {
            let invalid = COMPOSITION.replacen(from, to, 1);
            assert_ne!(invalid, COMPOSITION);
            fs::write(package.join("main.truss"), invalid).unwrap();
            assert_rejected(&run(&["check"]), &[]);
        }
    }
}

#[test]
fn generated_small_integer_cases_match_checked_and_wrapping_semantics() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let mut source = String::from("function main() -> UInt8 {\n");
    let mut case = 1;
    for (ty, low, high, values) in [
        ("UInt8", 0_i32, 255, [0, 1, 127, 128, 254, 255]),
        ("Int8", -128, 127, [-128, -127, -1, 0, 1, 127]),
    ] {
        for left in values {
            for right in values {
                let sum = left + right;
                let wrapped = (sum - low).rem_euclid(256) + low;
                let (success, error) = if (low..=high).contains(&sum) {
                    (
                        format!("Success(value) => {{ if value != {sum} {{ return {case} }} }}"),
                        format!("Error(_) => {{ return {case} }}"),
                    )
                } else {
                    (
                        format!("Success(_) => {{ return {case} }}"),
                        "Error(_) => {}".to_owned(),
                    )
                };
                let operands = format!("{ty}({left}), {ty}({right})");
                writeln!(
                    source,
                    "if wrapping_add({operands}) != {wrapped} {{ return {case} }}\n\
                     match checked_add({operands}) {{ {success}, {error} }};"
                )
                .unwrap();
                case += 1;
            }
        }
    }
    source.push_str("0\n}\n");

    let package = locked_package(&fixture, "generated-arithmetic", &source);
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        succeed(command(compiler, &package, &["check"]));
        succeed(command(compiler, &package, &["build", "-o", stage]));
        let output = bounded_output(&mut Command::new(package.join(stage)));
        assert_eq!(output.status.code(), Some(0), "{stage}: {output:?}");
    }
}

use super::*;

#[test]
fn ownership_joins_preserve_agreement_and_check_each_conflicting_path() {
    const MANIFEST: &str = include_str!("../fixtures/ownership-join/package.truss");
    const APPLICATION: &str = include_str!("../fixtures/ownership-join/main.truss");
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("ownership-join");
    fs::create_dir(&package).unwrap();
    let source = package.join("main.truss");
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(&source, APPLICATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in compilers {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/ownership-join"),
        )));
        fs::remove_dir_all(package.join("build")).unwrap();
    }
    for (before, after, diagnostic) in [
        (
            "if choose { 3 } else { 7 }",
            "if choose { release_storage(owner); 3 } else { 7 }",
            "may be uninitialized",
        ),
        (
            "if choose { 3 } else { 7 }",
            "if choose { 3 } else { release_storage(owner); 7 }",
            "may be uninitialized",
        ),
        (
            "if choose {\n        release_storage(owner)",
            "if choose {\n        ()",
            "must be released or transferred",
        ),
        (
            "} else {\n        release_storage(owner)",
            "} else {\n        ()",
            "must be released or transferred",
        ),
    ] {
        assert_eq!(APPLICATION.matches(before).count(), 1);
        fs::write(&source, APPLICATION.replace(before, after)).unwrap();
        for compiler in compilers {
            assert_rejected(&invoke(compiler, &["check"]), &[diagnostic]);
        }
    }

    let compiler_package = fixture.0.join("compiler");
    let source = compiler_package.join("ownership.truss");
    let body = fs::read_to_string(&source).unwrap();
    let before = "if available { return if processed < 2 { 2 } else { 0 } }";
    assert_eq!(body.matches(before).count(), 1);
    fs::write(&source, body.replace(before, &before.replace("< 2", "< 3"))).unwrap();
    for (compiler, diagnostic) in compilers.into_iter().zip([
        "owned_join_delta: postcondition is not established on every return",
        "source verification failed: postcondition is not established on every return",
    ]) {
        let output = bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&compiler_package)
                .arg("check"),
            std::time::Duration::from_secs(45),
        );
        assert_rejected(&output, &[diagnostic]);
    }
}

const MANIFEST: &str = r#"package "scopes" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#;

const APPLICATION: &str = r#"
enum Fault { Failed }

function marked(owner: ByteRegion) -> () imports H = Memory effects { host_io, write_stdout } {
    write_byte(UInt8(owner.len + 64))
    H.release(owner)
}

function step(stop: Bool) -> Result<UInt8, Fault> {
    if stop { Error(Failed) } else { Success(29) }
}

function path(code: UInt8) -> Result<UInt8, Fault>
    imports H = Memory effects { host_io, write_stdout }
{
    let outer = H.reserve(1)
    defer marked(outer)
    if code == 0 {
        let inner = H.reserve(2)
        defer marked(inner)
        return Success(try step(false))
    }
    if code == 1 {
        let inner = H.reserve(3)
        defer marked(inner)
        let result = try step(true)
        return Success(result)
    }
    let result: UInt8 = if code == 2 {
        let first = H.reserve(4)
        let second = H.reserve(5)
        defer marked(first)
        defer marked(second)
        UInt8(first.len + second.len)
    } else { 1 }
    Success(result)
}

function cleanup_length(owner: ByteRegion) -> UnsignedWord imports H = Memory effects { host_io }
    ensures result == old(owner.len)
{
    defer H.release(owner)
    owner.len
}

function always_good() -> Result<Int8, ArithmeticError>
    ensures match result { Success(value) => value == -2, Error(_) => false } terminates
{
    Success(try checked_subtract(Int8(7), Int8(9)))
}

function always_error() -> Result<Int8, ArithmeticError>
    ensures match result { Success(_) => false, Error(_) => true } terminates
{
    Success(try checked_add(Int8(127), Int8(1)))
}

function choose(owner: ByteRegion, stop: Bool) -> Result<ByteRegion, ByteRegion> {
    if stop { Error(owner) } else { Success(owner) }
}

function transfer(owner: ByteRegion, stop: Bool) -> Result<ByteRegion, ByteRegion> {
    Success(try choose(owner, stop))
}

function nested_error(owner: ByteRegion) -> Result<UInt8, Option<ByteRegion>> {
    Error(Some(owner))
}

function forward_nested_error(owner: ByteRegion) -> Result<UInt8, Option<ByteRegion>> {
    Success(try nested_error(owner))
}

function unit_error() -> Result<UInt8, ()> { Error(()) }

function forward_unit_error() -> Result<UInt8, ()> { Success(try unit_error()) }

function fail() -> Result<UInt8, Fault> { Error(Failed) }
function read(view: &Slice<UInt8>, value: UInt8) -> Result<UInt8, Fault> effects { read(view) } {
    if view.len == 0 { Error(Failed) } else { Success(value) }
}
function scoped(owner: ByteRegion) -> Result<UInt8, Fault> imports H = Memory effects { host_io } {
    defer H.release(owner)
    read(&owner, try fail())
}

function deferred_storage_can_be_written() -> Bool effects { host_io } {
    let mutable values = match allocate<UnsignedWord>(3) {
        Success(owner) => owner,
        Error(_) => { return false },
    }
    defer release_storage(values)
    if initialize_next(values, 11) == false or initialize_next(values, 22) == false {
        return false
    }
    values[0] = 37
    values[1] = values[0] + 5
    values[0] == 37 and values[1] == 42
}

function main() -> UInt8 imports H = Memory effects { host_io, write_stdout } {
    if deferred_storage_can_be_written() == false { return 14 }
    match scoped(H.reserve(1)) { Success(_) => { return 9 }, Error(_) => {}, };
    let one = path(0)
    let two = path(1)
    let three = path(2)
    let mutable iteration: UnsignedWord = 6
    while iteration < 9 {
        let owner = H.reserve(iteration)
        defer marked(owner)
        iteration = iteration + 1
    }
    if cleanup_length(H.reserve(23)) != 23 { return 1 }
    match transfer(H.reserve(42), true) {
        Error(owner) => H.release(owner),
        Success(owner) => { H.release(owner); return 2 },
    };
    match transfer(H.reserve(42), false) {
        Success(owner) => H.release(owner),
        Error(owner) => { H.release(owner); return 3 },
    };
    match one { Success(value) => if value != 29 { return 4 }, Error(_) => { return 5 }, };
    match two { Success(_) => { return 6 }, Error(_) => { () }, };
    match three { Success(value) => if value != 9 { return 7 }, Error(_) => { return 8 }, };
    match forward_nested_error(H.reserve(17)) {
        Success(_) => { return 10 },
        Error(payload) => match payload {
            Some(owner) => {
                let same_length = owner.len == 17
                H.release(owner)
                if same_length == false { return 11 }
            },
            None => { return 12 },
        },
    };
    match forward_unit_error() { Success(_) => 13, Error(_) => 0, }
}
"#;

#[test]
fn both_compilers_replay_scoped_cleanup_and_typed_error_propagation() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("scopes");
    fs::create_dir(&package).unwrap();
    let source = package.join("main.truss");
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(&source, APPLICATION).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        let program = package.join("build/aarch64-apple-darwin/scopes");
        assert_eq!(
            succeed(bounded_output(&mut Command::new(program))),
            b"BACAEDAFGH"
        );
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    let negative = [
        (
            "function fail(owner: ByteRegion) -> () imports H = Memory effects { host_io } { defer H.release(owner); H.release(owner) }",
            "cleanup",
        ),
        (
            "enum First { Gone } enum Second { Lost }
             function choose() -> Result<UInt8, First> { Error(Gone) }
             function fail() -> Result<UInt8, Second> { Success(try choose()) }",
            "type",
        ),
        (
            "enum Fault { Gone }
             function choose() -> Result<UInt8, Fault> { Error(Gone) }
             function use(owner: ByteRegion, value: UInt8) -> Result<UInt8, Fault>
                 imports H = Memory effects { host_io } { H.release(owner); Success(value) }
             function fail(owner: ByteRegion) -> Result<UInt8, Fault> effects { host_io } {
                 use(owner, try choose())
             }",
            "discard",
        ),
    ];
    for (invalid, diagnostic) in negative {
        fs::write(
            &source,
            format!("{invalid}\nfunction main() -> UInt8 {{ 0 }}\n"),
        )
        .unwrap();
        for compiler in compilers {
            let output = command(compiler, &["check"]);
            assert_rejected(&output, &[]);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                stderr.contains(diagnostic)
                    || diagnostic == "type" && stderr.contains("expected Aggregate"),
                "{output:?}"
            );
        }
    }

    // Reading an element and forming a subslice capture the descriptor before
    // evaluating their indices. The index expression must not release or
    // replace the allocation behind that already captured descriptor.
    for access in [
        "values[release_index(values)]",
        "first(&values[release_index(values)..1])",
        "first(&values[0..release_index(values)])",
    ] {
        fs::write(
            &source,
            format!(
                r#"
function release_index(values: Storage<UInt8>) -> UnsignedWord effects {{ host_io }} {{
    release_storage(values)
    0
}}
function first(values: &Slice<UInt8>) -> UInt8 effects {{ read(values) }} {{
    if values.len == 0 {{ 0 }} else {{ values[0] }}
}}
function invalid() -> UInt8 effects {{ host_io }} {{
    let mutable values = match allocate<UInt8>(1) {{
        Success(owner) => owner, Error(_) => {{ return 1 }},
    }}
    initialize_next(values, UInt8(19));
    {access}
}}
function main() -> UInt8 {{ 0 }}
"#,
            ),
        )
        .unwrap();
        for compiler in compilers {
            let output = command(compiler, &["check"]);
            assert_rejected(&output, &["captured", "conflicting borrow"]);
        }
    }
}

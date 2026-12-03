use super::*;

const CONTRACT: &str = r#"
contract Window {
    function width(extent: UInt64, start: UInt64) -> UInt64
        requires start <= extent
        ensures forall(index, result, old(start) + index < extent)
        terminates
}
"#;

const PROVIDER: &str = r#"
implementation InlineWindow of Window {
    function width(extent: UInt64, start: UInt64) -> UInt64 {
        extent - start
    }
}
"#;

const CLIENT: &str = r#"
function read_at(input: &Slice<UInt8>, start: UInt64, witness: UInt64) -> UInt8
    imports W = Window effects { read(input) }
    requires start <= input.len
    terminates
{
    let extent = input.len
    let width = W.width(extent, start)
    if witness >= width { return 0 }
    proof { assert instantiate(index, width, start + index < extent, witness) }
    input[start + witness]
}

function main() -> UInt8 {
    proof {
        assert forall(index, 0, false)
        assert forall(index, 5, 9 - 2 * index >= 1 and index <= 4)
    }
    let seen = read_at(&"abcdef", 2, 2)
    let absent = read_at(&"abcdef", 6, 0)
    if seen == 'e' and absent == 0 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_instantiate_bounded_claims_from_a_public_contract() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("quantified-affine");
    let contract = package.join("packages/local/window/1.0.0");
    let provider = package.join("packages/local/inline-window/1.0.0");
    for (directory, name) in [
        (&contract, "local/window"),
        (&provider, "local/inline-window"),
    ] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            format!("package \"{name}\" {{}}"),
        )
        .unwrap();
    }
    fs::write(
        package.join("package.truss"),
        r#"package "quantified-affine" {
    requires Window from "local/window" version "1.0.0"
    bind Window to provider "local/inline-window" version "1.0.0"
}"#,
    )
    .unwrap();
    let contract = contract.join("module.truss");
    let provider = provider.join("module.truss");
    let client = package.join("main.truss");
    fs::write(&contract, CONTRACT).unwrap();
    fs::write(&provider, PROVIDER).unwrap();
    fs::write(&client, CLIENT).unwrap();

    let invoke = |compiler: &Path, action: &str, flags: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action)
                .args(flags),
        )
    };
    for compiler in [c0, c1.as_path()] {
        succeed(invoke(compiler, "lock", &[]));
        succeed(invoke(compiler, "check", &[]));
        succeed(invoke(compiler, "build", &[]));
        succeed(invoke(compiler, "check", &["--replay-only"]));
        let build = package.join("build/aarch64-apple-darwin");
        assert!(fs::metadata(build.join(".proof-cache")).unwrap().len() > 12);
        succeed(bounded_output(&mut Command::new(
            build.join("quantified-affine"),
        )));

        for (before, after) in [
            ("    if witness >= width { return 0 }\n", ""),
            ("9 - 2 * index >= 1", "9 - 2 * index >= 2"),
            ("9 - 2 * index >= 1", "(index - 2) * (index - 2) >= 1"),
            ("9 - 2 * index >= 1", "index < 2 or index > 2"),
            ("9 - 2 * index >= 1", "old(index) >= 0"),
            ("9 - 2 * index >= 1", "old(index + 1) > 0"),
            ("input[start + witness]", "input[start + index]"),
        ] {
            assert_eq!(CLIENT.matches(before).count(), 1);
            fs::write(&client, CLIENT.replace(before, after)).unwrap();
            assert_rejected(&invoke(compiler, "check", &[]), &[]);
            assert_rejected(&invoke(compiler, "check", &["--replay-only"]), &[]);
        }
        fs::write(&client, CLIENT).unwrap();

        fs::write(
            &contract,
            CONTRACT.replace("forall(index, result, old(start) + index < extent)", "true"),
        )
        .unwrap();
        succeed(invoke(compiler, "lock", &[]));
        assert_rejected(
            &invoke(compiler, "check", &[]),
            &["source verification failed"],
        );
        assert_rejected(&invoke(compiler, "check", &["--replay-only"]), &[]);
        fs::write(&contract, CONTRACT).unwrap();

        fs::write(&provider, PROVIDER.replace("extent - start", "extent")).unwrap();
        succeed(invoke(compiler, "lock", &[]));
        assert_rejected(
            &invoke(compiler, "check", &[]),
            &["source verification failed"],
        );
        fs::write(&provider, PROVIDER).unwrap();
    }
}

#[test]
fn both_compilers_check_witnessed_byte_search_and_replay_its_client() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("witnessed-byte-search");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "witnessed-byte-search" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    let client = package.join("main.truss");
    let source = r#"
function find(input: &Slice<UInt8>, key: UInt8) -> UInt8 imports B = Bytes
    effects { read(input) } terminates
{
    match B.find_byte(input, key) {
        Some(at) => {
            proof {
                assert exists(index, input.len, input[index] == key, at)
                assert at < input.len and input[at] == key
            }
            input[at]
        },
        None => 0,
    }
}
function main() -> UInt8 {
    proof { assert exists(index, 5, 2 * index + 1 != 2, 3) }
    let sample = "zaabbc"
    if find(&sample[1..5], 'b') == 'b' and find(&sample[1..5], 'z') == 0
        and find(&sample[2..2], 'b') == 0 { 0 } else { 1 }
}
"#;
    fs::write(&client, source).unwrap();
    compiler_package::copy_dependencies(&package);
    let fresh = fresh_provider(&fixture, "memory/bytes/inline");
    let provider = fresh.join("inline_bytes.truss");
    let implementation = fs::read_to_string(&provider).unwrap();
    let invoke = |compiler: &Path, action: &str, flags: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action)
                .args(flags),
        )
    };

    for compiler in [c0, c1.as_path()] {
        succeed(invoke(compiler, "lock", &[]));
        succeed(invoke(compiler, "build", &[]));
        succeed(invoke(compiler, "check", &["--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/witnessed-byte-search"),
        )));
        for changed in [
            source.replace("2 * index + 1 != 2, 3", "2 * index + 1 != 2, -1"),
            source.replace("2 * index + 1 != 2, 3", "2 * index + 1 != 2, 5"),
            source.replace("2 * index + 1 != 2, 3", "2 * index + 1 == 2, 3"),
            source.replace(
                "exists(index, input.len, input[index] == key, at)",
                "exists(index, input.len, input[index + input.len] == key, at)",
            ),
            source.replace(
                "exists(index, input.len, input[index] == key, at)",
                "forall(index, input.len, input[index] == key)",
            ),
        ] {
            fs::write(&client, changed).unwrap();
            assert_rejected(&invoke(compiler, "check", &[]), &[]);
            assert_rejected(&invoke(compiler, "check", &["--replay-only"]), &[]);
        }
        fs::write(&client, source).unwrap();
        fs::write(&provider, &implementation).unwrap();
        succeed(check_provider_source(compiler, &fresh));
        let wrong_witness = implementation.replace("return Some(at)", "return Some(at + 1)");
        assert_ne!(wrong_witness, implementation);
        fs::write(&provider, wrong_witness).unwrap();
        assert_rejected(
            &check_provider_source(compiler, &fresh),
            &[
                "source verification failed",
                "could not derive a required package.proof witness",
            ],
        );
    }
}

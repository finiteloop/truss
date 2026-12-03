use super::*;

fn cli(tool: &Path, package: &Path, action: &str, extra: &[&OsStr]) -> Output {
    Command::new(tool)
        .env("PATH", "/nonexistent")
        .current_dir(package)
        .arg(action)
        .args(extra)
        .output()
        .unwrap()
}

const MAP_APPLICATION: &str = r#"
function main() -> UInt8 imports Map = WordMap {
    let mutable words: [UnsignedWord; 7] = [0; 7]
    words[6] = 29
    let first = Map.insert(&mutable words, 3, 5, 61)
    let second = Map.insert(&mutable words, 3, 8, 13)
    let third = Map.insert(&mutable words, 3, 0, 74)
    if first.stored == false or first.slot != 2 or second.stored == false or second.slot != 0
        or third.stored == false or third.slot != 1 { return 1 }

    let initial = Map.lookup(&words, 3, 5)
    let collision = Map.lookup(&words, 3, 8)
    let zero_key = Map.lookup(&words, 3, 0)
    let missing = Map.lookup(&words, 3, 11)
    if initial.found == false or initial.value != 61 or collision.found == false or collision.value != 13
        or zero_key.found == false or zero_key.value != 74 or missing.found or missing.value != 0 { return 2 }

    let update = Map.insert(&mutable words, 3, 8, 42)
    if update.stored == false or update.slot != second.slot or Map.lookup(&words, 3, 8).value != 42 {
        return 3
    }

    let full = Map.insert(&mutable words, 3, 11, 55)
    let zero_value = Map.insert(&mutable words, 3, 8, 0)
    let no_slots = Map.insert(&mutable words, 0, 5, 19)
    let short_backing = Map.insert(&mutable words, 4, 8, 17)
    let wide = Map.insert(&mutable words, 18446744073709551615, 0, 81)
    if full.stored or zero_value.stored or no_slots.stored or short_backing.stored or wide.stored { return 4 }
    if words[0] != 8 or words[1] != 42 or words[2] != 0 or words[3] != 74
        or words[4] != 5 or words[5] != 61 or words[6] != 29 { return 5 }
    0
}
"#;

const MAP_MANIFEST: &str = r#"package "word-map-consumer" {
    requires WordMap from "truss/collections/word-map" version "1.0.0"
    bind WordMap to provider "truss/collections/word-map/inline" version "1.0.0"
}"#;

#[test]
fn both_compilers_check_word_map_probe_bounds_and_failure_preservation() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("word-map-consumer");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MAP_MANIFEST).unwrap();
    fs::write(package.join("main.truss"), MAP_APPLICATION).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(cli(c0, &package, "lock", &[]));
    for (index, tool) in [c0, stage_one.as_path()].into_iter().enumerate() {
        let image = fixture.0.join(format!("word-map-{index}"));
        succeed(cli(
            tool,
            &package,
            "build",
            &["-o".as_ref(), image.as_os_str()],
        ));
        succeed(Command::new(image).output().unwrap());
    }

    let (source_package, provider) = fresh_provider_consumer(
        &fixture,
        "collections/word-map/inline",
        "WordMap",
        MAP_MANIFEST,
        MAP_APPLICATION,
    );
    let provider = provider.join("inline_word_map.truss");
    let original = fs::read_to_string(&provider).unwrap();
    for tool in [c0, stage_one.as_path()] {
        succeed(cli(tool, &source_package, "check", &[]));
    }
    let mutated = original.replace(
        "if position == 0 { return failure }",
        "if position == 0 { if storage.len > 0 { storage[0] = 77 }; return failure }",
    );
    assert_ne!(mutated, original);
    fs::write(provider, mutated).unwrap();
    succeed(cli(c0, &source_package, "lock", &[]));
    for tool in [c0, stage_one.as_path()] {
        let rejected = cli(
            tool,
            &source_package,
            "check",
            &["--diagnostic-format=json".as_ref()],
        );
        assert_rejected(&rejected, &["\"code\":\"proof.postcondition\""]);
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(diagnostic.contains("unchanged(storage)"), "{diagnostic}");
    }
}

const COLLISION_APPLICATION: &str = r#"
function Aa() -> UInt8 { 17 }
function BB() -> UInt8 { 31 }

function identity<Element>(value: Element) -> Element { value }

function main() -> UInt8 imports Scope = Collision {
    if Aa() == 17 and BB() == 31 and Scope.Aa(5) == 28 and identity<UInt8>(23) == 23 {
        0
    } else { 1 }
}
"#;

#[test]
fn both_compilers_resolve_equal_hashes_with_exact_names_and_scopes() {
    // Both names have the same base-31 hash in any shared scope.
    assert_eq!(
        31 * u32::from(b'A') + u32::from(b'a'),
        31 * u32::from(b'B') + u32::from(b'B')
    );
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("index-consumer");
    let contract = package.join("packages/test/collision/1.0.0");
    let provider = package.join("packages/test/collision-provider/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "index-consumer" {
    requires Collision from "test/collision" version "1.0.0"
    bind Collision to provider "test/collision-provider" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/collision\" {}",
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        "contract Collision { function Aa(value: UInt8) -> UInt8 }",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/collision-provider\" {}",
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        r#"implementation CollisionProvider of Collision {
    function Aa(value: UInt8) -> UInt8 { BB(value) }
    private function BB(value: UInt8) -> UInt8 terminates {
        if value == 5 { 28 } else { 0 }
    }
}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, COLLISION_APPLICATION).unwrap();
    succeed(cli(c0, &package, "lock", &[]));
    for (index, tool) in [c0, stage_one.as_path()].into_iter().enumerate() {
        let image = fixture.0.join(format!("name-collision-{index}"));
        succeed(cli(
            tool,
            &package,
            "build",
            &["-o".as_ref(), image.as_os_str()],
        ));
        succeed(Command::new(image).output().unwrap());
    }

    let duplicate = format!("{COLLISION_APPLICATION}\nfunction Aa() -> UInt8 {{ 97 }}\n");
    let private = COLLISION_APPLICATION.replace("Scope.Aa(5)", "Scope.BB(5)");
    for invalid in [duplicate, private] {
        fs::write(&entry, invalid).unwrap();
        for tool in [c0, stage_one.as_path()] {
            let output = cli(tool, &package, "check", &[]);
            assert!(!output.status.success(), "{output:?}");
        }
    }
}

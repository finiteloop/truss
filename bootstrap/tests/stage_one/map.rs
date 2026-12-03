use super::*;
use std::time::Duration;

fn prepare_word_probe_package(fixture: &Fixture, name: &str) -> PathBuf {
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        include_str!("../fixtures/word-count-probe/package.truss")
            .replace("hash-probe-witness", name),
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    stage_word_probe_laws(
        &package,
        include_str!("../fixtures/word-count-probe/contract.truss"),
    );
    package
}

fn stage_word_probe_laws(package: &Path, laws: &str) {
    for (name, source) in [
        ("laws", laws),
        (
            "inline-laws",
            "implementation Inline of Laws { function ready() -> Bool { true } }",
        ),
    ] {
        let release = package.join(format!("packages/demo/{name}/1.0.0"));
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"demo/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(release.join("module.truss"), source).unwrap();
    }
}

#[test]
fn both_compilers_check_reachable_word_hash_probes() {
    let fixture = Fixture::new();
    let package = prepare_word_probe_package(&fixture, "hash-probe-witness");
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/word-count-probe/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
            Duration::from_secs(180),
        )
    };
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/hash-probe-witness"),
        )));

        for (correct, changed) in [
            (
                "if saved == 0 { return None }",
                "if saved == 0 or slot < last_slot { return None }",
            ),
            (
                "    requires forall(prior, last_slot, buckets[prior] != 0)\n",
                "",
            ),
        ] {
            let invalid = source.replacen(correct, changed, 1);
            assert_ne!(invalid, source);
            fs::write(&entry, invalid).unwrap();
            let output = invoke(compiler, &["check"]);
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert!(
                !output.status.success()
                    && diagnostic.contains("source verification failed")
                    && !diagnostic.contains("budget"),
                "{} accepted or misdiagnosed {correct}: {output:?}",
                compiler.display()
            );
        }
        fs::write(&entry, source).unwrap();
    }
}

#[test]
fn both_compilers_check_hash_misses_from_an_absent_query_byte() {
    let fixture = Fixture::new();
    let name = "word-hash-absent-byte";
    let package = prepare_word_probe_package(&fixture, name);
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/word-count-probe/absent-byte.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                Duration::from_secs(180),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin").join(name),
        )));
        for (before, after) in [
            (
                "    requires forall(prior, bytes.len, bytes[prior] != absent)\n",
                "",
            ),
            ("let at = found.offset + witness", "let at = found.offset"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replacen(before, after, 1)).unwrap();
            assert_proof_rejected(&run(&["check"]), "source verification", false);
        }
    }
}

#[test]
fn both_compilers_extend_a_bucket_prefix_by_its_checked_store() {
    let fixture = Fixture::new();
    let package = fixture.0.join("bucket-stamp");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"bucket-stamp\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/word-count-probe/stamp.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/bucket-stamp"),
        )));

        for (original, changed) in [
            (
                "        assert output[vacant] == value\n        assert forall",
                "        assert output[vacant] == value\n    }\n    output[vacant] = 0\n    proof {\n        assert forall",
            ),
            (
                "if buckets[slot] == 0 { return slot }",
                "if slot != home and buckets[slot] == 0 { return slot }",
            ),
            (
                "    output[vacant] = value\n    proof {\n        assert same_elements_range(output, old(buckets), home,",
                "    output[vacant] = value\n    output[home] = 0\n    proof {\n        assert same_elements_range(output, old(buckets), home,",
            ),
        ] {
            let invalid = source.replace(original, changed);
            assert_ne!(invalid, source);
            fs::write(&entry, invalid).unwrap();
            let rejected = invoke(compiler, &["check"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(
                !rejected.status.success()
                    && diagnostic.contains("source verification failed")
                    && !diagnostic.contains("budget"),
                "{} accepted or misdiagnosed {changed}: {rejected:?}",
                compiler.display()
            );
        }
        fs::write(&entry, source).unwrap();
    }
}

pub(super) fn copy_inline_map_author(package: &Path) -> PathBuf {
    let author = package.parent().unwrap().join("inline-map-author");
    let dependencies = package.join("packages/truss");
    let contract = author.join("packages/truss/collections/map/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    for member in [
        "package.truss",
        "package.lock",
        "package.proof",
        "map.truss",
    ] {
        fs::copy(
            dependencies.join("collections/map/1.0.0").join(member),
            contract.join(member),
        )
        .unwrap();
    }
    for member in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_map.truss",
    ] {
        fs::copy(
            dependencies
                .join("collections/map/inline/1.0.0")
                .join(member),
            author.join(member),
        )
        .unwrap();
    }
    author
}

pub(super) fn assert_inline_map_update_rejected(compiler: &Path, author: &Path, operation: &str) {
    let evidence = author.join("package.proof");
    let original = fs::read(&evidence).unwrap();
    let output = bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(author)
            .args(["proof", "update"]),
    );
    assert_rejected(&output, &["package.proof"]);
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        diagnostic.contains(operation),
        "expected {operation}: {diagnostic}"
    );
    assert_eq!(fs::read(evidence).unwrap(), original);
}

const RECORD_FIELDS: &str = r#"
record PairValue { small: UInt8, wide: Int32 }
record Pair { key: Int16, value: PairValue }

function key_at(rows: &Slice<Pair>, index: UnsignedWord) -> Int16 effects { read(rows) }
    requires index < rows.len
    ensures result == rows[index].key and exists(witness, rows.len, rows[witness].key == result, index)
    terminates
{ rows[index].key }

function store(rows: &mutable Slice<Pair>, key: Int16, value: Int32) -> () effects { write(rows) }
    requires rows.len >= 2
    ensures rows[1].key == key and rows[1].value.small == 7 and rows[1].value.wide == value
    terminates
{ rows[1] = Pair { key: key, value: PairValue { small: 7, wide: value } } }

function preserve(rows: &mutable Slice<Pair>, index: UnsignedWord) -> () effects { read(rows), write(rows) }
    requires rows.len >= 2 and index == 1
    ensures rows[0].key == old(rows[0].key)
    terminates
{
    let prior = rows[0].key
    rows[index] = Pair { key: 71, value: PairValue { small: 9, wide: -8 } }
    proof { assert rows[0].key == prior }
}

function store_same(rows: &mutable Slice<Pair>, index: UnsignedWord) -> ()
    effects { read(rows), write(rows) }
    requires index < rows.len
    ensures rows[index].key == old(rows[index].key)
        and rows[index].value.wide == old(rows[index].value.wide)
    terminates
{ rows[index] = rows[index] }

function preserve_unread(rows: &mutable Slice<Pair>, target: UnsignedWord, other: UnsignedWord)
    -> () effects { write(rows) }
    requires target < rows.len and other < rows.len and target != other
    ensures rows[other].key == old(rows[other].key)
        and rows[other].value.wide == old(rows[other].value.wide)
    terminates
{
    rows[target] = Pair { key: 11, value: PairValue { small: 3, wide: -8 } }
    if target < other {
        proof { assert rows[other].key == old(rows[other].key) }
    }
}

function update(rows: &mutable Slice<Pair>, key: Int16, value: Int32) -> ()
    effects { read(rows), write(rows) }
    requires rows.len >= 3
    ensures rows[2].key == key and rows[2].value.wide == value
        and rows[0].value.wide == old(rows[0].value.wide)
    terminates
{
    let before = rows[0].value.wide
    let previous = key_at(&rows[1..3], 1)
    proof { assert previous == rows[2].key }
    store(&mutable rows[1..3], key, value)
    proof { assert rows[2].value.small == 7 }
    proof { assert rows[0].value.wide == before }
}

function main() -> UInt8 {
    let mutable rows: [Pair; 3] = [Pair { key: 8, value: PairValue { small: 2, wide: -6 } }; 3]
    update(&mutable rows, -9, -50000)
    if rows[0].value.wide == -6 and rows[2].key == -9 and rows[2].value.wide == -50000 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_check_record_fields_across_subviews_and_stores() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("record-fields");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"record-fields\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, RECORD_FIELDS).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, RECORD_FIELDS).unwrap();
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/record-fields"),
        )));
        for (before, after) in [
            ("requires index < rows.len", "requires index <= rows.len"),
            ("small: 7, wide: value", "small: 8, wide: value"),
            ("index == 1", "index <= 1"),
            ("and target != other", ""),
            (
                "rows[index] = rows[index]",
                "rows[index] = Pair { key: 3, value: PairValue { small: 7, wide: 9 } }",
            ),
            ("store(&mutable rows[1..3]", "store(&mutable rows[0..2]"),
        ] {
            fs::write(&entry, RECORD_FIELDS.replace(before, after)).unwrap();
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &run(compiler, args),
                    "source verification failed",
                    args.contains(&"--replay-only"),
                );
            }
        }
    }
}

const INTEGER_MAP: &str = r#"
function put(rows: &mutable Slice<M.MapEntry<Int16, Int32>>, key: Int16, value: Int32)
    -> UnsignedWord imports M = Map effects { read(rows), write(rows) }
    requires rows.len == 4
    ensures result < 3 and rows[1 + result].key == key and rows[1 + result].value == value
    terminates
{
    let changed = M.insert_integers<Int16, Int32>(&mutable rows[1..4], 2, key, value)
    proof { assert changed.stored }
    proof { assert changed.index < 3 }
    proof { assert rows[1 + changed.index].key == key }
    proof { assert rows[1 + changed.index].value == value }
    changed.index
}

function read_back(rows: &Slice<M.MapEntry<Int16, Int32>>, used: UnsignedWord, key: Int16)
    -> Int32 imports M = Map effects { read(rows) }
    terminates
{
    match M.lookup_integers<Int16, Int32>(rows, used, key) {
        Some(found) => {
            proof { assert found.index < rows.len }
            proof { assert rows[found.index].key == key and rows[found.index].value == found.value }
            found.value
        },
        None => 0,
    }
}

function check_full(rows: &mutable Slice<M.MapEntry<Int16, Int32>>)
    -> Bool imports M = Map effects { read(rows), write(rows) }
    requires rows.len == 4
{
    let full = M.insert_integers<Int16, Int32>(&mutable rows[1..4], 3, -4, -8)
    full.stored and full.index == 0 and rows[1].value == -8
}

function check_rejection(rows: &mutable Slice<M.MapEntry<Int16, Int32>>, used: UnsignedWord, key: Int16)
    -> Bool imports M = Map effects { read(rows), write(rows) }
    requires rows.len == 4
{
    let changed = M.insert_integers<Int16, Int32>(&mutable rows[1..4], used, key, -99)
    changed.stored == false and rows[1].value == -8
}

function check_other_specialization() -> Bool imports M = Map {
    let narrow: [M.MapEntry<UInt8, UInt16>; 1] = [M.MapEntry { key: 2, value: 417 }]
    match M.lookup_integers<UInt8, UInt16>(&narrow, 1, 2) {
        Some(found) => found.index == 0 and found.value == 417,
        None => false,
    }
}

function main() -> UInt8 imports M = Map {
    let mutable rows: [M.MapEntry<Int16, Int32>; 4] = [
        M.MapEntry { key: 9, value: 93 },
        M.MapEntry { key: -4, value: -11 },
        M.MapEntry { key: -4, value: -22 },
        M.MapEntry { key: 0, value: 0 },
    ]
    if put(&mutable rows, -4, -77) != 0 or read_back(&rows[1..4], 2, -4) != -77 { return 1 }
    if rows[0].value != 93 or rows[2].value != -22 { return 2 }
    if put(&mutable rows, -7, -45) != 2 or read_back(&rows[1..4], 3, -7) != -45 { return 3 }
    if check_full(&mutable rows) == false { return 4 }
    if check_rejection(&mutable rows, 3, -9) == false or check_rejection(&mutable rows, 4, -4) == false { return 5 }
    if check_other_specialization() { 0 } else { 6 }
}
"#;

#[test]
fn both_compilers_replay_integer_map_associations_with_nonzero_subviews() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("integer-map");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "integer-map" {
    requires Map from "truss/collections/map" version "1.0.0"
    bind Map to provider "truss/collections/map/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), INTEGER_MAP).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/integer-map"),
        )));
    }

    let author = copy_inline_map_author(&package);
    let provider = author.join("inline_map.truss");
    let original = fs::read_to_string(&provider).unwrap();
    let evidence = author.join("package.proof");
    let published = fs::read(&evidence).unwrap();
    for compiler in [c0, c1.as_path()] {
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", "update"]),
        ));
        assert_eq!(fs::read(&evidence).unwrap(), published);
    }
    for (before, after, operation) in [
        ("value: entries[index].value", "value: 0", "lookup_integers"),
        (
            "if used == entries.len { return failure }",
            "if used >= 0 { return failure }",
            "insert_integers",
        ),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(changed, original);
        fs::write(&provider, changed).unwrap();
        for compiler in [c0, c1.as_path()] {
            assert_inline_map_update_rejected(compiler, &author, operation);
        }
    }
}

const SOURCE: &str = r#"
record Payload { first: UInt8, second: UInt16 }
enum Phase { Queued, Active, Done }

function check_enum_keys() -> Bool imports M = Map {
    let mutable entries: [M.MapEntry<Phase, Payload>; 2] = [
        M.MapEntry { key: Active, value: Payload { first: 11, second: 1100 } },
        M.MapEntry { key: Active, value: Payload { first: 22, second: 2200 } },
    ]
    let changed = M.insert<Phase, Payload>(&mutable entries, 2, Active, Payload { first: 33, second: 3300 })
    if changed.stored == false or changed.replaced == false or changed.index != 0 or changed.length != 2 {
        return false
    }
    if entries[1].value.first != 22 or entries[1].value.second != 2200 { return false }
    match M.find<Phase, Payload>(&entries, 2, Active) {
        Some(index) => if index != 0 { return false },
        None => { return false },
    }
    let mutable empty: [M.MapEntry<Phase, Payload>; 0] = []
    let rejected = M.insert<Phase, Payload>(&mutable empty, 0, Queued, Payload { first: 44, second: 4400 })
    if rejected.stored or rejected.length != 0 { return false }
    match M.lookup<Phase, Payload>(&entries, 2, Active) {
        Some(value) => value.first == 33 and value.second == 3300,
        None => false,
    }
}

function check_bool_keys() -> Bool imports M = Map {
    let entries: [M.MapEntry<Bool, UInt64>; 3] = [
        M.MapEntry { key: false, value: 17 },
        M.MapEntry { key: true, value: 18 },
        M.MapEntry { key: true, value: 19 },
    ]
    match M.find<Bool, UInt64>(&entries, 3, true) {
        Some(index) => if index != 1 { return false },
        None => { return false },
    }
    match M.find<Bool, UInt64>(&entries, 1, true) {
        Some(_) => false,
        None => true,
    }
}

function report_change(change: M.MapInsertion) -> () imports M = Map effects { write_stdout } {
    write_byte(if change.stored { 1 } else { 0 });
    write_byte(if change.replaced { 1 } else { 0 });
    write_byte(UInt8(change.length));
    write_byte(UInt8(change.index));
}

function main() -> UInt8 imports M = Map effects { read_stdin, write_stdout } {
    if check_enum_keys() == false or check_bool_keys() == false { return 1 }
    let mutable entries: [M.MapEntry<Int16, Payload>; 6] = [
        M.MapEntry { key: 0, value: Payload { first: 0, second: 0 } }; 6
    ]
    let mutable used: UnsignedWord = 0
    while true {
        let operation = read_byte()
        if operation == 256 { return 0 }
        let key = Int16(read_byte()) - 8
        let payload = Payload { first: UInt8(read_byte()), second: UInt16(read_byte()) * 257 }
        if operation == 1 {
            match M.find<Int16, Payload>(&entries, used, key) {
                Some(index) => {
                    match M.lookup<Int16, Payload>(&entries, used, key) {
                        Some(value) => {
                            write_byte(1);
                            write_byte(UInt8(index));
                            write_byte(value.first);
                            write_byte(UInt8(value.second / 256));
                            write_byte(UInt8(value.second modulo 256));
                        },
                        None => { return 2 },
                    }
                },
                None => {
                    match M.lookup<Int16, Payload>(&entries, used, key) {
                        Some(_) => { return 3 },
                        None => { write_byte(0) },
                    }
                },
            }
        } else {
            let length = if operation == 2 { 7 } else { used }
            let change = M.insert<Int16, Payload>(&mutable entries, length, key, payload)
            report_change(change);
            if change.stored { used = change.length }
        }
    }
    0
}
"#;

fn append_case(
    input: &mut Vec<u8>,
    expected: &mut Vec<u8>,
    entries: &mut Vec<(u8, [u8; 2])>,
    case: [u8; 4],
) {
    input.extend(case);
    let [operation, key, first, second] = case;
    let index = entries.iter().position(|&(existing, _)| existing == key);
    match operation {
        1 => {
            if let Some(index) = index {
                let [first, second] = entries[index].1;
                expected.extend([1, index as u8, first, second, second]);
            } else {
                expected.push(0);
            }
        }
        2 => expected.extend([0, 0, 7, 0]),
        _ => {
            if let Some(index) = index {
                entries[index].1 = [first, second];
                expected.extend([1, 1, entries.len() as u8, index as u8]);
            } else if entries.len() == 6 {
                expected.extend([0, 0, 6, 0]);
            } else {
                let index = entries.len();
                entries.push((key, [first, second]));
                expected.extend([1, 0, entries.len() as u8, index as u8]);
            }
        }
    }
}

#[test]
fn both_compilers_check_generic_map_specializations_and_match_a_reference() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("typed-map");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "typed-map" {
    requires Map from "truss/collections/map" version "1.0.0"
    bind Map to provider "truss/collections/map/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let (mut input, mut expected, mut reference) = (Vec::new(), Vec::new(), Vec::new());
    for key in 0..12 {
        append_case(
            &mut input,
            &mut expected,
            &mut reference,
            [0, key, key * 7, key * 13],
        );
    }
    for key in 0..12 {
        append_case(
            &mut input,
            &mut expected,
            &mut reference,
            [0, key, 190 - key, 191 + key],
        );
        append_case(
            &mut input,
            &mut expected,
            &mut reference,
            [2, key, 255, 255],
        );
        append_case(&mut input, &mut expected, &mut reference, [1, key, 0, 0]);
    }
    let mut state = 947_587_487_u32;
    for _ in 0..512 {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let [first, second, key, control] = state.to_le_bytes();
        append_case(
            &mut input,
            &mut expected,
            &mut reference,
            [control % 3, key % 16, first, second],
        );
    }
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, args: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/typed-map");
        let actual = succeed(fixture.compile(&image, &input));
        assert_eq!(actual.len(), expected.len(), "{}", compiler.display());
        if let Some(index) = actual
            .iter()
            .zip(&expected)
            .position(|(left, right)| left != right)
        {
            panic!(
                "{} differed at byte {index}: {} != {}",
                compiler.display(),
                actual[index],
                expected[index]
            );
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for bad in [
        r#"
record Key { id: UInt8 }
function main() -> UInt8 imports M = Map {
    let key = Key { id: 0 }
    let entries: [M.MapEntry<Key, UInt8>; 1] = [M.MapEntry { key: key, value: 3 }]
    match M.find<Key, UInt8>(&entries, 1, key) { Some(_) => 0, None => 1 }
}
"#,
        r#"
function main() -> UInt8 imports M = Map {
    let entries: [M.MapEntry<UInt8, ByteRegion>; 0] = []
    match M.find<UInt8, ByteRegion>(&entries, 0, 0) { Some(_) => 0, None => 1 }
}
"#,
    ] {
        fs::write(&entry, bad).unwrap();
        for compiler in compilers {
            let failure = invoke(compiler, &["check"]);
            assert!(
                !failure.status.success(),
                "{} accepted invalid map specialization",
                compiler.display()
            );
        }
    }
    for (key_type, expression) in [
        ("Phase", "rows[0].key <= rows[0].key"),
        ("Phase", "rows[0].key + 0 == rows[0].key"),
        ("Phase", "rows[0].key == other"),
        ("Bool", "rows[0].key <= rows[0].key"),
        ("Bool", "rows[0].key + 0 == rows[0].key"),
    ] {
        let invalid = format!(
            r#"
enum Phase {{ First, Last }}
enum Other {{ Ready, Done }}
record Row {{ key: {key_type} }}
function invalid(rows: &Slice<Row>, other: Other) -> Bool
    effects {{ read(rows) }}
    requires rows.len == 1
    ensures {expression}
{{ true }}
function main() -> UInt8 {{ 0 }}
"#
        );
        fs::write(&entry, invalid).unwrap();
        for (stage, compiler) in compilers.into_iter().enumerate() {
            let output = invoke(compiler, &["check", "--diagnostic-format=json"]);
            let expected = if stage == 0 {
                "\"code\":\"source.elaboration\""
            } else {
                "\"code\":\"source.11\""
            };
            assert_rejected(&output, &[expected]);
        }
    }
    fs::write(entry, SOURCE).unwrap();
    let author = copy_inline_map_author(&package);
    let provider = author.join("inline_map.truss");
    let source = fs::read_to_string(&provider).unwrap();
    for (from, to, operation) in [
        ("return Some(index)", "return Some(used)", "find"),
        (
            "if entries[index].key == key { return Some(index) }",
            "if entries[index].key != key { return Some(index) }",
            "find",
        ),
        (
            "entries[used] = MapEntry { key: key, value: value }",
            "entries[used] = MapEntry { key: key, value: entries[used].value }",
            "insert",
        ),
        (
            "if used == entries.len { return failure }",
            "if used == entries.len { if used > 0 { entries[0] = MapEntry { key: key, value: value } }; return failure }",
            "insert",
        ),
    ] {
        assert_eq!(source.matches(from).count(), 2);
        let (before, after) = source.rsplit_once(from).unwrap();
        let bad = format!("{before}{to}{after}");
        fs::write(&provider, bad).unwrap();
        for compiler in compilers {
            assert_inline_map_update_rejected(compiler, &author, operation);
        }
    }
    fs::write(&provider, source).unwrap();
    let contract = author.join("packages/truss/collections/map/1.0.0/map.truss");
    let definition = fs::read_to_string(&contract).unwrap();
    for invalid in [
        "entries[index].key < key",
        "entries[index].key + key == key",
    ] {
        let changed = definition.replacen("entries[index].key == key", invalid, 1);
        assert_ne!(changed, definition);
        fs::write(&contract, changed).unwrap();
        succeed(provider_cli(&author, "lock", &["--offline".as_ref()]));
        for compiler in compilers {
            assert_inline_map_update_rejected(compiler, &author, "find");
        }
    }
}

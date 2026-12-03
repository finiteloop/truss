use super::*;

const CLIENT: &str = r#"
function replace(rows: &mutable Slice<M.MapEntry<Int16, Int32>>, key: Int16, other: UnsignedWord)
    -> M.MapInsertion imports M = Map effects { read(rows), write(rows) }
    requires other < rows.len
    ensures if result.stored and other != result.index {
        rows[other].key == old(rows[other].key) and rows[other].value == old(rows[other].value)
    } else { true }
    terminates
{
    let changed = M.insert_integers<Int16, Int32>(rows, rows.len, key, -91)
    if changed.stored {
        if other < changed.index {
            proof { assert rows[other].key == old(rows[other].key) }
            proof { assert rows[other].value == old(rows[other].value) }
        }
        if changed.index < other {
            proof { assert rows[other].key == old(rows[other].key) }
            proof { assert rows[other].value == old(rows[other].value) }
        }
    }
    changed
}

function write_first(input: &mutable Slice<Int16>) -> () effects { write(input) }
    requires input.len >= 2
    ensures same_elements_except(input, 0)
    terminates
{ input[0] = -4 }

function write_subview(input: &mutable Slice<Int16>) -> Int16 effects { read(input), write(input) }
    requires input.len == 3
    ensures result == old(input[2])
    terminates
{
    write_first(&mutable input[1..3])
    input[2]
}

record Payload { short: UInt8, wide: Int32 }

function generic_replace(rows: &mutable Slice<M.MapEntry<UInt16, Payload>>) -> Bool
    imports M = Map effects { read(rows), write(rows) }
    requires rows.len == 2
    terminates
{
    let changed = M.insert<UInt16, Payload>(rows, 2, 77, Payload { short: 3, wide: -71 })
    if changed.stored == false or changed.index != 0 { return false }
    proof { assert rows[1].value.short == old(rows[1].value.short) }
    proof { assert rows[1].value.wide == old(rows[1].value.wide) }
    rows[0].value.wide == -71 and rows[1].value.wide == 532
}

function main() -> UInt8 imports M = Map {
    let mutable rows: [M.MapEntry<Int16, Int32>; 4] = [
        M.MapEntry { key: -4, value: -99 },
        M.MapEntry { key: 9, value: 44 },
        M.MapEntry { key: -4, value: -22 },
        M.MapEntry { key: -4, value: -33 },
    ]
    let changed = replace(&mutable rows[1..4], -4, 2)
    if changed.stored == false or changed.index != 1 or rows[0].value != -99
        or rows[1].value != 44 or rows[2].value != -91 or rows[3].value != -33 { return 1 }
    let mutable words: [Int16; 3] = [2, 5, 11]
    if write_subview(&mutable words) != 11 or words[0] != 2 or words[1] != -4 { return 2 }
    let mutable generic: [M.MapEntry<UInt16, Payload>; 2] = [
        M.MapEntry { key: 77, value: Payload { short: 4, wide: 431 } },
        M.MapEntry { key: 78, value: Payload { short: 5, wide: 532 } },
    ]
    if generic_replace(&mutable generic) { 0 } else { 3 }
}
"#;

#[test]
fn both_compilers_replay_the_map_frame_and_reject_an_unrelated_write() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("map-frame");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "map-frame" {
    requires Map from "truss/collections/map" version "1.0.0"
    bind Map to provider "truss/collections/map/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, CLIENT).unwrap();
    compiler_package::copy_dependencies(&package);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/map-frame"),
        )));
        for (before, after) in [
            (
                "same_elements_except(input, 0)",
                "same_elements_except(input, input.len)",
            ),
            (
                "ensures result == old(input[2])",
                "ensures result == old(input[1])",
            ),
        ] {
            fs::write(&entry, CLIENT.replace(before, after)).unwrap();
            assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
        }
        fs::write(&entry, CLIENT).unwrap();
    }
    let author = super::map::copy_inline_map_author(&package);
    let provider = author.join("inline_map.truss");
    let original = fs::read_to_string(&provider).unwrap();
    let changed = original.replacen(
        "                entries[index] = MapEntry { key: key, value: value }",
        "                if index + 1 < used {\n                    let neighbor = entries[index + 1]\n                    entries[index + 1] = MapEntry { key: neighbor.key, value: value }\n                }\n                entries[index] = MapEntry { key: key, value: value }",
        1,
    );
    assert_ne!(changed, original);
    fs::write(&provider, &changed).unwrap();
    for compiler in [c0, c1.as_path()] {
        super::map::assert_inline_map_update_rejected(compiler, &author, "insert_integers");
    }

    // Verify the extra write against a synthetic contract to isolate the frame law.
    let source =
        fs::read_to_string(author.join("packages/truss/collections/map/1.0.0/map.truss")).unwrap();
    let without_frame = source.replacen(
        "                    and same_elements_except(entries, result.index)\n",
        "",
        1,
    );
    assert_ne!(without_frame, source);
    for (name, filename, source) in [
        ("map", "map.truss", &without_frame),
        ("inline-map", "inline_map.truss", &changed),
    ] {
        let dependency = package.join("packages/fixtures").join(name).join("1.0.0");
        fs::create_dir_all(&dependency).unwrap();
        fs::write(
            dependency.join("package.truss"),
            format!("package \"fixtures/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(dependency.join(filename), source).unwrap();
    }
    let manifest = package.join("package.truss");
    let authored = fs::read_to_string(&manifest).unwrap();
    fs::write(
        manifest,
        authored
            .replace("truss/collections/map/inline", "fixtures/inline-map")
            .replace("truss/collections/map", "fixtures/map"),
    )
    .unwrap();
    fs::write(
        entry,
        r#"
function main() -> UInt8 imports M = Map {
    let mutable rows: [M.MapEntry<Int16, Int32>; 2] = [M.MapEntry { key: 1, value: 4 }; 2]
    let change = M.insert_integers<Int16, Int32>(&mutable rows, 2, 1, 5)
    if change.stored { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeed(run(c0, &["lock"]));
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["check"]));
    }
}

#[test]
fn both_compilers_compose_an_except_frame_from_callee_ranges() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("frame-except");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "frame-except" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function set_at(values: &mutable Slice<UInt64>, at: UInt64) -> ()
    effects { write(values) }
    requires at < values.len
    ensures same_elements_range(values, old(values), 0, at)
        and same_elements_range(values, old(values), to_natural(at) + 1, values.len - to_natural(at) - 1)
    terminates
{
    values[at] = 17
}

function relay(values: &mutable Slice<UInt64>, at: UInt64) -> ()
    effects { write(values) }
    requires at < values.len
    ensures same_elements_except(values, at)
    terminates
{
    set_at(values, at)
}

function main() -> UInt8 {
    let mutable values: [UInt64; 3] = [8, 9, 10]
    relay(&mutable values, 1)
    if values[0] == 8 and values[1] == 17 and values[2] == 10 { 0 } else { 1 }
}
"#;
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, source).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/frame-except"),
        )));
        fs::write(
            &entry,
            source.replace("set_at(values, at)", "set_at(values, 0)"),
        )
        .unwrap();
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
    }
}

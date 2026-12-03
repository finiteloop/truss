use super::*;
use std::os::unix::process::ExitStatusExt;

#[test]
fn returned_storage_point_reads_its_witness_after_moving_the_input() {
    let source = r#"
record Row { key: UInt64 }
record Table { rows: Storage<Row> }
enum Update { Added(Table, UInt64), Missing(Storage<Row>) }

function append(rows: Storage<Row>, key: UInt64) -> Update
    requires rows.len < rows.capacity
    ensures match result {
        Added(table, index) => if index < table.rows.len {
            table.rows[index].key == key and index == old(rows.len)
        } else { false },
        Missing(_) => false,
    }
    terminates
{
    let mutable updated = rows
    let index = updated.len
    let stored = initialize_next(updated, Row { key: key })
    proof { assert stored }
    Added(Table { rows: updated }, index)
}

function main() -> UInt8 effects { host_io } {
    let rows = match allocate<Row>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    match append(rows, 73) {
        Added(table, index) => {
            let actual = table.rows
            defer release_storage(actual)
            if actual.len == 1 and index == 0 and actual[index].key == 73 { 0 } else { 2 }
        },
        Missing(owner) => { release_storage(owner); 3 },
    }
}
"#;
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("owned-result-storage");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"owned-result-storage\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for (compiler, rejection) in [
        (
            Path::new(env!("CARGO_BIN_EXE_truss")),
            "proof references unavailable local",
        ),
        (stage_one.as_path(), "may be uninitialized after a move"),
    ] {
        fs::write(&entry, source).unwrap();
        for args in [&["lock"][..], &["build"], &["check", "--replay-only"]] {
            succeed(invoke(compiler, args));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/owned-result-storage"),
        )));
        fs::remove_dir_all(package.join("build")).unwrap();

        let invalid = source.replace(
            "table.rows[index].key == key",
            "table.rows[rows.len].key == key",
        );
        fs::write(&entry, invalid).unwrap();
        succeed(invoke(compiler, &["lock"]));
        assert_rejected(&invoke(compiler, &["check"]), &[rejection]);
    }
}

const RECORD_STORAGE: &str = r#"
record Entry { key: UInt8, value: UInt16 }

function fill(first: &mutable Slice<Entry>, second: &mutable Slice<Entry>) -> ()
    effects { write(first), write(second) }
    requires first.len > 0 and second.len > 0
    terminates
{
    first[0] = Entry { key: 10, value: 1000 }
    second[0] = Entry { key: 20, value: 2000 }
}

function split(entries: &mutable Slice<Entry>, middle: UnsignedWord, end: UnsignedWord) -> ()
    effects { write(entries) }
    requires middle > 0 and middle < end and end <= entries.len
    terminates
{
    fill(&mutable entries[0..middle], &mutable entries[middle..end])
}

function read(entries: &Slice<Entry>, at: UnsignedWord) -> Entry
    effects { read(entries) }
    requires at < entries.len
    terminates
{
    entries[at]
}

function main() -> UInt8 {
    let mutable entries: [Entry; 4] = [
        Entry { key: 1, value: 100 }, Entry { key: 2, value: 200 },
        Entry { key: 3, value: 300 }, Entry { key: 4, value: 400 },
    ]
    let repeated: [Entry; 2] = [Entry { key: 7, value: 700 }; 2]
    let copied = read(&entries, 2)
    split(&mutable entries, 2, 4)
    if copied.key != 3 or copied.value != 300 { return 1 }
    if entries[0].key != 10 or entries[0].value != 1000 { return 2 }
    if entries[1].key != 2 or entries[1].value != 200 { return 3 }
    if entries[2].key != 20 or entries[2].value != 2000 { return 4 }
    if entries[3].key != 4 or entries[3].value != 400 { return 5 }
    if repeated[0].key != 7 or repeated[1].value != 700 { return 6 }
    0
}
"#;

#[test]
fn both_compilers_check_record_slice_layout_and_exclusive_ranges() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("record-storage");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"record-storage\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, RECORD_STORAGE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, action: &str| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(invoke(compiler, "run"));
    }

    let overlap =
        RECORD_STORAGE.replace("&mutable entries[middle..end]", "&mutable entries[0..end]");
    fs::write(&entry, overlap).unwrap();
    for compiler in compilers {
        let output = invoke(compiler, "check");
        assert!(
            !output.status.success(),
            "{} accepted overlapping borrows",
            compiler.display()
        );
    }
}

#[test]
fn both_compilers_guard_a_record_store_before_evaluating_its_value() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let source = r#"
record Entry { key: UInt8, value: UInt16 }

external function receive(descriptor: UInt32, data: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(data) } = "read"
external function send(descriptor: UInt32, data: &Slice<UInt8>) -> UnsignedWord
    effects { host_io, read(data) } = "write"

function read_index() -> UnsignedWord effects { host_io } {
    let mutable index: [UInt8; 1] = [0]
    if receive(0, &mutable index) != 1 { return 255 }
    let logged = send(1, &"I")
    UnsignedWord(index[0])
}

function make_entry() -> Entry effects { host_io } {
    let logged = send(1, &"R")
    Entry { key: 10, value: 1000 }
}

function change(entries: &mutable Slice<Entry>) -> () effects { host_io, write(entries) } {
    entries[read_index()] = make_entry()
}

function main() -> UInt8 effects { host_io } {
    let mutable entries: [Entry; 2] = [Entry { key: 0, value: 0 }; 2]
    change(&mutable entries)
    if entries[0].key == 0 and entries[1].value == 1000 { 0 } else { 1 }
}
"#;
    let package = fixture.0.join("guarded-record-store");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"guarded-record-store\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let rust_image = fixture.0.join("record-store-rust");
    fixture.bootstrap(&package, &rust_image);
    let truss_image = succeed(fixture.compile(&stage_one, source.as_bytes()));
    let truss_image = fixture.save_executable(&truss_image, "record-store-truss");
    for image in [rust_image, truss_image] {
        assert_eq!(succeed(fixture.compile(&image, &[1])), b"IR");
        let invalid = fixture.compile(&image, &[2]);
        assert_eq!(invalid.status.signal(), Some(5), "{invalid:?}");
        assert_eq!(invalid.stdout, b"I");
    }
}

const TYPED_HEAP: &str = r#"
record Row { tag: UInt8, sequence: UInt64, balance: Int64 }

function reserve_rows(count: UnsignedWord) -> Result<Storage<Row>, AllocationError>
    effects { host_io }
    ensures match result { Success(rows) => rows.len == 0 and rows.capacity == count, Error(_) => true }
{ allocate<Row>(count) }

function get(rows: &Slice<Row>, index: UnsignedWord) -> Row
    effects { read(rows) }
    requires index < rows.len
    terminates
{ rows[index] }

function put(rows: &mutable Slice<Row>, index: UnsignedWord, value: Row) -> ()
    effects { write(rows) }
    requires index < rows.len
    terminates
{ rows[index] = value }

function append_byte(storage: Storage<UInt8>, value: UInt8) -> Storage<UInt8>
    ensures result.capacity == old(storage.capacity) and if old(storage.len) < old(storage.capacity) {
        result.len == old(storage.len) + 1 and result[old(storage.len)] == value
    } else {
        result.len == old(storage.len)
    }
    terminates
{
    let mutable next = storage
    initialize_next(next, value);
    next
}

function exercise() -> Result<UInt8, AllocationError> effects { host_io } {
    let mutable table = try reserve_rows(2)
    defer release_storage(table)
    let mutable empty = try allocate<UInt8>(0)
    defer release_storage(empty)
    if initialize_next(empty, 7) or empty.len != 0 or empty.capacity != 0 { return Success(1) }
    if table.len != 0 or table.capacity != 2 { return Success(2) }
    if initialize_next(table, Row { tag: 5, sequence: 17, balance: -19 }) == false { return Success(3) }
    if initialize_next(table, Row { tag: 7, sequence: 23, balance: -29 }) == false { return Success(4) }
    if initialize_next(table, Row { tag: 9, sequence: 31, balance: -37 }) or table.len != 2 { return Success(5) }
    put(&mutable table, 1, Row { tag: 11, sequence: 41, balance: -43 })
    let first = get(&table, 0)
    let second = get(&table, 1)
    if first.tag != 5 or first.sequence != 17 or first.balance != -19 { return Success(6) }
    if second.tag != 11 or second.sequence != 41 or second.balance != -43 { return Success(7) }
    let raw = try allocate<UInt8>(1)
    let bytes = append_byte(raw, 99)
    defer release_storage(bytes)
    Success(0)
}

function main() -> UInt8 effects { host_io } {
    match reserve_rows(18446744073709551615) {
        Success(owner) => { release_storage(owner); return 8 },
        Error(error) => match error { SizeOverflow => {}, OutOfMemory => { return 9 } },
    }
    match reserve_rows(384307168202282325) {
        Success(owner) => { release_storage(owner); return 10 },
        Error(error) => match error { SizeOverflow => { return 11 }, OutOfMemory => {} },
    }
    match exercise() { Success(status) => status, Error(_) => 12 }
}
"#;

#[test]
fn both_compilers_enforce_typed_heap_ownership_and_initialization() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("typed-heap");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"typed-heap\" {}\n").unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, TYPED_HEAP).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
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
        let image = package.join("build/aarch64-apple-darwin/typed-heap");
        succeed(fixture.compile(&image, &[]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
    }
    let storage = "    let mutable table = try reserve_rows(2)";
    for (before, text) in [
        (storage, "    let lost = try reserve_rows(1)\n"),
        (
            "    let mutable empty = try allocate<UInt8>(0)",
            "    release_storage(table)\n",
        ),
        (
            "    let first = get(&table, 0)",
            "    use_slice(&table, initialize_next(table, Row { tag: 5, sequence: 17, balance: -19 }))\n",
        ),
    ] {
        let bad = TYPED_HEAP.replace(before, &format!("{text}{before}"))
            + "\nfunction use_slice(rows: &Slice<Row>, appended: Bool) -> () {}\n";
        assert_ne!(bad.trim(), TYPED_HEAP.trim());
        fs::write(&entry, bad).unwrap();
        for compiler in compilers {
            let rejected = invoke(compiler, &["check"]);
            assert!(
                !rejected.status.success(),
                "{} accepted {text}",
                compiler.display()
            );
        }
    }

    let premature = TYPED_HEAP
        .replace(
            "    let mutable table = try reserve_rows(2)",
            "    let mutable table = try reserve_rows(2)\n    let first = unchecked_first(&table)",
        )
        .replace("    let first = get(&table, 0)", "")
        + "\nfunction unchecked_first(rows: &Slice<Row>) -> Row effects { read(rows) } { rows[0] }\n";
    fs::write(entry, premature).unwrap();
    for compiler in compilers {
        succeed(invoke(compiler, &["build"]));
        let image = package.join("build/aarch64-apple-darwin/typed-heap");
        let run = fixture.compile(&image, &[]);
        assert_eq!(
            run.status.signal(),
            Some(5),
            "{}: {run:?}",
            compiler.display()
        );
    }
}

#[test]
fn both_compilers_check_tagged_storage_initialization_width() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("storage-initialization-width");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"storage-initialization-width\" {}\n",
    )
    .unwrap();
    let source = r#"
record Entry {
    a: UInt64, b: UInt64, c: UInt64, d: UInt64,
    e: UInt64, f: UInt64, g: UInt64, h: UInt64,
}

function main() -> UInt8 effects { host_io } {
    let mutable slots = match allocate<Entry>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    defer release_storage(slots)
    let entry = Entry { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 }
    match try_initialize_next(slots, entry) {
        Success(_) => {},
        Error(_) => { return 2 },
    }
    let incoming = Entry { a: 2, b: 3, c: 4, d: 5, e: 6, f: 7, g: 8, h: 9 }
    match try_initialize_next(slots, incoming) {
        Success(_) => 3,
        Error(retained) => if retained.h == 9 and slots.len == 1 and slots[0].h == 8 { 0 } else { 4 },
    }
}
"#;
    let too_wide = source
        .replace("h: UInt64,", "h: UInt64, i: UInt64,")
        .replace("h: 8 }", "h: 8, i: 9 }")
        .replace("h: 9 }", "h: 9, i: 10 }");
    let entry = package.join("main.truss");
    let invoke = |compiler: &Path, action: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action),
        )
    };
    // Both native backends limit storage elements to eight words.
    for (compiler, diagnostic) in [
        (
            Path::new(env!("CARGO_BIN_EXE_truss")),
            "lowering main: invalid storage element extent",
        ),
        (
            self_hosted.as_path(),
            "invalid typed heap storage type or operation",
        ),
    ] {
        fs::write(&entry, source).unwrap();
        succeed(invoke(compiler, "lock"));
        succeed(invoke(compiler, "run"));
        fs::write(&entry, &too_wide).unwrap();
        assert_rejected(&invoke(compiler, "build"), &[diagnostic]);
    }
}

const OWNED_HEAP: &str = r#"
record Inner { payload: ByteRegion, identifier: UInt8 }
record Parcel { inner: Inner, sequence: UInt64 }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(region: ByteRegion) -> () effects { host_io } = "memory_unmap"

function fill(bytes: &mutable Slice<UInt8>, value: UInt8) -> ()
    effects { write(bytes) }
    requires bytes.len > 0
    terminates
{ bytes[0] = value }

function read(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) }
    requires bytes.len > 0
    terminates
{ bytes[0] }

function dispose(owner: Storage<Parcel>) -> () effects { host_io } {
    let mutable table = owner
    while table.len > 0 {
        match pop_initialized(table) {
            None => {},
            Some(parcel) => unmap(parcel.inner.payload),
        }
    }
    match release_empty_storage(table) {
        None => {},
        Some(nonempty) => dispose(nonempty),
    }
}

function return_original(original: ByteRegion, other: ByteRegion) -> ByteRegion
    effects { host_io }
    requires original.len == other.len
    ensures result.len == old(original.len)
        and same_bytes(result, 0, old(original), 0, old(original.len))
{
    let mutable table = match allocate<Parcel>(1) {
        Success(owner) => owner,
        Error(_) => { unmap(other); return original },
    }
    match try_initialize_next(table, Parcel {
        inner: Inner { payload: original, identifier: 11 }, sequence: 42,
    }) {
        Success(_) => {},
        Error(rejected) => {
            dispose(table);
            unmap(other);
            return rejected.inner.payload;
        },
    }
    match try_initialize_next(table, Parcel {
        inner: Inner { payload: other, identifier: 22 }, sequence: 84,
    }) {
        Success(_) => {},
        Error(rejected) => {
            let returned = rejected.inner.payload
            proof {
                assert rejected.inner.identifier == 22 and rejected.sequence == 84
                assert same_bytes(returned, 0, old(other), 0, old(other.len))
            }
            unmap(returned)
        },
    }
    let mutable still_live = match release_empty_storage(table) {
        Some(retained) => retained,
        None => { return map(0) },
    }
    let recovered_owner = match pop_initialized(still_live) {
        Some(recovered) => {
            proof { assert recovered.inner.identifier == 11 and recovered.sequence == 42 }
            recovered.inner.payload
        },
        None => { dispose(still_live); return map(0) },
    }
    dispose(still_live)
    recovered_owner
}

function main() -> UInt8 effects { host_io } {
    let mutable left = map(1)
    let mutable right = map(1)
    if left.len != 1 or right.len != 1 {
        unmap(left)
        unmap(right)
        return 1
    }
    fill(&mutable left, 65)
    fill(&mutable right, 66)
    let letter = return_original(left, right)
    let status: UInt8 = if letter.len != 1 { 2 } else if read(&letter) == 65 { 0 } else { 3 }
    unmap(letter)
    status
}
"#;

#[test]
fn both_compilers_prove_nested_owners_survive_full_storage_and_pop() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("owning-heap");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"owning-heap\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, OWNED_HEAP).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(provider_cli(&package, "build", &[]));
    let image = package.join("build/aarch64-apple-darwin/owning-heap");
    succeed(fixture.compile(&image, &[]));
    succeed(provider_cli(&package, "check", &["--replay-only".as_ref()]));

    let stage_one_action = |args: &[&str]| {
        Command::new(&stage_one)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    succeed(stage_one_action(&["build"]));
    succeed(fixture.compile(&image, &[]));
    succeed(stage_one_action(&["check", "--replay-only"]));

    for (before, after, diagnostic, stage_one_diagnostic) in [
        (
            "same_bytes(returned, 0, old(other), 0, old(other.len))",
            "same_bytes(returned, 0, old(original), 0, old(original.len))",
            "proof assertion is not established",
            "source verification failed to prove this assertion",
        ),
        (
            "    let mutable still_live = match release_empty_storage(table)",
            "    release_storage(table)\n    let mutable still_live = match release_empty_storage(table)",
            "release_storage requires copyable elements",
            "invalid typed heap storage type or operation",
        ),
        (
            "            recovered.inner.payload\n",
            "            unmap(recovered.inner.payload)\n            recovered.inner.payload\n",
            "owned field may have already moved",
            "may be uninitialized after a move",
        ),
    ] {
        assert!(OWNED_HEAP.contains(before), "{before}");
        fs::write(&entry, OWNED_HEAP.replace(before, after)).unwrap();
        let result = provider_cli(&package, "check", &[]);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.contains(diagnostic),
            "{error}"
        );
        let result = stage_one_action(&["check"]);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.contains(stage_one_diagnostic),
            "{error}"
        );
    }
}

const CHECKED_TYPED_HEAP_IMAGE: &str = r#"
record Entry { first: UInt8, second: UInt16, third: UInt32 }

function load(rows: &Slice<Entry>, index: UnsignedWord) -> Entry effects { read(rows) } {
    rows[index]
}
function store(rows: &mutable Slice<Entry>, index: UnsignedWord, entry: Entry) -> () effects { write(rows) } {
    rows[index] = entry
}

function main() -> UInt8 effects { host_io } {
    let mutable table = match allocate<Entry>(2) {
        Success(owner) => owner,
        Error(_) => { return 10 },
    }
    defer release_storage(table)
    if table.len != 0 or table.capacity != 2 { return 1 }
    let mutable counts = match allocate<UInt16>(1) {
        Success(owner) => owner,
        Error(_) => { return 11 },
    }
    defer release_storage(counts)
    if initialize_next(counts, 177) == false { return 2 }
    if initialize_next(table, Entry { first: 17, second: 259, third: 300019 }) == false { return 3 }
    if initialize_next(table, Entry { first: 26, second: 461, third: 600031 }) == false { return 4 }
    if initialize_next(table, Entry { first: 99, second: 888, third: 777 }) { return 5 }
    store(&mutable table, 1, Entry { first: 38, second: 797, third: 800051 })
    let row = load(&table, 1)
    if row.first == 38 and row.second == 797 and row.third == 800051 { 0 } else { 6 }
}
"#;

#[test]
fn closed_heap_verifier_checks_typed_slots_and_rejects_a_spare_capacity_read() {
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("typed-heap-image");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"typed-heap-image\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), CHECKED_TYPED_HEAP_IMAGE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let build = |compiler: &Path, image: &Path| {
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "--output"])
                .arg(image)
                .output()
                .unwrap(),
        );
    };
    let verify = |image: &Path| {
        provider_cli(
            &package,
            "verify",
            &["--heap".as_ref(), "--image".as_ref(), image.as_os_str()],
        )
    };
    let approved = fixture.0.join("approved-typed-heap");
    build(&stage_one, &approved);
    assert_eq!(succeed(fixture.compile(&approved, &[])), b"");
    let report = String::from_utf8(succeed(verify(&approved))).unwrap();
    for line in [
        "verified 3 closed linked heap scenarios",
        "checked 5 typed heap element accesses",
        "scenario all allocations succeed, 2 mapped, 2 released, exit 0",
        "scenario allocation request 1 fails, 0 mapped, 0 released, exit 10",
        "scenario allocation request 2 fails, 1 mapped, 1 released, exit 11",
    ] {
        assert!(report.lines().any(|actual| actual == line), "{report}");
    }

    let compiler_package = fixture.0.join("compiler");
    let encoder = compiler_package.join("record_storage.truss");
    let source = fs::read_to_string(&encoder).unwrap();
    let finish = "        a64_write(code, state, a64_immediate(A64_ADD_IMMEDIATE, 31, 31, 48))";
    assert_eq!(source.matches(finish).count(), 1);
    let spare_read = "        a64_write(code, state, a64_immediate(A64_LOAD, 13, 2, width))";
    fs::write(
        &encoder,
        source.replace(finish, &format!("{spare_read}\n{finish}")),
    )
    .unwrap();
    let changed_compiler = fixture.0.join("compiler-with-spare-read");
    fixture.bootstrap(&compiler_package, &changed_compiler);
    let changed = fixture.0.join("typed-heap-with-spare-read");
    build(&changed_compiler, &changed);
    let rejected = verify(&changed);
    let error = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        !rejected.status.success() && error.contains("typed heap access"),
        "{error}"
    );
}

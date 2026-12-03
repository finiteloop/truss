use super::*;

#[test]
fn both_compilers_return_wide_tagged_storage_values() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("wide-storage");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"wide-storage\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"record Wide {
    a: UInt64, b: UInt64, c: UInt64, d: UInt64,
    e: UInt64, f: UInt64, g: UInt64, h: UInt64,
}

function same(left: Wide, right: Wide) -> Bool {
    left.a == right.a and left.b == right.b and left.c == right.c and left.d == right.d
        and left.e == right.e and left.f == right.f and left.g == right.g and left.h == right.h
}

function main() -> UInt8 effects { host_io } {
    let mutable storage = match allocate<Wide>(1) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    let first = Wide { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 }
    let second = Wide { a: 9, b: 10, c: 11, d: 12, e: 13, f: 14, g: 15, h: 16 }
    let stored = match try_initialize_next(storage, first) {
        Success(_) => storage.len == 1,
        Error(_) => false,
    }
    let retained = match try_initialize_next(storage, second) {
        Success(_) => false,
        Error(value) => storage.len == 1 and same(value, second),
    }
    let popped = match pop_initialized(storage) {
        Some(value) => storage.len == 0 and same(value, first),
        None => false,
    }
    let empty = match pop_initialized(storage) {
        Some(_) => false,
        None => storage.len == 0,
    }
    release_storage(storage)
    if stored and retained and popped and empty { 0 } else { 2 }
}
"#,
    )
    .unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    succeed(command(bootstrap, &["lock"]));
    for compiler in [bootstrap, self_hosted.as_path()] {
        succeed(command(compiler, &["run"]));
    }
    let image = fixture.0.join("wide-storage-image");
    let image = image.to_str().unwrap();
    succeed(command(&self_hosted, &["build", "--output", image]));
    let report = String::from_utf8(succeed(command(
        bootstrap,
        &["verify", "--heap", "--image", image],
    )))
    .unwrap();
    assert!(report.contains("1 mapped, 1 released, exit 0"), "{report}");
    assert!(
        report.contains("checked 2 typed heap element accesses"),
        "{report}"
    );
    assert!(report.contains("0 mapped, 0 released, exit 1"), "{report}");
}

const SOURCE: &str = r#"
record Item { bytes: ByteRegion, marker: UInt16 }
record Parcel { item: Item }
record GrowthFailure<Element> { original: Storage<Element>, reason: AllocationError }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(region: ByteRegion) -> () effects { host_io } = "memory_unmap"

function close_empty<Element>(owner: Storage<Element>) -> () effects { host_io }
    requires owner.len == 0
{
    match release_empty_storage(owner) {
        None => {},
        Some(retained) => close_empty<Element>(retained),
    }
}

function grow<Element>(vector: Storage<Element>, minimum: UnsignedWord)
    -> Result<Storage<Element>, GrowthFailure<Element>> effects { host_io }
    ensures match result {
        Success(grown) => same_elements(grown, old(vector)),
        Error(failure) => same_elements(failure.original, old(vector)),
    }
{
    if minimum <= vector.capacity { return Success(vector) }
    let mutable original = vector
    let mutable grown = match allocate<Element>(minimum) {
        Success(next) => next,
        Error(reason) => { return Error(GrowthFailure { original: original, reason: reason }) },
    }
    let transferred = transfer_initialized(original, grown)
    proof { assert transferred }
    close_empty<Element>(original)
    Success(grown)
}

function unwrap_growth<Element>(vector: Storage<Element>, minimum: UnsignedWord)
    -> Storage<Element> effects { host_io }
    ensures same_elements(result, old(vector))
{
    match grow<Element>(vector, minimum) {
        Success(result) => result,
        Error(failure) => failure.original,
    }
}

function repeat_growth<Element>(vector: Storage<Element>, minimum: UnsignedWord)
    -> Storage<Element> effects { host_io }
    ensures same_elements(result, old(vector))
{
    let next = unwrap_growth<Element>(vector, minimum)
    unwrap_growth<Element>(next, 8)
}

function keep_parcels(vector: Storage<Parcel>) -> Storage<Parcel> effects { host_io }
    ensures same_elements(result, old(vector))
{
    vector
}

function append_then_pop(vector: Storage<UInt16>, destination: Storage<UInt16>)
    -> Storage<UInt16> effects { host_io }
    requires vector.len != 0 and destination.len == 1
        and to_natural(vector.len) + 1 <= destination.capacity
    ensures result.len == old(vector.len)
{
    let mutable original = vector
    let mutable shifted = destination
    let transferred = transfer_initialized(original, shifted)
    proof { assert transferred }
    pop_initialized(shifted);
    close_empty<UInt16>(original)
    shifted
}

function overwrite(words: &mutable Slice<UInt16>) -> () effects { write(words) }
    requires words.len != 0
    terminates
{
    words[0] = 99
}

function select(vector: Storage<UInt16>, keep: Bool) -> Result<Storage<UInt16>, Storage<UInt16>>
    requires vector.len != 0
    ensures match result {
        Success(kept) => same_elements(kept, old(vector)),
        Error(changed) => changed.len == old(vector.len),
    }
    terminates
{
    if keep { return Success(vector) }
    let mutable changed = vector
    overwrite(&mutable changed)
    Error(changed)
}

function check_selection(vector: Storage<UInt16>, keep: Bool) -> UInt8 effects { host_io }
    requires vector.len != 0
{
    match select(vector, keep) {
        Success(kept) => {
            proof { assert same_elements(kept, old(vector)) }
            release_storage(kept)
        },
        Error(changed) => release_storage(changed),
    }
    0
}

function exercise_scalars(minimum: UnsignedWord) -> Result<UInt8, AllocationError> effects { host_io } {
    let mutable original = try allocate<UInt16>(1)
    let appended = initialize_next(original, 13)
    proof { assert appended }
    let mutable grown = repeat_growth<UInt16>(original, minimum)
    let last = match pop_initialized(grown) { Some(word) => word, None => 0 }
    close_empty<UInt16>(grown)
    Success(if last == 13 { 0 } else { 1 })
}

function exercise_owners() -> Result<UInt8, AllocationError> effects { host_io } {
    let mutable original = try allocate<Parcel>(1)
    let parcel = Parcel { item: Item { bytes: map(1), marker: 832 } }
    let added = match try_initialize_next(original, parcel) {
        Success(_) => true,
        Error(retained) => { unmap(retained.item.bytes); false },
    }
    let mutable grown = unwrap_growth<Parcel>(keep_parcels(original), 4)
    let marker = match pop_initialized(grown) {
        Some(retained) => {
            let marker = retained.item.marker
            unmap(retained.item.bytes)
            marker
        },
        None => 0,
    }
    close_empty<Parcel>(grown)
    Success(if added and marker == 832 { 0 } else { 2 })
}

function exercise_selection() -> Result<UInt8, AllocationError> effects { host_io } {
    let mutable input = try allocate<UInt16>(1)
    let ready = initialize_next(input, 17)
    proof { assert ready }
    Success(check_selection(input, false))
}

function main() -> UInt8 effects { host_io } {
    match exercise_scalars(4) { Success(status) => { if status != 0 { return 1 } }, Error(_) => { return 2 } }
    match exercise_scalars(18446744073709551615) { Success(status) => { if status != 0 { return 3 } }, Error(_) => { return 4 } }
    match exercise_owners() { Success(status) => { if status != 0 { return 5 } }, Error(_) => { return 6 } }
    match exercise_selection() { Success(status) => status, Error(_) => 7 }
}
"#;

const SUBSTITUTE_PARCEL: &str = r#"    let mutable kept = vector
    match pop_initialized(kept) {
        None => {},
        Some(parcel) => {
            let marker = parcel.item.marker
            let previous = parcel.item.bytes
            let fresh = map(previous.len)
            let bytes = if previous.len != 0 and fresh.len == previous.len {
                unmap(previous)
                fresh
            } else {
                unmap(fresh)
                previous
            }
            let replaced = Parcel { item: Item { bytes: bytes, marker: marker } }
            let inserted = match try_initialize_next(kept, replaced) {
                Success(_) => true,
                Error(retained) => { unmap(retained.item.bytes); false },
            }
            proof { assert inserted }
        },
    }
    kept
}"#;

const INDEXED_STORES: &str = r#"
function clear_at(words: &mutable Slice<UInt64>, position: UInt64) -> UInt64
    effects { read(words), write(words) }
    requires position < words.len
    ensures result == old(words[position]) and words[position] == 0
    terminates
{
    let saved = words[position]
    words[position] = 0
    saved
}

function write_equal(words: &mutable Slice<UInt64>, at: UInt64, seen: UInt64, value: UInt64) -> ()
    effects { read(words), write(words) }
    requires at < words.len and seen < words.len and value == words[at]
    ensures words[seen] == old(words[seen]) and words[at] == old(words[at])
    terminates
{
    words[at] = value
}

function write_saved(words: &mutable Slice<UInt64>, first: UInt64, second: UInt64, seen: UInt64) -> UInt64
    effects { read(words), write(words) }
    requires first < second and second < words.len and seen < words.len
    ensures words[seen] == result
    terminates
{
    words[first] = 5
    words[second] = 8
    let watched = words[seen]
    let saved = words[first]
    words[first] = saved
    watched
}

function store_word(words: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> () effects { write(words) }
    requires at < words.len
    ensures words[at] == value
    terminates
{
    words[at] = value
}

function through_subslice(words: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> UInt64
    effects { read(words), write(words) }
    requires to_natural(at) + 1 < words.len
    ensures result == old(words[0]) and words[0] == result and words[at + 1] == value
    terminates
{
    let first = words[0]
    store_word(&mutable words[1..words.len], at, value)
    first
}

function store_byte(bytes: &mutable Slice<UInt8>, at: UInt64) -> () effects { write(bytes) }
    requires at < bytes.len
    ensures bytes[at] == 23
    terminates
{
    bytes[at] = 23
}

function store_signed(words: &mutable Slice<Int16>, at: UInt64) -> () effects { write(words) }
    requires at < words.len
    ensures words[at] == -2
    terminates
{
    words[at] = -2
}

function main() -> UInt8 {
    let mutable words: [UInt64; 4] = [17, 23, 39, 51]
    let saved = clear_at(&mutable words, 1)
    let first = through_subslice(&mutable words, 1, 81)
    write_equal(&mutable words, 2, 0, 81)
    let mutable bytes: [UInt8; 2] = [0; 2]
    store_byte(&mutable bytes, 1)
    let mutable signed: [Int16; 2] = [0; 2]
    store_signed(&mutable signed, 1)
    if saved == 23 and first == 17 and words[0] == 17 and words[1] == 0
        and words[2] == 81 and bytes[1] == 23 and signed[1] == -2 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_check_current_values_after_indexed_stores() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("indexed-stores");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"indexed-stores\" {}",
    )
    .unwrap();
    let stores: String = (1..=22)
        .map(|index| format!("    words[{index}] = {index}\n"))
        .collect();
    let source = format!(
        r#"{INDEXED_STORES}
function many_disjoint_stores(words: &mutable Slice<UInt64>) -> UInt64 effects {{ read(words), write(words) }}
    requires words.len > 22
    ensures result == old(words[0]) and words[0] == result and words[1] == 1 and words[22] == 22
    terminates
{{
    let saved = words[0]
{stores}    saved
}}
"#
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, &source).unwrap();
        for args in [&["check"][..], &["build"], &["check", "--replay-only"]] {
            succeed(invoke(compiler, args));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/indexed-stores"),
        )));

        for (before, after) in [
            ("    words[position] = 0", "    words[position] = 1"),
            ("    words[first] = saved", "    words[first] = 7"),
            (" and value == words[at]", ""),
            (
                "ensures words[seen] == old(words[seen]) and words[at] == old(words[at])",
                "ensures unchanged(words)",
            ),
            (
                "store_word(&mutable words[1..words.len], at, value)",
                "store_word(&mutable words[1..words.len], 0, value)",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &invoke(compiler, args),
                    "source verification failed",
                    args.contains(&"--replay-only"),
                );
            }
        }
    }
}

#[test]
fn repeated_sequence_assertions_reuse_the_same_fact() {
    let fixture = Fixture::new();
    let package = fixture.0.join("repeat-fact");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"repeat-fact\" {}").unwrap();
    let assertions = "proof { assert same_elements(words, old(words)) }\n".repeat(80);
    fs::write(
        package.join("main.truss"),
        format!(
            "function preserve(words: Storage<UInt16>) -> Storage<UInt16>\n\
                 ensures same_elements(result, old(words))\n\
             {{\n{assertions}words\n}}\n\
             function main() -> UInt8 {{ 0 }}\n"
        ),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let c1 = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
        for args in [&["build"][..], &["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler).current_dir(&package).args(args),
            ));
        }
    }
}

#[test]
fn both_compilers_replay_initialized_storage_equality_and_reject_stale_facts() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("storage-sequences");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"storage-sequences\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let mutations = [
        ("    vector\n}", SUBSTITUTE_PARCEL),
        (
            "ensures result.len == old(vector.len)",
            "ensures same_elements(result, old(vector))",
        ),
        (
            "if keep { return Success(vector) }",
            r#"if keep {
        let mutable replaced = vector
        overwrite(&mutable replaced)
        return Success(replaced)
    }"#,
        ),
        (
            "Error(changed) => release_storage(changed),",
            r#"Error(changed) => {
            proof { assert same_elements(changed, old(vector)) }
            release_storage(changed)
        },"#,
        ),
        (
            "proof { assert same_elements(kept, old(vector)) }\n            release_storage(kept)",
            r#"let mutable replaced = kept
            overwrite(&mutable replaced)
            proof { assert same_elements(replaced, old(vector)) }
            release_storage(replaced)"#,
        ),
        (
            "proof { assert same_elements(kept, old(vector)) }\n            release_storage(kept)",
            r#"let mutable replaced = kept
            replaced[0] = 99
            proof { assert same_elements(replaced, old(vector)) }
            release_storage(replaced)"#,
        ),
    ];
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, SOURCE).unwrap();
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/storage-sequences"),
        )));

        for (before, after) in mutations {
            assert_eq!(SOURCE.matches(before).count(), 1, "{before}");
            fs::write(&entry, SOURCE.replace(before, after)).unwrap();
            assert_rejected(
                &invoke(compiler, &["check"]),
                &["source verification failed"],
            );
            assert_proof_rejected(
                &invoke(compiler, &["check", "--replay-only"]),
                "source verification failed",
                true,
            );
        }

        let mismatched = SOURCE.replace(
            "proof { assert same_elements(kept, old(vector)) }",
            r#"match allocate<Int16>(0) {
                Success(other) => {
                    proof { assert same_elements(kept, other) }
                    release_storage(other)
                },
                Error(_) => {},
            }"#,
        );
        fs::write(&entry, mismatched).unwrap();
        let expected = if compiler == c0 {
            "same_elements operands must have the same element type"
        } else {
            "malformed or unsupported proof expression"
        };
        assert_rejected(&invoke(compiler, &["check"]), &[expected]);
    }
}

#[test]
fn both_compilers_check_reassigned_storage_in_ranked_loops() {
    let fixture = Fixture::new();
    let package = fixture.0.join("owned-loop");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"owned-loop\" {}").unwrap();
    let entry = package.join("main.truss");
    let source = r#"record Buffer { bytes: Storage<UInt8> }

function remove_last(buffer: Buffer) -> Buffer
    requires buffer.bytes.len > 0
    ensures to_natural(result.bytes.len) + 1 == to_natural(old(buffer.bytes.len))
    terminates
{
    let mutable bytes = buffer.bytes
    pop_initialized(bytes);
    Buffer { bytes: bytes }
}

function trim(buffer: Buffer, count: UnsignedWord) -> Buffer
    requires count <= buffer.bytes.len
    ensures result.bytes.len == old(buffer.bytes.len) - count
    terminates
{
    let mutable current = buffer
    let mutable removed: UnsignedWord = 0
    while removed < count
        invariant removed <= count
        invariant to_natural(current.bytes.len) + to_natural(removed) == to_natural(old(buffer.bytes.len))
        decreases count - removed
    {
        current = remove_last(current)
        removed = removed + 1
    }
    current
}

function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(3) {
        Success(owner) => owner,
        Error(_) => { return 1 },
    }
    if initialize_next(bytes, 17) == false or initialize_next(bytes, 64) == false or initialize_next(bytes, 93) == false {
        release_storage(bytes)
        return 2
    }
    let result = trim(Buffer { bytes: bytes }, 2)
    let left = result.bytes
    let code: UInt8 = if left.len == 1 and left[0] == 17 { 0 } else { 3 }
    release_storage(left)
    code
}
"#;
    fs::write(&entry, source).unwrap();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    succeed(provider_cli(&package, "lock", &[]));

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
            package.join("build/aarch64-apple-darwin/owned-loop"),
        )));

        let mutations = [
            ("removed = removed + 1", "removed = removed"),
            (
                "        decreases count - removed",
                "        invariant same_elements(current.bytes, old(buffer.bytes))\n        decreases count - removed",
            ),
        ];
        for (original, changed) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
    }
}

#[test]
fn both_compilers_check_record_sum_prefixes_across_whole_record_appends() {
    let fixture = Fixture::new();
    let package = fixture.0.join("record-sum");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"record-sum\" {}").unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/record-sum-prefix/main.truss");
    let stale = include_str!("../fixtures/record-sum-prefix/stale.truss");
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
            package.join("build/aarch64-apple-darwin/record-sum"),
        )));

        let wrong_length = source
            .replace(
                "Span { offset: offset, length: length }",
                "Span { offset: offset, length: bound }",
            )
            .replace("rows[at].length == length", "rows[at].length == bound");
        for changed in [wrong_length, format!("{source}\n{stale}")] {
            fs::write(&entry, changed).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
    }
}

#[test]
fn both_compilers_check_strided_byte_prefixes_and_their_write_boundaries() {
    let fixture = Fixture::new();
    let package = fixture.0.join("strided-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"strided-prefix\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/strided-byte-prefix/main.truss");
    let shifted = include_str!("../fixtures/strided-byte-prefix/shifted.truss");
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
            package.join("build/aarch64-apple-darwin/strided-prefix"),
        )));

        let mutations = [
            ("bytes[row * STRIDE + 4] = 99", "bytes[row * STRIDE] = 99"),
            ("bytes[row * STRIDE + 4] = 99", "bytes[row] = 99"),
            ("tight[22 * sample] <= 20", "tight[23 * sample] <= 20"),
        ];
        for (original, changed) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
        fs::write(&entry, format!("{source}\n{shifted}")).unwrap();
        assert_rejected(&invoke(&["check"]), &["source verification failed"]);
    }
}

#[test]
fn both_compilers_check_shifted_sequence_prefixes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("shifted-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"shifted-prefix\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/shifted-prefix/main.truss");
    let mixed_stride = r#"
function invalid(bytes: &Slice<UInt8>, start: UInt64, count: UInt64) -> ()
    effects { read(bytes) }
    requires forall(sample, count, bytes[start + 2 * sample] <= 20)
    terminates
{}
"#;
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
            package.join("build/aarch64-apple-darwin/shifted-prefix"),
        )));

        let mutations = [
            ("slots[outside] = 0", "slots[start + witness] = 0"),
            (
                "instantiate(prior, extent, slots[start + prior] > 0, witness)",
                "instantiate(prior, extent, slots[start - 1 + prior] > 0, witness)",
            ),
            (
                "requires to_natural(start) + extent <= slots.len",
                "requires to_natural(start) + extent <= to_natural(slots.len) + 1",
            ),
            (
                "ensures result == witness",
                "ensures result == to_natural(start) + witness",
            ),
        ];
        for (original, changed) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(!rejected.status.success(), "{diagnostic}");
            assert!(
                [
                    "proof.assertion",
                    "proof.postcondition",
                    "proof.unestablished",
                    "proof.loop-invariant-entry"
                ]
                .iter()
                .any(|code| diagnostic.contains(&format!(r#""code":"{code}""#))),
                "{diagnostic}",
            );
        }

        for (invalid, expected_code) in [
            (mixed_stride.to_owned(), "proof.unestablished"),
            (
                mixed_stride.replace("start +", "sample +"),
                if compiler == bootstrap {
                    "source.elaboration"
                } else {
                    "source.11"
                },
            ),
        ] {
            fs::write(&entry, format!("{source}\n{invalid}")).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(!rejected.status.success(), "{diagnostic}");
            assert!(
                diagnostic.contains(&format!(r#""code":"{expected_code}""#)),
                "{diagnostic}"
            );
        }
    }
}

#[test]
fn both_compilers_replay_scalar_points_in_tagged_storage() {
    let fixture = Fixture::new();
    let package = fixture.0.join("tagged-point");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "tagged-point" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/tagged-storage-point/main.truss");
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
            package.join("build/aarch64-apple-darwin/tagged-point"),
        )));

        for (before, after) in [
            (
                "bytes: append_byte(storage, byte)",
                "bytes: append_byte(storage, 0)",
            ),
            ("bytes[0] = 61", "bytes[at] = 61"),
            ("assert bytes[at] == byte", "assert bytes[0] == byte"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
    }
}

#[test]
fn both_compilers_check_adjacent_sequence_order() {
    let fixture = Fixture::new();
    let package = fixture.0.join("adjacent-order");
    let entry = package.join("main.truss");
    let contract = package.join("packages/demo/order/1.0.0");
    let provider = package.join("packages/demo/inline-order/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for (path, contents) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/adjacent-order/package.truss"),
        ),
        (contract.join("package.truss"), "package \"demo/order\" {}"),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/adjacent-order/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            "package \"demo/inline-order\" {}",
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/adjacent-order/provider.truss"),
        ),
    ] {
        fs::write(path, contents).unwrap();
    }
    let source = include_str!("../fixtures/adjacent-order/main.truss");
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
            package.join("build/aarch64-apple-darwin/order-lemma"),
        )));

        let wrong_order = source.replace(
            "if rows[at].count < rows[at + 1].count",
            "if rows[at].count > rows[at + 1].count",
        );
        let wrong_bound = source.replacen(
            "requires pairs < values.len",
            "requires pairs <= values.len",
            1,
        );
        let stale = format!(
            "{source}\n{}",
            include_str!("../fixtures/adjacent-order/stale.truss")
        );
        let wrong_view = source.replace(
            "scalar_at(&interior[1..4], 2, 1)",
            "scalar_at(&interior[0..4], 2, 1)",
        );
        let complement = "paired_sum(keys, rows, count, pairs + 1, 100)";
        let short_sum = source.replace(complement, "paired_sum(keys, rows, count, pairs, 100)");
        let detached = source.replace(complement, "paired_sum(other, rows, count, pairs + 1, 100)");
        let wrong_field =
            source.replace(complement, "paired_sum(keys, rows, offset, pairs + 1, 100)");
        for (mutant, codes) in [
            (wrong_order, &["proof.loop-invariant-back"][..]),
            (wrong_bound, &["proof.loop-invariant-entry"][..]),
            (stale, &["proof.assertion"][..]),
            (wrong_view, &["proof.call-precondition"][..]),
            (
                short_sum,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                detached,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                wrong_field,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
        ] {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert_rejected(&rejected, codes);
        }
        for mutant in [
            source.replacen("rows[prior + 1].count", "rows[prior + 1].offset", 1),
            source.replacen("values[1 + prior]", "values[2 + prior]", 1),
        ] {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert!(!rejected.status.success());
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(
                diagnostic.contains(r#""code":"source.elaboration""#)
                    || diagnostic.contains(r#""code":"source.11""#),
                "{diagnostic}",
            );
        }
    }
}

#[test]
fn both_compilers_check_dependent_record_prefixes_through_permutations() {
    const SOURCE: &str = include_str!("../fixtures/dependent-record-prefix/main.truss");
    const POSTCONDITION: &[&str] = &["proof.postcondition", "proof.unestablished"];

    let fixture = Fixture::new();
    let package = fixture.0.join("dependent-record-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"dependent-record-prefix\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let self_hosted = fixture.stage_one();
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, SOURCE).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/dependent-record-prefix"),
        )));

        let entry_record = "offset: row.offset, length: row.length, index: index";
        let wrong_offset = SOURCE
            .replace(
                entry_record,
                "offset: row.length, length: row.length, index: index",
            )
            .replace(
                "assert descriptors[index].offset == rows[index].offset",
                "assert descriptors[index].offset == rows[index].length",
            );
        let out_of_bounds = SOURCE
            .replace(
                entry_record,
                "offset: row.offset, length: row.length, index: rows.len",
            )
            .replace(
                "assert descriptors[index].index == index",
                "assert descriptors[index].index == rows.len",
            );
        let shifted_source = SOURCE.replace(
            "verify_selected(&saved, &rows[0..2], 0)",
            "verify_selected(&saved, &rows[1..3], 0)",
        );
        let partial_permutation = SOURCE.replace(
            "exchange(&mutable descriptors[0..2], 0, 1)",
            "exchange(descriptors, 0, 2)",
        );
        let changed_source = format!(
            "{}    let before = rows[0]\n    rows[0] = Spelling {{ offset: 0, length: before.length, count: before.count }}\n}}\n",
            SOURCE.trim_end().strip_suffix('}').unwrap(),
        );
        let out_of_bounds_witness = SOURCE.replace(
            "rows[descriptors[at].index].offset, selected)",
            "rows[descriptors[at].index].offset, descriptors.len)",
        );
        for (changed, diagnostic) in [
            (wrong_offset, &["proof.loop-invariant-back"] as &[_]),
            (out_of_bounds, &["proof.loop-invariant-back"]),
            (shifted_source, &["proof.call-precondition"]),
            (partial_permutation, POSTCONDITION),
            (changed_source, POSTCONDITION),
            (out_of_bounds_witness, &["proof.assertion"]),
        ] {
            assert_ne!(changed, SOURCE);
            fs::write(&entry, changed).unwrap();
            assert!(!invoke(&["check", "--replay-only"]).status.success());
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), diagnostic);
        }
    }
}

#[test]
fn both_compilers_transport_positional_lookup_through_uniform_permutations() {
    const SOURCE: &str = include_str!("../fixtures/positional-lookup-prefix/main.truss");
    const POSTCONDITION: &[&str] = &["proof.postcondition", "proof.unestablished"];
    const UNIFORM: &str = "    requires forall(at, end - first, rows[first + at].count == count)\n";

    let fixture = Fixture::new();
    let package = fixture.0.join("positional-lookup-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"positional-lookup-prefix\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, SOURCE).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/positional-lookup-prefix"),
        )));

        let wrong_index = SOURCE
            .replace("Descriptor { index: index })", "Descriptor { index: 0 })")
            .replace(
                "assert appended and order[index].index == index",
                "assert appended and order[index].index == 0",
            )
            .replace(
                "assert rows[order[index].index].count == rows[index].count",
                "assert rows[order[index].index].count == rows[0].count",
            );
        for (changed, diagnostic) in [
            (SOURCE.replace(UNIFORM, ""), POSTCONDITION),
            (
                SOURCE.replace(
                    UNIFORM,
                    &UNIFORM.replace("end - first,", "end - first - 1,"),
                ),
                POSTCONDITION,
            ),
            (
                SOURCE.replace(
                    UNIFORM,
                    &UNIFORM.replace(".count == count", ".offset == count"),
                ),
                POSTCONDITION,
            ),
            (
                SOURCE.replace(
                    "swap_group(&mutable order[first..end])",
                    "swap_group(&mutable order[first - 1..end])",
                ),
                POSTCONDITION,
            ),
            (wrong_index, &["proof.loop-invariant-back"]),
        ] {
            assert_ne!(changed, SOURCE);
            fs::write(&entry, changed).unwrap();
            assert!(!invoke(&["check", "--replay-only"]).status.success());
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), diagnostic);
        }
    }
}

#[test]
fn both_compilers_check_single_view_permutations_and_frames() {
    const SOURCE: &str = include_str!("../fixtures/element-permutation/main.truss");

    let fixture = Fixture::new();
    let package = fixture.0.join("element-permutation");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"element-permutation\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, SOURCE).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/element-permutation"),
        )));

        let interior = "    exchange(&mutable rows[first..end], 0, end - first - 1)";
        for (before, after) in [
            (
                "    rows[second] = saved",
                "    rows[second] = Entry { offset: saved.offset, length: saved.length, tag: 0 }",
            ),
            (
                interior,
                "    exchange(&mutable rows[first..end], 0, end - first - 1)\n    rows[0] = rows[first]",
            ),
            (
                interior,
                "    exchange(&mutable rows[first..end], 0, end - first - 1)\n    rows[end] = rows[first]",
            ),
            (
                "    exchange(&mutable rows[0..2], 0, 1)",
                "    exchange(&mutable rows[0..2], 0, 1)\n    keys[2] = keys[0]",
            ),
            (
                "requires forall(at, rows.len, rows[at].tag <= upper)",
                "requires forall(at, rows.len - 1, rows[at].tag <= upper)",
            ),
        ] {
            assert_eq!(SOURCE.matches(before).count(), 1);
            fs::write(&entry, SOURCE.replace(before, after)).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
    }
}

#[test]
fn both_compilers_preserve_the_sorted_suffix_across_heap_extraction() {
    let fixture = Fixture::new();
    let package = fixture.0.join("sort-extraction");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"sort-extraction\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = concat!(
        include_str!("../fixtures/adjacent-frame/primitives.truss"),
        include_str!("../fixtures/adjacent-frame/main.truss"),
    );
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
            package.join("build/aarch64-apple-darwin/sort-extraction"),
        )));

        let sift = "sift_pairs<Value>(&mutable values[0..slot], &mutable keys[0..slot], slot, 0)";
        let mutations = [
            (
                sift,
                "sift_pairs<Value>(values, keys, slot, 0)",
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                sift,
                "sift_pairs<Value>(&mutable values[0..slot], &mutable keys[0..slot], slot, 0)\n    keys[keys.len - 1] = 0",
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                "values[slot] = value",
                "values[slot] = value\n    keys[slot + 1] = 0",
                &["proof.postcondition", "proof.unestablished"][..],
            ),
        ];
        for (original, changed, codes) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert_rejected(&rejected, codes);
        }
    }
}

#[test]
fn both_compilers_check_ranked_outer_heap_extraction() {
    let fixture = Fixture::new();
    let package = fixture.0.join("outer-heap-extract");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"outer-heap-extract\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = concat!(
        include_str!("../fixtures/adjacent-frame/primitives.truss"),
        include_str!("../fixtures/adjacent-frame/outer.truss"),
    );
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let sift = "sift_pairs<Value>(&mutable values[0..slot], &mutable keys[0..slot], slot, 0)";
    let mutations = [
        (
            "if keys[0] > keys[remaining] { return remaining }",
            "if keys[0] < keys[remaining] { return remaining }",
            &["proof.postcondition", "proof.assertion"][..],
        ),
        (
            sift,
            "sift_pairs<Value>(values, keys, slot, 0)",
            &["proof.loop-invariant-back"][..],
        ),
        (
            "if keys[0] > keys[1] { return 1 }",
            "if keys[0] < keys[1] { return 1 }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
    ];
    let detached_slot = "    values[slot] = value";
    assert_eq!(source.matches(detached_slot).count(), 1);
    let detached = source.replace(detached_slot, "    values[slot] = values[0]");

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
        let image = package.join("build/aarch64-apple-darwin/outer-heap-extract");
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));

        for (original, changed, codes) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert_rejected(&rejected, codes);
        }

        // The ordering contract observes the keys. Exercise payload identity
        // independently over the native program with this detached-pair control.
        fs::write(&entry, &detached).unwrap();
        succeed(invoke(&["build"]));
        let native = bounded_output(&mut Command::new(&image));
        assert_eq!(native.status.code(), Some(1), "{native:?}");
    }
}

fn check_trace_fixture(
    package_name: &str,
    manifest: &str,
    source: &str,
    mutations: &[(&str, &str, &[&str])],
    compiler_timeout: std::time::Duration,
) {
    let fixture = Fixture::new();
    let package = fixture.0.join(package_name);
    let contract = package.join("packages/demo/trace/1.0.0");
    let provider = package.join("packages/demo/inline-trace/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    for (path, contents) in [
        (package.join("package.truss"), manifest),
        (entry.clone(), source),
        (contract.join("package.truss"), "package \"demo/trace\" {}"),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/tracked-extraction/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            "package \"demo/inline-trace\" {}",
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/tracked-extraction/provider.truss"),
        ),
    ] {
        fs::write(path, contents).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                compiler_timeout,
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package
                .join("build/aarch64-apple-darwin")
                .join(package_name),
        )));

        for &(original, changed, codes) in mutations {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert_rejected(&rejected, codes);
        }
    }
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_carry_paired_values_through_ranked_extraction() {
    let mutations = [
        (
            "    values[second] = value",
            "    values[second] = values[first]",
            &["proof.assertion"][..],
        ),
        (
            "        assert same_elements_except(values, first, second)",
            "        assert same_elements_except(values, first)",
            &["proof.assertion"][..],
        ),
        (
            "        return second\n",
            "        return first\n",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "        index_one = sifted.one",
            "        index_one = moved.one",
            &["proof.loop-invariant-back"][..],
        ),
        (
            "        index_two = sifted.two",
            "        index_two = moved.two",
            &["proof.loop-invariant-back"][..],
        ),
        (
            "\n    MarkedPositions { one: observed, two: other }",
            "\n    MarkedPositions { one: observed, two: observed }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
    ];
    check_trace_fixture(
        "tracked-extraction",
        include_str!("../fixtures/tracked-extraction/package.truss"),
        concat!(
            include_str!("../fixtures/tracked-extraction/exchange.truss"),
            include_str!("../fixtures/tracked-extraction/main.truss"),
        ),
        &mutations,
        std::time::Duration::from_secs(30),
    );
}

#[test]
fn both_compilers_compose_finite_permutation_trace_maps() {
    let mutations = [
        (
            "    let right = if two == first { second } else if two == second { first } else { two }",
            "    let right = left",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "    if backward { length - step - 1 } else { step }",
            "    if backward { step } else { step }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "        labels[at] = at",
            "        labels[at] = 0",
            &["proof.loop-invariant-back"][..],
        ),
        (
            "    labels[second] = held",
            "    labels[second] = labels[first]",
            &["proof.assertion"][..],
        ),
        (
            "    forward[origin] = next",
            "    forward[origin] = origin",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "    let position = forward[origin]",
            "    let position = origin",
            &["proof.assertion"][..],
        ),
        (
            "        mark = transpose_maps(forward, reverse, history[index].first, history[index].second, origin, mark)",
            "        transpose_maps(forward, reverse, history[index].first, history[index].second, origin, mark);",
            &["proof.loop-invariant-back"][..],
        ),
    ];
    check_trace_fixture(
        "permutation-trace",
        include_str!("../fixtures/permutation-trace/package.truss"),
        concat!(
            include_str!("../fixtures/permutation-trace/primitives.truss"),
            include_str!("../fixtures/permutation-trace/main.truss"),
        ),
        &mutations,
        std::time::Duration::from_secs(30),
    );
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_replay_the_events_of_ranked_heap_extraction() {
    let mutations = [
        (
            "    events[at] = Swap { first: first, second: second }",
            "    events[at] = Swap { first: second, second: second }",
            &["proof.assertion"][..],
        ),
        (
            "        assert same_elements_except(events, at)",
            "        assert same_elements_except(events, 0)",
            &["proof.assertion"][..],
        ),
        (
            "    if mark == left { right } else if mark == right { left } else { mark }",
            "    if mark == left { left } else if mark == right { left } else { mark }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "let checked = append_event(events, used, first, second, replay, keys.len)\n        proof { assert checked == second }",
            "let checked = moved\n        proof { assert checked == second }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "        replay = next.replay",
            "        replay = step.replay",
            &["proof.loop-invariant-back"][..],
        ),
        (
            concat!(
                "        if used == events.len {\n",
                "            return Extraction { complete: false, used: used, mark: mark, replay: replay }\n",
                "        }\n        remaining = remaining - 1",
            ),
            "        remaining = remaining - 1",
            &["proof.call-precondition"][..],
        ),
    ];
    check_trace_fixture(
        "extraction-events",
        include_str!("../fixtures/extraction-events/package.truss"),
        concat!(
            include_str!("../fixtures/permutation-trace/primitives.truss"),
            include_str!("../fixtures/tracked-extraction/exchange.truss"),
            include_str!("../fixtures/extraction-events/main.truss"),
        ),
        &mutations,
        std::time::Duration::from_secs(60),
    );
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_carry_the_inverse_maps_through_the_ranked_pair_sort() {
    let mutations = [
        (
            concat!(
                "        relabel_forward(forward, first, second, origin, mapped)\n",
                "        proof {\n            assert mapped == second",
            ),
            "        proof {\n            assert mapped == second",
            &["proof.assertion"][..],
        ),
        (
            concat!(
                "        let moved = swap_observed(values, keys, first, second, mark)\n",
                "        proof { assert moved == second }",
            ),
            "        let moved = second\n        proof { assert moved == second }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "extract_mapped(values, keys, forward, reverse, origin, built)",
            "extract_mapped(values, keys, forward, reverse, origin, origin)",
            &["proof.call-precondition"][..],
        ),
        (
            "        mark = sift_mapped(values, keys, forward, reverse, remaining, 0, origin, mark)",
            "        sift_mapped(values, keys, forward, reverse, remaining, 0, origin, mark);",
            &["proof.loop-invariant-back"][..],
        ),
        (
            "    let mapped = forward[origin]",
            "    let mapped = forward[0]",
            &["proof.assertion"][..],
        ),
    ];
    check_trace_fixture(
        "mapped-sort",
        include_str!("../fixtures/mapped-sort/package.truss"),
        concat!(
            include_str!("../fixtures/permutation-trace/primitives.truss"),
            "\n",
            include_str!("../fixtures/tracked-extraction/exchange.truss"),
            "\n",
            include_str!("../fixtures/mapped-sort/main.truss"),
        ),
        &mutations,
        std::time::Duration::from_secs(60),
    );
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_keep_two_forward_entries_distinct_through_the_ranked_pair_sort() {
    let mutations = [
        (
            "\n    Marks { one: next, two: peer }",
            "\n    Marks { one: next, two: next }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            concat!(
                "    relabel_two(forward, first, second, origin, other, next, peer)\n",
                "    Marks { one: next, two: peer }",
            ),
            "    Marks { one: next, two: peer }",
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            "extract_both(values, keys, forward, reverse, origins, built)",
            "extract_both(values, keys, forward, reverse, origins, origins)",
            &["proof.call-precondition"][..],
        ),
        (
            "        active = extract_step(values, keys, forward, reverse, remaining, origins, active)",
            "        extract_step(values, keys, forward, reverse, remaining, origins, active);",
            &["proof.loop-invariant-back"][..],
        ),
    ];
    check_trace_fixture(
        "mapped-sort-two",
        include_str!("../fixtures/mapped-sort-two/package.truss"),
        concat!(
            include_str!("../fixtures/permutation-trace/primitives.truss"),
            "\n",
            include_str!("../fixtures/tracked-extraction/exchange.truss"),
            "\n",
            include_str!("../fixtures/mapped-sort-two/main.truss"),
        ),
        &mutations,
        std::time::Duration::from_secs(180),
    );
}

#[test]
fn both_compilers_prove_the_root_dominates_each_descendant() {
    let fixture = Fixture::new();
    let package = fixture.0.join("heap-root");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"heap-root\" {}").unwrap();
    let entry = package.join("main.truss");
    let main = include_str!("../fixtures/heap-edges/main.truss");
    let frame = include_str!("../fixtures/heap-edges/frame.truss");
    let source = format!("{main}\n{frame}");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let changed_backing = r#"
function wrong_view(keys: &Slice<UInt64>, other: &Slice<UInt64>, edges: UInt64) -> () effects { read(keys), read(other) }
    requires 2 * to_natural(edges) <= keys.len and keys.len == other.len
    requires forall(parent, edges, keys[parent] >= keys[2 * parent + 1])
    ensures forall(parent, edges, keys[parent] >= other[2 * parent + 1])
    terminates
{}
"#;
    let stale_child = frame
        .replace("keys[keys.len - 1]", "keys[2 * edges]")
        .replace(
            "requires 2 * to_natural(edges) + 1 < keys.len",
            "requires edges > 0 and 2 * to_natural(edges) + 1 < keys.len",
        );
    let unsupported_shape = &["source.elaboration", "source.11"];
    let mutations = [
        (
            source.replacen(
                "if keys[index] < keys[child]",
                "if keys[index] > keys[child]",
                1,
            ),
            &["proof.loop-invariant-back"][..],
        ),
        (
            source.replacen("keys[2 * parent + 1]", "keys[3 * parent + 1]", 1),
            &unsupported_shape[..],
        ),
        (
            source.replacen("(child - 1) / 2", "(child - 1) / 3", 1),
            &["proof.assertion"][..],
        ),
        (
            format!("{main}\n{stale_child}"),
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            format!("{source}\n{changed_backing}"),
            &unsupported_shape[..],
        ),
    ];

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
            package.join("build/aarch64-apple-darwin/heap-root"),
        )));
        for (mutant, codes) in &mutations {
            assert_ne!(mutant, &source);
            fs::write(&entry, mutant).unwrap();
            let rejected = invoke(&["check", "--diagnostic-format=json"]);
            assert_rejected(&rejected, codes);
        }
    }
}

#[test]
fn both_compilers_preserve_heap_edges_across_two_point_writes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("heap-sift-frame");
    let contract = package.join("packages/demo/heap-order/1.0.0");
    let provider = package.join("packages/demo/inline-heap-order/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/heap-sift-frame/main.truss");
    let laws = include_str!("../fixtures/heap-sift-frame/contract.truss");
    let adapter = include_str!("../fixtures/heap-sift-frame/provider.truss");
    for (path, contents) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/heap-sift-frame/package.truss"),
        ),
        (entry.clone(), source),
        (
            contract.join("package.truss"),
            "package \"demo/heap-order\" {}",
        ),
        (contract.join("module.truss"), laws),
        (
            provider.join("package.truss"),
            "package \"demo/inline-heap-order\" {}",
        ),
        (provider.join("module.truss"), adapter),
    ] {
        fs::write(path, contents).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let frame_call = "write_two(keys, 2 * edges - 2, 2 * edges)";
    let rejected_frames = [
        source.replacen(frame_call, "write_two(keys, 0, 2 * edges)", 1),
        source.replacen(
            frame_call,
            "write_two(keys, 2 * edges - 2, 2 * edges - 1)",
            1,
        ),
        source.replacen(
            "same_elements_except(keys, first, second)",
            "same_elements_except(keys, second, first)",
            1,
        ),
        source.replacen(
            "    keys[first] = 0",
            "    keys[keys.len - 1] = 5\n    keys[first] = 0",
            1,
        ),
        source.replacen(
            "keys[first] < keys[first + 1]",
            "keys[first] > keys[first + 1]",
            1,
        ),
    ];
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
        fs::write(contract.join("module.truss"), laws).unwrap();
        succeed(invoke(&["lock"]));
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/heap-sift-frame"),
        )));
        for mutant in &rejected_frames {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
        fs::write(&entry, source).unwrap();
        let broken_rank = laws.replace(
            "apply root_dominates(keys, left, right, index)",
            "apply root_dominates(keys, left, right, target)",
        );
        assert_ne!(broken_rank, laws);
        fs::write(contract.join("module.truss"), broken_rank).unwrap();
        succeed(invoke(&["lock"]));
        assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), &["proof."]);
    }
}

#[test]
fn both_compilers_move_the_guarded_heap_hole_to_the_selected_child() {
    let fixture = Fixture::new();
    let package = fixture.0.join("first-heap-step");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"first-heap-step\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/guarded-heap-step/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let mutations = [
        (
            source.replacen("point != hole and 2 *", "point == hole and 2 *", 1),
            &["proof.assertion"][..],
        ),
        (
            source.replacen(
                "forall(parent, left, if parent != result { keys[parent] >= keys[2 * parent + 1] } else { true })",
                "forall(parent, left, keys[parent] >= keys[2 * parent + 1])",
                1,
            ),
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            source.replacen("if keys[1] < keys[2]", "if keys[1] > keys[2]", 1),
            &["proof.assertion", "proof.postcondition", "proof.unestablished"][..],
        ),
    ];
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
            package.join("build/aarch64-apple-darwin/first-heap-step"),
        )));
        for (mutant, codes) in &mutations {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), codes);
        }
    }
}

#[test]
fn both_compilers_prove_the_first_sift_predecessor_bounds() {
    let fixture = Fixture::new();
    let package = fixture.0.join("first-heap-envelope");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"first-heap-envelope\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/root-heap-envelope/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let wrong_child = source.replacen("if keys[1] < keys[2]", "if keys[1] > keys[2]", 1);
    let forged_left = source.replacen(
        "keys[0] >= keys[2 * result + 1]",
        "keys[result] >= keys[2 * result + 1]",
        1,
    );
    let forged_right = source.replacen(
        "keys[0] >= keys[2 * result + 2]",
        "keys[result] >= keys[2 * result + 2]",
        1,
    );
    let detached_pair = source.replacen("values[child] = value", "values[child] = values[0]", 1);
    let image = package.join("build/aarch64-apple-darwin/first-heap-envelope");
    let mutations = [
        (
            &wrong_child,
            &["proof.call-precondition", "proof.postcondition"][..],
        ),
        (
            &forged_left,
            &["proof.postcondition", "proof.unestablished"][..],
        ),
        (
            &forged_right,
            &["proof.postcondition", "proof.unestablished"][..],
        ),
    ];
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
        succeed(bounded_output(&mut Command::new(&image)));
        for (mutant, codes) in &mutations {
            assert_ne!(mutant.as_str(), source);
            fs::write(&entry, mutant).unwrap();
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), codes);
        }

        // The source proof orders keys. Native execution observes paired values too.
        assert_ne!(detached_pair, source);
        fs::write(&entry, &detached_pair).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    }
}

#[test]
fn both_compilers_preserve_the_heap_after_a_nonroot_sift_move() {
    let fixture = Fixture::new();
    let package = fixture.0.join("deep-both-heap");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-both-heap\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/nonroot-heap-step/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let weaker_ancestor = source.replacen(
        "    requires keys[above] >= keys[2 * (2 * above + 1) + 1]\n        and keys[above] >= keys[2 * (2 * above + 1) + 2]",
        "    requires keys[above] >= keys[2 * (2 * above + 1) + 2]",
        1,
    );
    let changed_predecessor = source.replacen(
        "    keys[child] = key",
        "    keys[child] = key\n    keys[above] = 0",
        1,
    );
    let smaller_child = source.replacen(
        "if keys[first] < keys[first + 1]",
        "if keys[first] > keys[first + 1]",
        1,
    );
    let wrong_right_choice = source.replacen(
        "return promote_right_from_right_hole(keys, values, above, left, right)",
        "return promote_left_from_right_hole(keys, values, above, left, right)",
        1,
    );
    let weakened_right_ancestor = source.replacen(
        "    requires keys[above] >= keys[2 * (2 * above + 2) + 1]\n",
        "",
        1,
    );
    let right_start = source
        .find("function promote_left_from_right_hole")
        .unwrap();
    let (earlier, right_step) = source.split_at(right_start);
    let detached_pair = format!(
        "{earlier}{}",
        right_step.replacen("values[child] = value", "values[child] = values[root]", 1)
    );
    let image = package.join("build/aarch64-apple-darwin/deep-both-heap");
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
        succeed(bounded_output(&mut Command::new(&image)));
        for mutant in [
            &weaker_ancestor,
            &changed_predecessor,
            &smaller_child,
            &weakened_right_ancestor,
        ] {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &[
                    "proof.assertion",
                    "proof.postcondition",
                    "proof.unestablished",
                ],
            );
        }

        assert_ne!(wrong_right_choice, source);
        fs::write(&entry, &wrong_right_choice).unwrap();
        assert_rejected(
            &invoke(&["check", "--diagnostic-format=json"]),
            &["proof.call-precondition"],
        );

        // The proof checks key ordering. Native execution also observes paired values.
        assert_ne!(detached_pair, source);
        fs::write(&entry, &detached_pair).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(6), "{rejected:?}");
    }
}

#[test]
fn both_compilers_close_terminal_heap_holes() {
    let fixture = Fixture::new();
    let package = fixture.0.join("terminal-heap");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"terminal-heap\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/terminal-heap-step/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let missing_leaf_bound = source.replacen(
        "    requires hole >= left and hole >= right",
        "    requires to_natural(hole) + 1 >= left and hole >= right",
        1,
    );
    let wrong_slot = source.replacen("    child\n}", "    root\n}", 1);
    let missing_predecessor = source.replacen(
        "    requires keys[above] >= keys[2 * (2 * above + 1) + 1]\n",
        "",
        1,
    );
    let detached_pair = source.replacen(
        "    values[child] = value",
        "    values[child] = values[root]",
        1,
    );
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/terminal-heap");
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
        succeed(bounded_output(&mut Command::new(&image)));

        for (mutant, codes) in [
            (
                &missing_leaf_bound,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (
                &wrong_slot,
                &["proof.postcondition", "proof.unestablished"][..],
            ),
            (&missing_predecessor, &["proof.assertion"][..]),
        ] {
            assert_ne!(mutant, source);
            fs::write(&entry, mutant).unwrap();
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), codes);
        }

        // The source contracts order keys. The native test also observes the paired values.
        assert_ne!(detached_pair, source);
        fs::write(&entry, &detached_pair).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    }
}

#[test]
fn both_compilers_prove_equal_index_scalar_reads_in_lemmas() {
    let fixture = Fixture::new();
    let package = fixture.0.join("scalar-index-congruence");
    let contract = package.join("packages/demo/scalar-index/1.0.0");
    let provider = package.join("packages/demo/inline-scalar-index/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    let contract_module = contract.join("module.truss");
    let source = include_str!("../fixtures/scalar-index-congruence/main.truss");
    let laws = include_str!("../fixtures/scalar-index-congruence/contract.truss");
    for (path, contents) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/scalar-index-congruence/package.truss"),
        ),
        (
            contract.join("package.truss"),
            "package \"demo/scalar-index\" {}",
        ),
        (
            provider.join("package.truss"),
            "package \"demo/inline-scalar-index\" {}",
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/scalar-index-congruence/provider.truss"),
        ),
    ] {
        fs::write(path, contents).unwrap();
    }

    let wrong_index = laws.replace("keys[2 * above + 1]", "keys[2 * above]");
    let wrong_index_branch = source.replacen(
        "apply L.incoming_right(keys, above, root)",
        "apply L.incoming_left(keys, above, root)",
        1,
    );
    let stale_read = source.replacen(
        "assert keys[position] == 20",
        "assert keys[position] == saved",
        1,
    );
    let different_view = laws
        .replacen(
            "incoming_left(keys: &Slice<UInt64>, above: UInt64, hole: UInt64)",
            "incoming_left(keys: &Slice<UInt64>, other: &Slice<UInt64>, above: UInt64, hole: UInt64)",
            1,
        )
        .replacen(
            "2 * to_natural(above) + 1 < keys.len",
            "2 * to_natural(above) + 1 < other.len",
            1,
        )
        .replace("keys[2 * above + 1]", "other[2 * above + 1]");
    let calls_with_second_view = source.replace(
        "apply L.incoming_left(keys, above,",
        "apply L.incoming_left(keys, keys, above,",
    );
    let detached_pair = source.replacen("values[child] = value", "values[child] = values[root]", 1);
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/scalar-index-congruence");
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
        fs::write(&contract_module, laws).unwrap();
        succeed(invoke(&["lock"]));
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));

        for (candidate, contract) in [
            (source, wrong_index.as_str()),
            (wrong_index_branch.as_str(), laws),
            (stale_read.as_str(), laws),
            (calls_with_second_view.as_str(), different_view.as_str()),
        ] {
            assert!(candidate != source || contract != laws);
            fs::write(&entry, candidate).unwrap();
            fs::write(&contract_module, contract).unwrap();
            succeed(invoke(&["lock"]));
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
        }

        fs::write(&entry, &detached_pair).unwrap();
        fs::write(&contract_module, laws).unwrap();
        succeed(invoke(&["lock"]));
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    }
}

#[test]
fn both_compilers_check_ranked_same_orientation_heap_promotions() {
    let fixture = Fixture::new();
    let package = fixture.0.join("ranked-heap-sift");
    let contract = package.join("packages/demo/ranked-heap-laws/1.0.0");
    let provider = package.join("packages/demo/inline-ranked-heap-laws/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    let promotions = package.join("promotions.truss");
    let source = include_str!("../fixtures/ranked-heap-sift/main.truss");
    let steps = include_str!("../fixtures/nonroot-heap-step/main.truss")
        .split_once("\nfunction run_nonroot(")
        .unwrap()
        .0;
    for (path, contents) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/ranked-heap-sift/package.truss"),
        ),
        (
            contract.join("package.truss"),
            "package \"demo/ranked-heap-laws\" {}",
        ),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/ranked-heap-sift/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            "package \"demo/inline-ranked-heap-laws\" {}",
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/ranked-heap-sift/provider.truss"),
        ),
    ] {
        fs::write(path, contents).unwrap();
    }

    let wrong_edge = source.replacen(
        "let expected = 2 * hole + 1",
        "let expected = 2 * hole + 2",
        1,
    );
    let detached_pair = steps.replacen("values[child] = value", "values[child] = values[root]", 1);
    let image = package.join("build/aarch64-apple-darwin/ranked-heap-sift");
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
        fs::write(&promotions, steps).unwrap();
        succeed(invoke(&["lock"]));
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));

        assert_ne!(wrong_edge, source);
        fs::write(&entry, &wrong_edge).unwrap();
        assert_rejected(
            &invoke(&["check", "--diagnostic-format=json"]),
            &["proof.loop-invariant-back"],
        );

        // The native check also requires a permutation of complete pairs.
        assert_ne!(detached_pair, steps);
        fs::write(&entry, source).unwrap();
        fs::write(&promotions, &detached_pair).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    }
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_export_ranked_heap_frontiers() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let promotions = include_str!("../fixtures/nonroot-heap-step/main.truss");
    let promotions = promotions.split_once("\nfunction run_nonroot(").unwrap().0;
    let right_start = promotions
        .find("function promote_left_from_right_hole(")
        .unwrap();
    let validators_start = promotions.find("function left_except(").unwrap();
    let validators = &promotions[validators_start..];
    for (side, source, step, child, sibling) in [
        (
            "left",
            include_str!("../fixtures/ranked-heap-frontier/left.truss"),
            &promotions[..right_start],
            1,
            2,
        ),
        (
            "right",
            include_str!("../fixtures/ranked-heap-frontier/right.truss"),
            &promotions[right_start..validators_start],
            2,
            1,
        ),
    ] {
        let package = fixture.0.join(format!("heap-frontier-{side}"));
        let contract = package.join("packages/demo/ranked-heap-laws/1.0.0");
        let provider = package.join("packages/demo/inline-ranked-heap-laws/1.0.0");
        fs::create_dir_all(&contract).unwrap();
        fs::create_dir_all(&provider).unwrap();
        for (path, contents) in [
            (
                package.join("package.truss"),
                include_str!("../fixtures/ranked-heap-sift/package.truss"),
            ),
            (
                package.join("probe.truss"),
                include_str!("../fixtures/ranked-heap-frontier/probe.truss"),
            ),
            (
                contract.join("package.truss"),
                "package \"demo/ranked-heap-laws\" {}",
            ),
            (
                contract.join("module.truss"),
                include_str!("../fixtures/ranked-heap-sift/contract.truss"),
            ),
            (
                provider.join("package.truss"),
                "package \"demo/inline-ranked-heap-laws\" {}",
            ),
            (
                provider.join("module.truss"),
                include_str!("../fixtures/ranked-heap-sift/provider.truss"),
            ),
        ] {
            fs::write(path, contents).unwrap();
        }

        let entry = package.join("main.truss");
        let promotions = package.join("promotions.truss");
        let steps = format!("{step}{validators}");
        let detached = steps.replace("values[child] = value", "values[child] = values[root]");
        let wrong_predecessor = source.replacen(
            &format!("Frontier {{ predecessor: 2 * above + {child}, hole: hole }}"),
            &format!("Frontier {{ predecessor: 2 * above + {sibling}, hole: hole }}"),
            1,
        );
        let wrong_orientation = source.replacen(
            &format!("result.hole == 2 * to_natural(result.predecessor) + {sibling}"),
            &format!("result.hole == 2 * to_natural(result.predecessor) + {child}"),
            1,
        );
        let image = package.join("build/aarch64-apple-darwin/ranked-heap-sift");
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
            fs::write(&promotions, &steps).unwrap();
            succeed(invoke(&["lock"]));
            succeed(invoke(&["build"]));
            succeed(invoke(&["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(&image)));

            for mutant in [&wrong_predecessor, &wrong_orientation] {
                assert_ne!(mutant.as_str(), source);
                fs::write(&entry, mutant).unwrap();
                assert_rejected(
                    &invoke(&["check", "--diagnostic-format=json"]),
                    &["proof.postcondition", "proof.unestablished"],
                );
            }

            assert_ne!(detached, steps);
            fs::write(&entry, source).unwrap();
            fs::write(&promotions, &detached).unwrap();
            succeed(invoke(&["build"]));
            succeed(invoke(&["check", "--replay-only"]));
            let rejected = bounded_output(&mut Command::new(&image));
            assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
        }
    }
}

#[test]
fn both_compilers_check_equal_unsigned_fields_in_a_record_prefix() {
    let fixture = Fixture::new();
    let package = fixture.0.join("record-difference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"record-difference\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/record-difference-prefix/main.truss");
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
            package.join("build/aarch64-apple-darwin/record-difference"),
        )));
        for (before, after) in [
            ("first: key, second: counterpart", "first: key, second: 0"),
            ("words[words.len - 1] = WordPair", "words[0] = WordPair"),
            ("match_one(&words, 63, 37)", "match_one(&words, 63, 63)"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let result = invoke(&["check"]);
            assert_rejected(&result, &["source verification failed"]);
            assert!(!String::from_utf8_lossy(&result.stderr).contains("budget"));
        }
        let wrong_row = source.replace(
            "to_natural(input[index].second)",
            "to_natural(input[index + 1].second)",
        );
        fs::write(&entry, wrong_row).unwrap();
        assert!(!invoke(&["check"]).status.success());
    }
}

#[test]
fn both_compilers_check_byte_map_ordered_compaction() {
    const SOURCE: &str =
        include_str!("../../../library/collections/byte-map/tests/compaction/main.truss");
    const MANIFEST: &str =
        include_str!("../../../library/collections/byte-map/tests/compaction/package.truss");
    const LOCK: &str =
        include_str!("../../../library/collections/byte-map/tests/compaction/package.lock");

    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let author = fresh_provider(&fixture, "collections/byte-map/linear");
    let authored = author.join("linear_byte_map.truss");
    let source = fs::read_to_string(&authored).unwrap();
    for (stage, compiler) in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()]
        .into_iter()
        .enumerate()
    {
        let package = fixture.0.join(format!("byte-map-compaction-{stage}"));
        fs::create_dir(&package).unwrap();
        fs::write(package.join("main.truss"), SOURCE).unwrap();
        fs::write(package.join("package.truss"), MANIFEST).unwrap();
        fs::write(package.join("package.lock"), LOCK).unwrap();
        compiler_package::copy_dependencies(&package);

        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/byte-map-compaction"),
        )));

        let provider =
            package.join("packages/truss/collections/byte-map/linear/1.0.0/linear_byte_map.truss");
        let check_source = || {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&author)
                    .args(["check", "--diagnostic-format=json"]),
            )
        };
        fs::write(&authored, &source).unwrap();
        succeed(check_source());
        let row = "offset: at, length: row.length, hash: row.hash, value: row.value";
        let copied = "copy_window(&mutable packed_bytes, at, arena, row.offset, row.length)";
        for (before, after) in [
            (copied, copied.replace("row.offset", "0")),
            (row, row.replace("hash: row.hash", "hash: row.value")),
            (row, row.replace("value: row.value", "value: row.hash")),
            (row, row.replace("offset: at", "offset: 0")),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            let changed = source.replacen(before, &after, 1);
            fs::write(&provider, &changed).unwrap();
            succeed(provider_cli(&package, "lock", &[]));
            assert!(!run(&["check", "--replay-only"]).status.success());
            fs::write(&authored, changed).unwrap();
            let rejected = check_source();
            if stage == 0 {
                assert_rejected(&rejected, &["\"code\":\"proof.loop-invariant-back\""]);
            } else {
                assert_rejected(&rejected, &["\"code\":\"source.209\""]);
                let diagnostic = String::from_utf8_lossy(&rejected.stderr);
                assert!(diagnostic.contains("\"goal\":\"pack\""), "{diagnostic}");
            }
        }
        fs::write(&provider, &source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        let selected = "same_bytes(new_arena, new_rows[rank].offset, old(arena), old(rows[rank].offset), old(rows[rank].length)), selected";
        assert_eq!(SOURCE.matches(selected).count(), 1);
        for altered in [
            selected.replace("old(arena)", "new_arena"),
            selected.replace("old(rows[rank].offset)", "old(rows[rank].length)"),
            selected.replace(", selected", ", new_rows.len"),
        ] {
            fs::write(
                package.join("main.truss"),
                SOURCE.replace(selected, &altered),
            )
            .unwrap();
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
        }
    }
}

#[test]
fn both_compilers_derive_row_field_equality_from_exact_frames() {
    const SOURCE: &str = r#"
record Entry { offset: UInt64, count: UInt64 }

function replace_count(rows: &mutable Slice<Entry>, changed: UnsignedWord, count: UInt64) -> ()
    effects { read(rows), write(rows) }
    requires changed < rows.len
    ensures rows[changed].count == count
        and same_elements_range(rows, old(rows), 0, changed)
        and same_elements_range(rows, old(rows), to_natural(changed) + 1, rows.len - to_natural(changed) - 1)
        and forall(row, changed, rows[row].count == old(rows[row].count))
    terminates
{
    rows[changed] = Entry { offset: 0, count: count }
    proof {
        assert same_elements_range(rows, old(rows), 0, changed)
    }
}

function entry_count(row: Entry) -> UInt64 { row.count }

function replace_paired_counts(left: &mutable Slice<Entry>, right: &mutable Slice<Entry>, changed: UInt64, next: UInt64)
    -> () effects { read(left), write(left), read(right), write(right) }
    requires left.len == right.len and 0 < changed and to_natural(changed) + 1 < left.len and next > 0
    requires forall(row, left.len, left[row].count == right[row].count)
    ensures forall(row, left.len, left[row].count == right[row].count)
    terminates
{
    replace_count(left, changed, next)
    replace_count(right, changed, next)
    proof { assert forall(row, left.len, left[row].count == right[row].count) }
}

function check_paired_counts() -> Bool
    terminates
{
    let mutable left: [Entry; 3] = [
        Entry { offset: 9, count: 2 },
        Entry { offset: 3, count: 2 },
        Entry { offset: 5, count: 8 },
    ]
    let mutable right: [Entry; 3] = [
        Entry { offset: 0, count: 2 },
        Entry { offset: 0, count: 2 },
        Entry { offset: 3, count: 8 },
    ]
    if left[0].count != right[0].count or left[1].count != right[1].count or left[2].count != right[2].count {
        return false
    }
    proof {
        assert forall(row, 1, left[row].count == right[row].count)
        assert forall(row, 2, left[row].count == right[row].count)
        assert forall(row, 3, left[row].count == right[row].count)
    }
    replace_paired_counts(&mutable left, &mutable right, 1, 5)
    left[0].count == 2 and left[1].count == 5 and left[2].count == 8
        and right[0].count == 2 and right[1].count == 5 and right[2].count == 8
}

function main() -> UInt8 {
    let mutable rows: [Entry; 2] = [
        Entry { offset: 0, count: 2 },
        Entry { offset: 4, count: 1 },
    ]
    replace_count(&mutable rows[0..2], 1, 3)
    if entry_count(rows[0]) == 2 and entry_count(rows[1]) == 3 and check_paired_counts() { 0 } else { 1 }
}
"#;

    let fixture = Fixture::new();
    let package = fixture.0.join("row-frame");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"row-frame\" {}\n").unwrap();
    let entry = package.join("main.truss");
    let different_field = SOURCE.replace("old(rows[row].count)", "old(rows[row].offset)");
    let includes_write = SOURCE.replace(
        "forall(row, changed,",
        "forall(row, to_natural(changed) + 1,",
    );

    let different_count = SOURCE.replace(
        "replace_count(right, changed, next)",
        "replace_count(right, changed, 0)",
    );
    let unrelated_count = SOURCE.replace(
        "replace_count(left, changed, next)",
        "replace_count(left, changed, next)\n    replace_count(left, changed - 1, 0)",
    );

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
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/row-frame"),
        )));

        let postcondition = &["proof.postcondition", "proof.unestablished"][..];
        let assertion = &["proof.assertion"][..];
        for (changed, diagnostics) in [
            (&different_field, postcondition),
            (&includes_write, postcondition),
            (&different_count, assertion),
            (&unrelated_count, assertion),
        ] {
            assert_ne!(changed, SOURCE);
            fs::write(&entry, changed).unwrap();
            assert_rejected(&run(&["check", "--diagnostic-format=json"]), diagnostics);
        }
    }
}

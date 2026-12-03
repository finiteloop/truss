use super::*;

const CONTRACT: &str = r#"
contract Prefix {
    model predicate excludes(items: &Slice<Int16>, end: UnsignedWord, key: Int16) {
        no_match(items, end, key)
    }

    model predicate no_match(items: &Slice<Int16>, end: UnsignedWord, key: Int16) {
        forall(index, end, items[index] != key)
    }

    model predicate singleton(items: &Slice<Int16>) { items.len == 1 }

    model lemma excluded_at(items: &Slice<Int16>, end: UnsignedWord, key: Int16, witness: UnsignedWord) {
        requires excludes(items, end, key)
        requires witness < end
        ensures items[witness] != key
        proof { assert instantiate(index, end, items[index] != key, witness) }
    }

    model lemma ranked_excluded_at(items: &Slice<Int16>, end: UnsignedWord, key: Int16, witness: UnsignedWord) {
        requires excludes(items, end, key)
        requires witness < end
        ensures items[witness] != key
        decreases end
        proof {
            let smaller: UnsignedWord = end - 1
            if witness < smaller {
                proof { apply ranked_excluded_at(items, smaller, key, witness) }
            } else {
                proof { assert instantiate(index, end, items[index] != key, witness) }
            }
        }
    }

    function absent(items: &Slice<Int16>, end: UnsignedWord, key: Int16) -> Bool
        effects { read(items) }
        requires end <= items.len
        ensures if result { excludes(items, end, key) } else { true }
        terminates
}
"#;

const PROVIDER: &str = r#"
implementation InlinePrefix of Prefix {
    function absent(values: &Slice<Int16>, used: UnsignedWord, sought: Int16) -> Bool {
        let mutable next: UnsignedWord = 0
        while next < used
            invariant next <= used
            invariant excludes(values, next, sought)
            decreases used - next
        {
            if values[next] == sought { return false }
            next = next + 1
        }
        true
    }
}
"#;

const CLIENT: &str = r#"
const hidden: UnsignedWord = 7

function verify_one(rows: &Slice<Int16>, key: Int16, used: UnsignedWord, witness: UnsignedWord)
    -> Bool imports Checked = Prefix effects { read(rows) }
    requires Checked.singleton(rows)
    requires used <= rows.len and witness < used
    ensures if result { rows[witness] != key } else { true }
    terminates
{
    let inspected = Checked.absent(rows, used, key)
    if inspected {
        proof {
            assert Checked.excludes(rows, used, key)
            apply Checked.ranked_excluded_at(rows, used, key, witness)
            assert exists(index, used, rows[index] != key, witness)
        }
    }
    inspected
}

function verify_view(rows: &mutable Slice<Int16>) -> () imports Checked = Prefix
    requires rows.len == 1
    terminates
{
    proof { assert Checked.singleton(rows) }
}

function main() -> UInt8 {
    let mutable rows: [Int16; 2] = [-25, -17]
    verify_view(&mutable rows[1..2])
    if verify_one(&rows[1..2], -11, 1, 0) and verify_one(&rows[1..2], -17, 1, 0) == false { 0 } else { 1 }
}
"#;

const BYTE_CLIENT: &str = r#"
function excludes_at(source: &Slice<UInt8>, key: UInt8, witness: UnsignedWord) -> Bool
    imports B = Bytes effects { read(source) }
    requires witness < source.len
    ensures if result { source[witness] != key } else { true }
    terminates
{
    match B.find_byte(source, key) {
        None => {
            proof { apply B.absent_byte_at(source, key, witness) }
            true
        },
        Some(found) => {
            if witness < found {
                proof { assert instantiate(prior, found, source[prior] != key, witness) }
            }
            false
        },
    }
}

function main() -> UInt8 {
    let values: [UInt8; 4] = [64, 12, 64, 27]
    if excludes_at(&values[1..4], 99, 2)
        and excludes_at(&values[1..4], 64, 0) == false { 0 } else { 1 }
}
"#;

fn caller_step_ranges(bytes: &[u8]) -> Vec<std::ops::Range<usize>> {
    fn word(bytes: &[u8], cursor: &mut usize) -> usize {
        let at = *cursor;
        *cursor += 8;
        u64::from_le_bytes(bytes[at..*cursor].try_into().unwrap()) as usize
    }

    fn field(bytes: &[u8], cursor: &mut usize) -> std::ops::Range<usize> {
        let size = word(bytes, cursor);
        let start = *cursor;
        *cursor += size;
        start..*cursor
    }

    assert!(bytes.starts_with(b"TRUSCP\x02\0aarch64-apple-darwin"));
    let certificate_size = 8 + b"aarch64-apple-darwin".len() + 64;
    let certificates = u32::from_le_bytes(
        bytes[certificate_size..certificate_size + 4]
            .try_into()
            .unwrap(),
    ) as usize;
    let mut trace = certificate_size + 4 + certificates + 4;
    let groups = word(bytes, &mut trace);
    let mut steps = Vec::new();
    for _ in 0..groups {
        let group = field(bytes, &mut trace);
        let mut cursor = group.start + 1;
        if bytes[group.start] != 1 {
            for _ in 0..3 {
                field(bytes, &mut cursor);
            }
        }
        field(bytes, &mut cursor);
        let count = word(bytes, &mut cursor);
        for _ in 0..count {
            steps.push(field(bytes, &mut cursor));
        }
        assert_eq!(cursor, group.end);
    }
    assert_eq!(trace, bytes.len());
    steps
}

#[test]
fn both_compilers_check_public_predicates_and_erased_lemmas() {
    let fixture = Fixture::new();
    let package = fixture.0.join("proof-models");
    let contract = package.join("packages/example/prefix/1.0.0");
    let provider = package.join("packages/example/inline-prefix/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/prefix\" {}",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"example/inline-prefix\" {}",
    )
    .unwrap();
    fs::write(contract.join("module.truss"), CONTRACT).unwrap();
    fs::write(provider.join("module.truss"), PROVIDER).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "proof-models" {
    requires Prefix from "example/prefix" version "1.0.0"
    bind Prefix to provider "example/inline-prefix" version "1.0.0"
}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, CLIENT).unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    let start = CONTRACT.find("    model lemma excluded_at(").unwrap();
    let end = CONTRACT.find("    function absent(").unwrap();
    let without_lemma = format!("{}{}", &CONTRACT[..start], &CONTRACT[end..]);
    let inline = CLIENT.replace(
        "apply Checked.ranked_excluded_at(rows, used, key, witness)",
        "assert instantiate(i, used, rows[i] != key, witness)",
    );
    let image = package.join("build/aarch64-apple-darwin/proof-models");
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
        let lemma_image = fs::read(&image).unwrap();
        fs::write(contract.join("module.truss"), &without_lemma).unwrap();
        fs::write(&entry, &inline).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        let inline_image = fs::read(&image).unwrap();
        assert_eq!(
            &lemma_image[machine_text_range(&lemma_image)],
            &inline_image[machine_text_range(&inline_image)],
        );
        fs::write(contract.join("module.truss"), CONTRACT).unwrap();
        succeed(run(compiler, &["lock"]));
        for changed in [
            CLIENT.replace(
                "Checked.excludes(rows, used, key)",
                "Checked.excludes(rows, key, used)",
            ),
            CLIENT.replace(
                "Checked.absent(rows, used, key)",
                "Checked.excludes(rows, used, key)",
            ),
        ] {
            fs::write(&entry, changed).unwrap();
            assert!(!run(compiler, &["check"]).status.success());
        }
        fs::write(&entry, CLIENT).unwrap();
    }

    let evidence = fixture.0.join("caller.proof");
    let evidence_path = evidence.to_str().unwrap();
    succeed(run(c0, &["prove-caller", "-o", evidence_path]));
    let proof = fs::read(&evidence).unwrap();
    let pin = truss::digest::sha256(&proof).to_string();
    let replay = [
        "check-caller",
        "--caller-evidence",
        evidence_path,
        "--caller-pin",
        &pin,
    ];
    fs::write(
        provider.join("module.truss"),
        PROVIDER.replace("next = next + 1", "next = 1 + next"),
    )
    .unwrap();
    succeed(run(c0, &["lock"]));
    succeed(run(c0, &replay));
    fs::write(provider.join("module.truss"), PROVIDER).unwrap();

    let alternate = package.join("packages/example/alternate-prefix/1.0.0");
    let private = package.join("packages/example/private-helper/1.0.0");
    let private_provider = package.join("packages/example/inline-helper/1.0.0");
    for path in [&alternate, &private, &private_provider] {
        fs::create_dir_all(path).unwrap();
    }
    fs::write(
        alternate.join("package.truss"),
        r#"package "example/alternate-prefix" {
        requires Helper from "example/private-helper" version "1.0.0"
        bind Helper to provider "example/inline-helper" version "1.0.0"
    }"#,
    )
    .unwrap();
    fs::write(
        alternate.join("module.truss"),
        PROVIDER.replace("InlinePrefix", "AlternatePrefix"),
    )
    .unwrap();
    fs::write(
        private.join("package.truss"),
        r#"package "example/private-helper" {}"#,
    )
    .unwrap();
    fs::write(
        private.join("module.truss"),
        r#"
        contract Helper {
            model lemma widen(left: UnsignedWord, middle: UnsignedWord, right: UnsignedWord) {
                requires left <= middle
                requires middle <= right
                ensures left <= right
                proof { assert left <= right }
            }
            function identity(value: UInt8) -> UInt8 ensures result == value terminates
        }
    "#,
    )
    .unwrap();
    fs::write(
        private_provider.join("package.truss"),
        r#"package "example/inline-helper" {}"#,
    )
    .unwrap();
    fs::write(
        private_provider.join("module.truss"),
        r#"
        implementation InlineHelper of Helper {
            function identity(value: UInt8) -> UInt8 { value }
        }
    "#,
    )
    .unwrap();
    let manifest = package.join("package.truss");
    let original_manifest = fs::read_to_string(&manifest).unwrap();
    fs::write(
        &manifest,
        original_manifest.replace("example/inline-prefix", "example/alternate-prefix"),
    )
    .unwrap();
    succeed(run(c0, &["lock"]));
    succeed(run(c0, &replay));
    let swapped = fixture.0.join("swapped.proof");
    succeed(run(c0, &["prove-caller", "-o", swapped.to_str().unwrap()]));
    assert_eq!(proof, fs::read(swapped).unwrap());
    fs::write(&manifest, original_manifest).unwrap();
    succeed(run(c0, &["lock"]));

    let tampered = fixture.0.join("tampered.proof");
    let step_ranges = caller_step_ranges(&proof);
    for tag in 1..=4 {
        let step = step_ranges
            .iter()
            .find(|step| proof[step.start] == tag)
            .unwrap();
        let mut candidate = proof.clone();
        candidate[step.end - 1] ^= 1;
        fs::write(&tampered, &candidate).unwrap();
        let repin = truss::digest::sha256(&candidate).to_string();
        assert_rejected(
            &run(
                c0,
                &[
                    "check-caller",
                    "--caller-evidence",
                    tampered.to_str().unwrap(),
                    "--caller-pin",
                    &repin,
                ],
            ),
            &["caller evidence proof steps differ from the approved caller and public contracts"],
        );
    }
    fs::write(
        contract.join("module.truss"),
        CONTRACT.replace("items.len == 1", "items.len >= 1"),
    )
    .unwrap();
    succeed(run(c0, &["lock"]));
    assert_rejected(
        &run(c0, &replay),
        &["caller evidence names different approved sources or contract imports"],
    );
    fs::write(contract.join("module.truss"), CONTRACT).unwrap();

    let bad_declarations = [
        "model predicate unused(n: UnsignedWord) { n == hidden }",
        "model predicate unused(n: UnsignedWord) { unused(n) }",
        "model predicate unused(n: UnsignedWord) { n + 1 }",
        "model predicate unused(n: UnsignedWord) { n == old(n) }",
        "model lemma unused(n: UnsignedWord) { ensures true proof { apply unused(n) } }",
    ];
    for declaration in bad_declarations {
        let changed = CONTRACT.replace(
            "    function absent(",
            &format!("    {declaration}\n    function absent("),
        );
        fs::write(contract.join("module.truss"), changed).unwrap();
        for compiler in [c0, c1.as_path()] {
            succeed(run(compiler, &["lock"]));
            assert!(!run(compiler, &["check"]).status.success());
        }
    }

    let false_lemma = CONTRACT.replace(
        "    function absent(",
        "    model lemma unused(n: UnsignedWord) { ensures n != n proof { assert true } }\n    function absent(",
    );
    fs::write(contract.join("module.truss"), false_lemma).unwrap();
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
    }

    for contract_source in [
        CONTRACT.replace(
            "apply ranked_excluded_at(items, smaller, key, witness)",
            "apply ranked_excluded_at(items, end, key, witness)",
        ),
        CONTRACT.replace("decreases end", "decreases 0 - end"),
        CONTRACT.replace(
            "proof { apply ranked_excluded_at(items, smaller, key, witness) }",
            "proof { assert true }",
        ),
        CONTRACT.replace(
            "let smaller: UnsignedWord = end - 1",
            "let smaller: UnsignedWord = end - 2",
        ),
    ] {
        fs::write(contract.join("module.truss"), contract_source).unwrap();
        for compiler in [c0, c1.as_path()] {
            succeed(run(compiler, &["lock"]));
            assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
        }
    }

    let weakened = CONTRACT.replace("forall(index, end, items[index] != key)", "true");
    fs::write(contract.join("module.truss"), weakened).unwrap();
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
    }
    assert!(!run(c0, &replay).status.success());

    let missing_witness_bound = CONTRACT.replace("        requires witness < end\n", "");
    fs::write(contract.join("module.truss"), missing_witness_bound).unwrap();
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
    }

    fs::write(contract.join("module.truss"), CONTRACT).unwrap();
    fs::write(
        &entry,
        CLIENT.replace(
            "requires used <= rows.len and witness < used",
            "requires used <= rows.len",
        ),
    )
    .unwrap();
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
    }
    check_published_bytes(&fixture, c0, &c1);
}

fn check_published_bytes(fixture: &Fixture, c0: &Path, c1: &Path) {
    let package = fixture.0.join("bytes-lemma");
    let published = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/bytes");
    for (coordinate, directory, source) in [
        ("memory/bytes", ".", "bytes.truss"),
        ("memory/bytes/inline", "inline", "inline_bytes.truss"),
    ] {
        let target = package
            .join("packages/truss")
            .join(coordinate)
            .join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for file in ["package.truss", "package.proof", source] {
            fs::copy(published.join(directory).join(file), target.join(file)).unwrap();
        }
    }
    fs::write(
        package.join("package.truss"),
        r#"package "bytes-lemma" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), BYTE_CLIENT).unwrap();
    for compiler in [c0, c1] {
        for args in [&["lock"][..], &["build"], &["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler).current_dir(&package).args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/bytes-lemma"),
        )));
    }
}

const INTEGER_CONTRACT: &str = r#"contract Distance {
    model function after(index: UInt64) -> Integer { index + 1 }

    model function signed_delta(first: Int16, last: Int16) -> Integer {
        last - first
    }

    model function translated(first: Int16, last: Int16, shift: Int16) -> Integer {
        signed_delta(first, last) + shift
    }

    model function byte_at(data: &Slice<UInt8>, index: UInt64) -> Integer {
        data[index]
    }

    model predicate positive(first: Int16, last: Int16, shift: Int16) {
        translated(first, last, shift) > 0
    }

    function move_point(first: Int16, last: Int16, shift: Int16) -> Int16
        requires first >= -512 and first <= 512
        requires last >= -512 and last <= 512
        requires shift >= -512 and shift <= 512
        ensures result == translated(first, last, shift)
        terminates

    function inspect(data: &Slice<UInt8>, index: UInt64) -> UInt8
        effects { read(data) }
        requires index < data.len
        ensures result == byte_at(data, index)
        terminates
}
"#;

const INTEGER_PROVIDER: &str = r#"implementation InlineDistance of Distance {
    function move_point(left: Int16, right: Int16, shift: Int16) -> Int16 {
        right - left + shift
    }

    function inspect(data: &Slice<UInt8>, index: UInt64) -> UInt8 {
        data[index]
    }
}
"#;

const INTEGER_CALLER: &str = r#"function planned(first: Int16, last: Int16, shift: Int16) -> Int16
    imports D = Distance
    requires first >= -512 and first <= 512
    requires last >= -512 and last <= 512
    requires shift >= -512 and shift <= 512
    ensures result == D.signed_delta(first, last) + shift
    terminates
{
    let result = D.move_point(first, last, shift)
    proof {
        assert D.translated(first, last, shift) == D.signed_delta(first, last) + shift
    }
    result
}
function observed(data: &Slice<UInt8>, index: UInt64) -> UInt8
    imports D = Distance effects { read(data) }
    requires index < data.len
    ensures result == old(D.byte_at(data, index))
    terminates
{
    let inspected = D.inspect(data, index)
    proof { assert inspected == D.byte_at(data, index) }
    inspected
}

function witness_model(bound: UInt64, selected: UInt64) -> () imports D = Distance
    requires selected < bound
    terminates
{
    proof { assert exists(index, bound, D.after(index) == selected + 1, selected) }
}

function wide_model(maximum: UInt64) -> () imports D = Distance
    requires maximum == 18446744073709551615
    terminates
{
    proof { assert D.after(maximum) == 18446744073709551615 + 1 }
}

function main() -> UInt8 {
    let data: [UInt8; 4] = [4, 128, 255, 65]
    if planned(5, -10, 3) == -12 and observed(&data[1..4], 1) == 255 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_check_and_erase_public_integer_model_functions() {
    let fixture = Fixture::new();
    let package = fixture.0.join("model-integer");
    let contract = package.join("packages/example/distance/1.0.0");
    let provider = package.join("packages/example/inline-distance/1.0.0");
    for (path, name) in [
        (&contract, "example/distance"),
        (&provider, "example/inline-distance"),
    ] {
        fs::create_dir_all(path).unwrap();
        fs::write(path.join("package.truss"), format!("package {name:?} {{}}")).unwrap();
    }
    let contract_source = contract.join("module.truss");
    let provider_source = provider.join("module.truss");
    fs::write(&contract_source, INTEGER_CONTRACT).unwrap();
    fs::write(&provider_source, INTEGER_PROVIDER).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "model-integer" {
        requires Distance from "example/distance" version "1.0.0"
        bind Distance to provider "example/inline-distance" version "1.0.0"
    }"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, INTEGER_CALLER).unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let image = package.join("build/aarch64-apple-darwin/model-integer");
    let without_definitions = INTEGER_CONTRACT
        [INTEGER_CONTRACT.find("    function move_point").unwrap()..]
        .replace("translated(first, last, shift)", "last - first + shift")
        .replace("byte_at(data, index)", "data[index]");
    let inline_contract = format!("contract Distance {{\n{without_definitions}");
    let inline_caller = INTEGER_CALLER
        .replace("D.translated(first, last, shift)", "last - first + shift")
        .replace("D.signed_delta(first, last)", "(last - first)")
        .replace("D.byte_at(data, index)", "data[index]")
        .replace("D.after(index)", "index + 1")
        .replace("D.after(maximum)", "maximum + 1");
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
        let modeled = fs::read(&image).unwrap();
        fs::write(&contract_source, &inline_contract).unwrap();
        fs::write(&entry, &inline_caller).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        let inlined = fs::read(&image).unwrap();
        assert_eq!(
            &modeled[machine_text_range(&modeled)],
            &inlined[machine_text_range(&inlined)]
        );
        fs::write(&entry, INTEGER_CALLER).unwrap();
        for changed in [
            INTEGER_CONTRACT.replace("last - first", "signed_delta(first, last)"),
            INTEGER_CONTRACT.replace(
                "-> Integer {\n        last - first",
                "-> UInt64 {\n        last - first",
            ),
            INTEGER_CONTRACT.replace("last - first", "true"),
            INTEGER_CONTRACT.replace("last - first", "last - first + 1"),
            INTEGER_CONTRACT.replace(
                "contract Distance {",
                "contract Distance {\n    model function unused_choice(x: UInt64) -> Integer { if x < 2 { 1 } else { 0 } }",
            ),
        ] {
            fs::write(&contract_source, changed).unwrap();
            succeed(run(compiler, &["lock"]));
            assert!(!run(compiler, &["check"]).status.success());
        }
        fs::write(&contract_source, INTEGER_CONTRACT).unwrap();
        succeed(run(compiler, &["lock"]));
        for changed in [
            INTEGER_CALLER.replace(
                "D.move_point(first, last, shift)",
                "D.translated(first, last, shift)",
            ),
            INTEGER_CALLER.replace(
                "proof { assert inspected == D.byte_at(data, index) }",
                "let end = data.len\n    proof { assert inspected == D.byte_at(data, end) }",
            ),
            INTEGER_CALLER.replace("== selected + 1, selected", "== selected + 2, selected"),
        ] {
            fs::write(&entry, changed).unwrap();
            assert!(!run(compiler, &["check"]).status.success());
        }
        fs::write(&entry, INTEGER_CALLER).unwrap();
    }
    let evidence = fixture.0.join("integer.caller");
    let alternate = fixture.0.join("integer-alternate.caller");
    let evidence_path = evidence.to_str().unwrap();
    succeed(run(c0, &["prove-caller", "-o", evidence_path]));
    let approved = fs::read(&evidence).unwrap();
    let pin = truss::digest::sha256(&approved).to_string();
    fs::write(
        &provider_source,
        INTEGER_PROVIDER.replace("right - left + shift", "shift + (right - left)"),
    )
    .unwrap();
    succeed(run(c0, &["lock"]));
    succeed(run(
        c0,
        &[
            "check-caller",
            "--caller-evidence",
            evidence_path,
            "--caller-pin",
            &pin,
        ],
    ));
    succeed(run(
        c0,
        &["prove-caller", "-o", alternate.to_str().unwrap()],
    ));
    assert_eq!(approved, fs::read(alternate).unwrap());
}

#[test]
fn both_compilers_require_checked_provider_proofs_for_opaque_lemmas() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let contract = r#"enum Handoff { Moved(BoxState) }
    contract BoxFacts {
        opaque resource type BoxState
        model predicate vacant(boxed: &BoxState) { abstract }
        model predicate seen(boxed: &BoxState, n: UInt64) { abstract }
        model lemma from_witness(boxed: &BoxState, n: UInt64) {
            requires seen(boxed, n) ensures seen(boxed, n) proof { abstract }
        }
        model predicate retained(next: &BoxState, before: &BoxState) { abstract }
        model predicate zero(boxed: &BoxState, n: UInt64) { abstract }
        model lemma empty_zero(boxed: &BoxState, n: UInt64) {
            requires vacant(boxed) requires n == 0
            ensures zero(boxed, n)
            proof { abstract }
        }
        model lemma transfer_zero(next: &BoxState, before: &BoxState, n: UInt64) {
            requires retained(next, before) requires zero(before, n)
            ensures zero(next, n)
            proof { abstract }
        }
        function move_box(boxed: BoxState) -> Handoff
            ensures match result { Moved(next) => retained(next, old(boxed)) }
    }"#;
    let provider = r#"implementation Packed of BoxFacts {
        representation BoxState { words: Storage<UInt64> }
        const WORD_BITS: UInt64 = 8 * 8
        model predicate vacant(boxed: &BoxState) { boxed.words.len == 0 }
        model predicate seen(boxed: &BoxState, n: UInt64) { exists(i, boxed.words.len, boxed.words[i] == n) }
        model lemma from_witness(boxed: &BoxState, n: UInt64) {
            assert eliminate(i, boxed.words.len, boxed.words[i] == n, seen(boxed, n),
                witness(j, boxed.words.len, boxed.words[j] == n, i))
        }
        model predicate retained(next: &BoxState, before: &BoxState) { next.words.len == before.words.len }
        model lemma transfer_zero(next: &BoxState, before: &BoxState, n: UInt64) { assert next.words.len == n }
        function move_box(boxed: BoxState) -> Handoff { Moved(boxed) }
        model predicate zero(boxed: &BoxState, n: UInt64) { boxed.words.len == n }
        model lemma empty_zero(boxed: &BoxState, n: UInt64) { assert boxed.words.len == n }
    }"#;
    let client = r#"function use_fact(boxed: &B.BoxState, n: UInt64) -> () imports B = BoxFacts
        requires B.vacant(boxed) requires n == 0 ensures B.zero(boxed, n)
        { proof { apply B.empty_zero(boxed, n) } }
        function after_move(boxed: B.BoxState, n: UInt64) -> B.BoxState imports B = BoxFacts
            requires B.zero(boxed, n)
            ensures B.zero(result, n)
        {
            match B.move_box(boxed) {
                Moved(next) => { proof { apply B.transfer_zero(next, old(boxed), n) } next },
            }
        }
        function main() -> UInt8 { 0 }
    "#;
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", c1.as_path()),
    ] {
        let pkg = fixture.0.join(stage);
        let public = pkg.join("packages/demo/facts/1.0.0");
        let private = pkg.join("packages/demo/packed/1.0.0");
        fs::create_dir_all(&public).unwrap();
        fs::create_dir_all(&private).unwrap();
        fs::write(public.join("package.truss"), "package \"demo/facts\" {}").unwrap();
        fs::write(private.join("package.truss"), "package \"demo/packed\" {}").unwrap();
        fs::write(public.join("module.truss"), contract).unwrap();
        fs::write(private.join("module.truss"), provider).unwrap();
        fs::write(
            pkg.join("package.truss"),
            r#"package "opaque-lemma" {
            requires BoxFacts from "demo/facts" version "1.0.0"
            bind BoxFacts to provider "demo/packed" version "1.0.0"
        }"#,
        )
        .unwrap();
        let public_command =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&public).args(args));
        succeed(public_command(&["lock"]));
        succeed(public_command(&["proof", "update"]));
        // A checked interface carries no theorem for any abstract lemma.
        let evidence = fs::read(public.join("package.proof")).unwrap();
        assert_eq!(evidence, super::package_proof::TEXT_PROOF_HEADER.as_bytes());
        succeed(public_command(&["check", "--replay-only"]));
        let entry = pkg.join("main.truss");
        fs::write(&entry, client).unwrap();
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&pkg).args(args));
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        fs::write(
            &entry,
            client.replace(" proof { apply B.empty_zero(boxed, n) } ", ""),
        )
        .unwrap();
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.postcondition"],
        );
        fs::write(
            &entry,
            client.replace(
                "transfer_zero(next, old(boxed), n)",
                "transfer_zero(next, next, n)",
            ),
        )
        .unwrap();
        assert!(
            !run(&["check"]).status.success(),
            "{stage} discarded the required old owner"
        );
        fs::write(&entry, client).unwrap();
        fs::write(
            public.join("module.truss"),
            contract.replace(
                "requires n == 0",
                "requires boxed.words.len == 0 and n == 0",
            ),
        )
        .unwrap();
        succeed(run(&["lock"]));
        assert!(
            !run(&["check"]).status.success(),
            "{stage} admitted a private field in public premises"
        );
        fs::write(public.join("module.truss"), contract).unwrap();
        for bad in [
            provider.replace("assert boxed.words.len == n", "assert boxed.words.len != n"),
            provider.replace("boxed.words.len == n }\n        model lemma", "boxed.words.len != n }\n        model lemma"),
            provider.replace("model lemma empty_zero(boxed: &BoxState, n: UInt64) { assert boxed.words.len == n }", ""),
            provider.replace("model lemma empty_zero(boxed: &BoxState, n: UInt64)", "model lemma empty_zero(boxed: &BoxState, n: UInt16)"),
        ] {
            fs::write(private.join("module.truss"), bad).unwrap();
            succeed(run(&["lock"]));
            assert!(!run(&["check"]).status.success(), "{stage} accepted an unproved lemma");
            assert!(!run(&["check", "--replay-only"]).status.success());
        }
    }
}

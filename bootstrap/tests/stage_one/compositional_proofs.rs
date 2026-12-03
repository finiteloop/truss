use super::*;

#[test]
fn both_compilers_use_projected_prefixes_in_scoped_proofs() {
    let source = r#"
record Binding { key: UInt64, value: UInt64 }
function excludes(rows: &Slice<Binding>, key: UInt64) -> UInt8
    effects { read(rows) }
    requires forall(r, rows.len, rows[r].key != key)
    ensures forall(i, snapshot(rows).len, snapshot(rows)[i].key != key)
    terminates
{
    proof { assert prove_forall(i, rows.len, rows[i].key != key,
        instantiate(r, rows.len, rows[r].key != key, i)) }
    0
}
function main() -> UInt8 { 0 }
"#;
    check_source_proof_parity(
        source,
        [
            source.replace(
                "requires forall(r, rows.len, rows[r].key",
                "requires forall(r, rows.len, rows[r].value",
            ),
            source.replace(
                "requires forall(r, rows.len, rows[r].key != key)",
                "requires key == 0",
            ),
            source.replace(
                "requires forall(r, rows.len,",
                "requires rows.len != 0 and forall(r, rows.len - 1,",
            ),
            source.replace("rows: &Slice<Binding>", "rows: &mutable Slice<Binding>")
                .replace("effects { read(rows) }", "effects { read(rows), write(rows) }")
                .replace("    proof {", "    if rows.len != 0 { rows[0] = Binding { key: key, value: 0 } }\n    proof {"),
        ],
    );
}

const SOURCE: &str = r#"
function keep(s: &Slice<UInt8>) -> UInt8
    effects { read(s) }
    requires forall(i, s.len, forall(j, i, s[j] != s[i]))
    ensures forall(upper, s.len, forall(lower, upper, s[lower] != s[upper]))
    terminates
{ 0 }

function distinct_at(s: &Slice<UInt8>, a: UnsignedWord, b: UnsignedWord) -> UInt8
    effects { read(s) }
    requires b < a and a < s.len
    requires forall(i, s.len, forall(j, i, s[j] != s[i]))
    ensures s[b] != s[a]
    terminates
{
    proof { assert instantiate(i, s.len, forall(j, i, s[j] != s[i]), a, b) }
    0
}

function main() -> UInt8 { 0 }
"#;

const FILL: &str = include_str!("../fixtures/compositional-fill.truss");

const RANKED_CONTRACT: &str = r#"
contract Rank {
    model function tally(n: UInt64) -> Integer decreases n {
        if n == 0 { 0 } else { tally(n - 1) + 1 }
    }
    model predicate starts_with(words: Seq<UInt64>, end: UInt64) {
        end <= words.len
    }
    function ready() -> UInt8 ensures result == 0
}
"#;

#[test]
fn both_compilers_exchange_the_bounds_for_a_mutating_program() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-store");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-store" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function replace(words: &mutable Slice<UInt64>, place: UInt64, other: UInt64, value: UInt64) -> UInt64
    requires place < other and other < words.len
    ensures result == old(words[place])
        and snapshot(words) == update(old(snapshot(words)), other, value)
    terminates
    effects { read(words), write(words) }
{
    let previous = words[place]
    words[other] = value
    previous
}
function main() -> UInt8 {
    let mutable words: [UInt64; 2] = [3, 7]
    let old_value = replace(&mutable words, 0, 1, 11)
    if old_value == 3 and words[0] == 3 and words[1] == 11 { 0 } else { 1 }
}
"#;
    let project = |compiler: &Path| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg("portable-program")
                .arg(&package)
                .arg("replace"),
        )
    };
    let update = |source: &str| {
        fs::write(&entry, source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };
    update(source);
    let bootstrap_subject = fixture.0.join("store-bootstrap.judgments");
    let self_hosted_subject = fixture.0.join("store-self-hosted.judgments");
    let approved = succeed(project(bootstrap));
    let projected = succeed(project(&self_hosted));
    assert_eq!(projected, approved);
    assert_eq!(&approved[..8], b"TRJDS\x01\0\0");
    assert_eq!(u16::from_le_bytes(approved[40..42].try_into().unwrap()), 2);
    fs::write(&bootstrap_subject, &approved).unwrap();
    fs::write(&self_hosted_subject, &projected).unwrap();
    let proof = fixture.0.join("store.proof");
    for (producer, producer_subject, consumer, consumer_subject) in [
        (
            bootstrap,
            &bootstrap_subject,
            self_hosted.as_path(),
            &self_hosted_subject,
        ),
        (
            self_hosted.as_path(),
            &self_hosted_subject,
            bootstrap,
            &bootstrap_subject,
        ),
    ] {
        let bytes = succeed(bounded_output(
            Command::new(producer)
                .arg("prove-portable")
                .arg(producer_subject),
        ));
        fs::write(&proof, &bytes).unwrap();
        let replay = || {
            bounded_output(
                Command::new(consumer)
                    .arg("replay-portable")
                    .arg(consumer_subject)
                    .arg(&proof),
            )
        };
        succeed(replay());
        let mut missing = bytes.clone();
        missing[40..42].copy_from_slice(&1_u16.to_le_bytes());
        fs::write(&proof, missing).unwrap();
        assert_rejected(&replay(), &["portable"]);
        let second = 44 + usize::from(u16::from_le_bytes(bytes[42..44].try_into().unwrap()));
        assert_eq!(&bytes[44..52], b"TRLGC\x02\0\0");
        assert_eq!(&bytes[second + 2..second + 10], b"TRLGC\x01\0\0");
        let swapped = [&bytes[..42], &bytes[second..], &bytes[42..second]].concat();
        fs::write(&proof, swapped).unwrap();
        assert_rejected(&replay(), &["portable"]);
        let mut downgraded = bytes.clone();
        downgraded[49] = 1;
        fs::write(&proof, downgraded).unwrap();
        assert_rejected(&replay(), &["portable"]);
        let mut wrong = bytes.clone();
        wrong[second + 2 + 8] ^= 1;
        fs::write(&proof, wrong).unwrap();
        assert_rejected(&replay(), &["portable"]);
        fs::write(&proof, bytes).unwrap();
    }
    for compiler in [bootstrap, self_hosted.as_path()] {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("run"),
        ));
    }
    update(&source.replace("words[other] = value", "words[place] = value"));
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(&project(compiler), &["portable program write frame"]);
    }

    update(&format!(
        "{source}\n// A new source identity with the same bounds and frame.\n"
    ));
    let changed = succeed(project(bootstrap));
    assert_eq!(changed, succeed(project(&self_hosted)));
    assert_ne!(changed[8..40], approved[8..40]);
    assert_eq!(changed[40..], approved[40..]);
    fs::write(&self_hosted_subject, changed).unwrap();
    assert_rejected(
        &bounded_output(
            Command::new(&self_hosted)
                .arg("replay-portable")
                .arg(&self_hosted_subject)
                .arg(&proof),
        ),
        &["portable"],
    );

    // Projection reconstructs the remaining obligations before ordinary
    // proof search. Neither compiler can derive them under weak premises.
    update(&source.replace("place < other and other < words.len", "place < other"));
    let unproved = succeed(project(bootstrap));
    assert_eq!(unproved, succeed(project(&self_hosted)));
    fs::write(&self_hosted_subject, unproved).unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(
            &bounded_output(
                Command::new(compiler)
                    .arg("prove-portable")
                    .arg(&self_hosted_subject),
            ),
            &["portable"],
        );
    }
}

#[test]
fn both_compilers_replay_branch_local_store_bounds() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-store-branch");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-store-branch" {}"#,
    )
    .unwrap();
    let source = r#"
function replace(words: &mutable Slice<UInt64>, place: UInt64, fallback: UInt64, value: UInt64) -> UInt64
    requires fallback < words.len
    ensures if place == fallback {
        result == old(words[place])
            and snapshot(words) == update(old(snapshot(words)), place, value)
    } else {
        result == old(words[fallback])
            and snapshot(words) == update(old(snapshot(words)), fallback, value)
    }
    terminates
    effects { read(words), write(words) }
{
    let preferred = place
    let fallback_entry = words[fallback]
    if preferred == fallback {
        let previous = words[preferred]
        words[preferred] = value
        previous
    } else {
        words[fallback] = value
        fallback_entry
    }
}
function main() -> UInt8 {
    let mutable words: [UInt64; 2] = [3, 7]
    let found = replace(&mutable words, 1, 1, 11)
    let other = replace(&mutable words, 99, 0, 22)
    if found == 7 and other == 3 and words[0] == 22 and words[1] == 11 { 0 } else { 1 }
}
"#;
    let update = |source: &str| {
        fs::write(package.join("main.truss"), source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };
    let project = |compiler: &Path| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg("portable-program")
                .arg(&package)
                .arg("replace"),
        )
    };
    update(source);
    let from_bootstrap = succeed(project(bootstrap));
    let from_self_hosted = succeed(project(&self_hosted));
    assert_eq!(from_bootstrap, from_self_hosted);
    assert_eq!(&from_bootstrap[..8], b"TRJDS\x01\0\0");
    let word = |bytes: &[u8], at: usize| {
        usize::from(u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap()))
    };
    assert_eq!(word(&from_bootstrap, 40), 4);
    let mut first = 42;
    // The prefix load has no local hypothesis. The next two sites belong
    // to the equality arm, and the last belongs to the opposite arm.
    for guard in [None, Some(12), Some(12), Some(11)] {
        let end = first + 2 + word(&from_bootstrap, first);
        let root = &from_bootstrap[first + 2..end];
        let parameters = usize::from(root[8]);
        let nodes = word(root, 9);
        assert_eq!(word(root, 11), if guard.is_some() { 2 } else { 1 });
        if let Some(tag) = guard {
            let selected = word(root, 13 + parameters + 7 * nodes + 2);
            assert_eq!(root[13 + parameters + 7 * selected], tag);
        }
        first = end;
    }
    assert_eq!(first, from_bootstrap.len());
    let bootstrap_subject = fixture.0.join("branch-bootstrap.judgments");
    let self_hosted_subject = fixture.0.join("branch-self-hosted.judgments");
    fs::write(&bootstrap_subject, from_bootstrap).unwrap();
    fs::write(&self_hosted_subject, from_self_hosted).unwrap();
    let proof = fixture.0.join("branch.proof");
    for (producer, subject, consumer, expected) in [
        (
            bootstrap,
            &bootstrap_subject,
            self_hosted.as_path(),
            &self_hosted_subject,
        ),
        (
            self_hosted.as_path(),
            &self_hosted_subject,
            bootstrap,
            &bootstrap_subject,
        ),
    ] {
        fs::write(
            &proof,
            succeed(bounded_output(
                Command::new(producer).arg("prove-portable").arg(subject),
            )),
        )
        .unwrap();
        succeed(bounded_output(
            Command::new(consumer)
                .arg("replay-portable")
                .arg(expected)
                .arg(&proof),
        ));
        succeed(bounded_output(
            Command::new(producer).current_dir(&package).arg("run"),
        ));
    }
    for (changed, diagnostic) in [
        (
            source.replace("preferred == fallback", "preferred != fallback"),
            "write frame",
        ),
        (
            source.replace("words[fallback] = value", "words[place] = value"),
            "write frame",
        ),
        (
            source.replace("        fallback_entry\n", "        value\n"),
            "result differs",
        ),
    ] {
        update(&changed);
        for compiler in [bootstrap, self_hosted.as_path()] {
            assert_rejected(&project(compiler), &[diagnostic]);
        }
    }
    let unproved = source
        .replace("words[fallback] = value", "words[place] = value")
        .replace(")), fallback, value)", ")), place, value)");
    update(&unproved);
    let changed = succeed(project(bootstrap));
    assert_eq!(changed, succeed(project(&self_hosted)));
    fs::write(&self_hosted_subject, changed).unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(
            &bounded_output(
                Command::new(compiler)
                    .arg("prove-portable")
                    .arg(&self_hosted_subject),
            ),
            &["portable"],
        );
    }
}

#[test]
fn both_compilers_check_portable_whole_view_calls() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-store-call");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-store-call" {}"#,
    )
    .unwrap();
    let source = r#"
function put(words: &mutable Slice<UInt64>, value: UInt64, at: UInt64) -> UInt64
    requires at < words.len
    requires value != 0
    ensures result == old(words[at]) and snapshot(words) == update(old(snapshot(words)), at, value)
    terminates
    effects { read(words), write(words) }
{
    let previous = words[at]
    words[at] = value
    previous
}
function replace(words: &mutable Slice<UInt64>, place: UInt64, replacement: UInt64) -> UInt64
    requires place < words.len
    requires replacement != 0
    ensures result == old(words[place])
        and snapshot(words) == update(old(snapshot(words)), place, replacement)
    terminates
    effects { read(words), write(words) }
{
    let alias = place
    put(&mutable words, replacement, alias)
}
function main() -> UInt8 {
    let mutable words: [UInt64; 2] = [3, 7]
    let previous = replace(&mutable words, 1, 11)
    if previous == 7 and words[0] == 3 and words[1] == 11 { 0 } else { 1 }
}
"#;
    let update = |source: &str| {
        fs::write(package.join("main.truss"), source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };
    let project = |compiler: &Path, name: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg("portable-program")
                .arg(&package)
                .arg(name),
        )
    };
    update(source);
    let approved = succeed(project(bootstrap, "replace"));
    let projected = succeed(project(&self_hosted, "replace"));
    assert_eq!(approved, projected);
    assert_eq!(&approved[..8], b"TRJDS\x01\0\0");
    // Two bounds in the helper, followed by both instantiated premises.
    assert_eq!(u16::from_le_bytes(approved[40..42].try_into().unwrap()), 4);
    let bootstrap_subject = fixture.0.join("call-bootstrap.judgments");
    let self_hosted_subject = fixture.0.join("call-self-hosted.judgments");
    fs::write(&bootstrap_subject, approved).unwrap();
    fs::write(&self_hosted_subject, projected).unwrap();
    let evidence = fixture.0.join("call.proof");
    for (producer, subject, consumer, other_subject) in [
        (
            bootstrap,
            &bootstrap_subject,
            self_hosted.as_path(),
            &self_hosted_subject,
        ),
        (
            self_hosted.as_path(),
            &self_hosted_subject,
            bootstrap,
            &bootstrap_subject,
        ),
    ] {
        let proof = succeed(bounded_output(
            Command::new(producer).arg("prove-portable").arg(subject),
        ));
        fs::write(&evidence, proof).unwrap();
        succeed(bounded_output(
            Command::new(consumer)
                .arg("replay-portable")
                .arg(other_subject)
                .arg(&evidence),
        ));
        succeed(bounded_output(
            Command::new(producer).current_dir(&package).arg("run"),
        ));
    }

    update(&source.replace("    requires replacement != 0\n", ""));
    let weakened = succeed(project(bootstrap, "replace"));
    assert_eq!(weakened, succeed(project(&self_hosted, "replace")));
    fs::write(&self_hosted_subject, weakened).unwrap();
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(
            &bounded_output(
                Command::new(compiler)
                    .arg("prove-portable")
                    .arg(&self_hosted_subject),
            ),
            &["portable"],
        );
        assert_rejected(
            &bounded_output(Command::new(compiler).current_dir(&package).arg("check")),
            &["precondition"],
        );
    }
    update(&source.replace("words[at] = value", "words[0] = value"));
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(&project(compiler, "replace"), &["write frame"]);
    }
    let outer = r#"
function outer(words: &mutable Slice<UInt64>, place: UInt64, replacement: UInt64) -> UInt64
    requires place < words.len
    requires replacement != 0
    ensures result == old(words[place])
        and snapshot(words) == update(old(snapshot(words)), place, replacement)
    terminates
    effects { read(words), write(words) }
{
    replace(&mutable words, place, replacement)
}
"#;
    update(&source.replace("function main()", &format!("{outer}\nfunction main()")));
    for compiler in [bootstrap, self_hosted.as_path()] {
        assert_rejected(&project(compiler, "outer"), &["portable"]);
    }
}

#[test]
fn both_compilers_rebase_portable_mutable_subview_calls() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-subview-call");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-subview-call" {}"#,
    )
    .unwrap();
    let source = r#"
function put(words: &mutable Slice<UInt64>, value: UInt64, at: UInt64) -> UInt64
    requires at < words.len
    requires value != 0
    ensures result == old(words[at]) and snapshot(words) == update(old(snapshot(words)), at, value)
    terminates
    effects { read(words), write(words) }
{
    let previous = words[at]
    words[at] = value
    previous
}
function replace(words: &mutable Slice<UInt64>, first: UInt64, last: UInt64,
    place: UInt64, replacement: UInt64) -> UInt64
    requires first <= last
    requires last <= words.len
    requires place < to_natural(last) - first
    requires replacement != 0
    ensures result == old(words[to_natural(first) + place])
        and snapshot(words) == update(old(snapshot(words)), to_natural(first) + place, replacement)
    terminates
    effects { read(words), write(words) }
{
    let begin = first
    let finish = last
    let index = place
    put(&mutable words[begin..finish], replacement, index)
}
function main() -> UInt8 {
    let mutable words: [UInt64; 4] = [3, 7, 13, 19]
    let previous = replace(&mutable words, 1, 3, 1, 11)
    if previous == 13 and words[0] == 3 and words[1] == 7
        and words[2] == 11 and words[3] == 19 { 0 } else { 1 }
}
"#;
    let update = |source: &str| {
        fs::write(package.join("main.truss"), source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };
    let project = |compiler: &Path| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg("portable-program")
                .arg(&package)
                .arg("replace"),
        )
    };
    let subjects = [
        fixture.0.join("subview-bootstrap.judgments"),
        fixture.0.join("subview-self-hosted.judgments"),
    ];
    let proofs = [
        fixture.0.join("subview-bootstrap.proof"),
        fixture.0.join("subview-self-hosted.proof"),
    ];
    let compilers = [bootstrap, self_hosted.as_path()];
    update(source);
    let approved = succeed(project(bootstrap));
    assert_eq!(approved, succeed(project(&self_hosted)));
    // Helper accesses, ordered and in-parent endpoints, then helper requirements.
    assert_eq!(u16::from_le_bytes(approved[40..42].try_into().unwrap()), 6);
    for (index, compiler) in compilers.into_iter().enumerate() {
        fs::write(&subjects[index], &approved).unwrap();
        let proof = succeed(bounded_output(
            Command::new(compiler)
                .arg("prove-portable")
                .arg(&subjects[index]),
        ));
        fs::write(&proofs[index], proof).unwrap();
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("run"),
        ));
    }
    let replay = |index: usize| {
        bounded_output(
            Command::new(compilers[index])
                .arg("replay-portable")
                .arg(&subjects[index])
                .arg(&proofs[1 - index]),
        )
    };
    for index in 0..2 {
        succeed(replay(index));
    }

    for unsafe_source in [
        source.replace("    requires last <= words.len\n", ""),
        source.replace("    requires place < to_natural(last) - first\n", ""),
        source.replace("    requires replacement != 0\n", ""),
        source
            .replace("words[begin..finish]", "words[finish..begin]")
            .replace("to_natural(first) + place", "to_natural(last) + place"),
    ] {
        update(&unsafe_source);
        let weakened = succeed(project(bootstrap));
        assert_eq!(weakened, succeed(project(&self_hosted)));
        for (index, compiler) in compilers.into_iter().enumerate() {
            fs::write(&subjects[index], &weakened).unwrap();
            assert_rejected(&replay(index), &["portable"]);
            assert_rejected(
                &bounded_output(
                    Command::new(compiler)
                        .arg("prove-portable")
                        .arg(&subjects[index]),
                ),
                &["portable"],
            );
            let checked = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            assert!(!checked.status.success(), "{checked:?}");
        }
    }
    for (mutated, diagnostic) in [
        (
            source.replace(
                "to_natural(first) + place, replacement",
                "place, replacement",
            ),
            "write frame",
        ),
        (
            source.replace("old(words[to_natural(first) + place])", "old(words[place])"),
            "result",
        ),
    ] {
        update(&mutated);
        for compiler in compilers {
            assert_rejected(&project(compiler), &[diagnostic]);
        }
    }
}

#[test]
fn both_compilers_compose_earlier_model_lemmas() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("lemma-composition");
    let contract = package.join("packages/test/ordered-lemmas/1.0.0");
    let provider = package.join("packages/test/inline-ordered-lemmas/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "lemma-composition" {
            requires Ordered from "test/ordered-lemmas" version "1.0.0"
            bind Ordered to provider "test/inline-ordered-lemmas" version "1.0.0"
        }"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "test/ordered-lemmas" {}"#,
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "test/inline-ordered-lemmas" {}"#,
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        "implementation Inline of Ordered { function ready() -> UInt8 { 0 } }",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        "function main() -> UInt8 imports O = Ordered { O.ready() }",
    )
    .unwrap();

    let earlier = r#"
        model lemma positive(words: Seq<UInt64>, at: UInt64) {
            requires at < words.len
            requires words[at] == 7
            ensures words[at] > 0
            proof { assert words[at] > 0 }
        }
    "#;
    let later = r#"
        model lemma prefix(words: Seq<UInt64>, extent: UInt64) {
            requires extent <= words.len
            requires forall(j, extent, words[j] == 7)
            ensures forall(i, extent, words[i] > 0)
            proof {
                assert prove_forall(i, extent, words[i] > 0,
                    instantiate(j, extent, words[j] == 7, i) and using(positive(words, i)))
            }
        }
    "#;
    let window = r#"
        model lemma fits_window(values: Seq<UInt64>, extent: UInt64) {
            requires 1 <= extent and extent <= values.len
            requires if 0 < slice(values, 0, extent).len { values[0] == 7 } else { false }
            ensures values[0] > 0
            proof {
                assert values[0] == 7
                assert values[0] > 0
            }
        }

        model lemma use_window(values: Seq<UInt64>, extent: UInt64) {
            requires 1 <= extent and extent <= values.len
            requires values[0] == 7
            ensures values[0] > 0
            proof { assert using(fits_window(values, extent)) }
        }
    "#;
    let sources = |first: &str, second: &str| {
        format!(
            "contract Ordered {{ {first} {second} {window} function ready() -> UInt8 ensures result == 0 }}"
        )
    };
    let entry = contract.join("module.truss");
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, sources(earlier, later)).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/lemma-composition"),
        )));

        let unchecked = later.replace("instantiate(j, extent, words[j] == 7, i) and ", "");
        let recursive = later.replace("using(positive(words, i))", "using(prefix(words, extent))");
        for rejected in [
            sources(later, earlier),
            sources(earlier, &unchecked),
            sources(earlier, &recursive),
        ] {
            fs::write(&entry, rejected).unwrap();
            succeed(provider_cli(&package, "lock", &[]));
            assert_rejected(&run(&["check"]), &["lemma", "proof"]);
        }
        let false_premise =
            sources(earlier, later).replace("requires values[0] == 7", "requires values[0] == 8");
        fs::write(&entry, false_premise).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["\"code\":\"proof.assertion\""],
        );
    }
}

#[test]
fn both_compilers_compare_ranked_results_on_equal_byte_windows() {
    let fixture = Fixture::new();
    let package = fixture.0.join("ranked-byte-windows");
    let contract = package.join("packages/test/ranked-window/1.0.0");
    let provider = package.join("packages/test/ranked-window-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "ranked-byte-windows" {
            requires Window from "test/ranked-window" version "1.0.0"
            bind Window to provider "test/ranked-window-inline" version "1.0.0"
        }"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "test/ranked-window" {}"#,
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        r#"
contract Window {
    model function fingerprint(bytes: Seq<UInt8>, count: UInt64) -> UInt64
        requires count <= bytes.len
        decreases count
    {
        if count == 0 { 14695981039346656037 } else {
            wrapping_multiply<UInt64>(
                bitwise_xor<UInt64>(fingerprint(bytes, count - 1), bytes[count - 1]), 1099511628211)
        }
    }
    function ready() -> UInt8 ensures result == 0
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "test/ranked-window-inline" {}"#,
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        "implementation Inline of Window { function ready() -> UInt8 { 0 } }",
    )
    .unwrap();
    let main = package.join("main.truss");
    let source = r#"
function equal_windows(left: &mutable Slice<UInt8>, right: &Slice<UInt8>, count: UInt64) -> ()
    imports W = Window effects { read(left), write(left), read(right) }
    requires 0 < count
    requires to_natural(count) + 1 <= left.len and to_natural(count) + 3 <= right.len
    requires same_bytes(left, 1, right, 2, count)
{
    let left_end = count + 1
    let right_end = count + 2
    proof {
        assert W.fingerprint(slice(snapshot(left), 1, left_end), count)
            == W.fingerprint(slice(snapshot(right), 2, right_end), count)
    }
}

function main() -> UInt8 imports W = Window { W.ready() }
"#;
    fs::write(&main, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&main, source).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/ranked-byte-windows"),
        )));
        for rejected in [
            source.replace(
                "same_bytes(left, 1, right, 2, count)",
                "same_bytes(left, 1, right, 3, count)",
            ),
            source.replace("    proof {", "    left[1] = 255\n    proof {"),
        ] {
            fs::write(&main, rejected).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["\"code\":\"proof.assertion\""],
            );
        }
    }
}

#[test]
fn both_compilers_reject_unrepresentable_model_arguments() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("model-arguments");
    let contract = package.join("packages/test/finite-model/1.0.0");
    let provider = package.join("packages/test/finite-model-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "model-arguments" {
            requires Finite from "test/finite-model" version "1.0.0"
            bind Finite to provider "test/finite-model-inline" version "1.0.0"
        }"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "test/finite-model" {}"#,
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "test/finite-model-inline" {}"#,
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        "implementation Inline of Finite { function ready() -> UInt8 { 0 } }",
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        r#"
contract Finite {
    model lemma fits(index: UInt64) {
        ensures index <= 18446744073709551615
        proof { assert index <= 18446744073709551615 }
    }
    model lemma fitting_length(values: Seq<UInt8>) {
        ensures values.len <= 18446744073709551615
        proof { assert values.len <= 18446744073709551615 }
    }
    model function length(values: Seq<UInt8>) -> UInt64 decreases 0 { values.len }
    function ready() -> UInt8 ensures result == 0
}
"#,
    )
    .unwrap();
    let main = package.join("main.truss");
    let accepted = r#"
function fit(values: &Slice<UInt8>) -> () imports F = Finite effects { read(values) }
    ensures F.length(snapshot(values)) == values.len
{
    proof {
        apply F.fitting_length(snapshot(values))
        assert prove_forall(i, values.len, i <= 18446744073709551615, using(F.fits(i)))
        assert unfold(F.length(snapshot(values)))
    }
}
function main() -> UInt8 imports F = Finite { F.ready() }
"#;
    fs::write(&main, accepted).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        let check = || {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg("check"),
            )
        };
        fs::write(&main, accepted).unwrap();
        succeed(check());
        for rejected in [
            accepted.replacen(
                "prove_forall(i, values.len",
                "prove_forall(i, to_natural(18446744073709551615) + 2",
                1,
            ),
            r#"
function claim(a: &Slice<UInt8>, b: &Slice<UInt8>) -> ()
    imports F = Finite effects { read(a), read(b) }
    requires a.len == 18446744073709551615 and b.len == 1
    ensures to_natural(a.len) + b.len <= 18446744073709551615
{ proof { apply F.fitting_length(concat(snapshot(a), snapshot(b))) } }
function main() -> UInt8 imports F = Finite { F.ready() }
"#
            .to_owned(),
            r#"
function claim(a: &Slice<UInt8>, b: &Slice<UInt8>) -> ()
    imports F = Finite effects { read(a), read(b) }
    requires a.len == 18446744073709551615 and b.len == 1
{ proof { assert unfold(F.length(concat(snapshot(a), snapshot(b)))) } }
function main() -> UInt8 imports F = Finite { F.ready() }
"#
            .to_owned(),
        ] {
            fs::write(&main, rejected).unwrap();
            let result = check();
            let diagnostic = String::from_utf8_lossy(&result.stderr);
            assert!(
                !result.status.success() && diagnostic.contains("source verification failed"),
                "{diagnostic}"
            );
        }
    }
}

#[test]
fn sequential_receipt_pins_the_body_of_a_ranked_model_in_its_contract() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("ranked");
    let contract = package.join("packages/test/rank/1.0.0");
    let provider = package.join("packages/test/rank-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let manifest = package.join("package.truss");
    let binding = r#"package "ranked" {
        requires Rank from "test/rank" version "1.0.0"
        bind Rank to provider "test/rank-inline" version "1.0.0"
    }"#;
    fs::write(&manifest, binding).unwrap();
    fs::write(contract.join("package.truss"), "package \"test/rank\" {}").unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/rank-inline\" {}",
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        "implementation Inline of Rank { function ready() -> UInt8 { 0 } }",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function base(n: UInt64) -> UInt8
    imports R = Rank
    requires n == 0
    ensures R.tally(n) == 0
    terminates
{
    proof { assert unfold(R.tally(n)) }
    0
}
function within_start(words: &Slice<UInt64>, first: UInt64) -> UInt8
    imports R = Rank effects { read(words) }
    requires first < words.len
    ensures R.starts_with(snapshot(words), to_natural(first) + 1)
    terminates
{ 0 }
function main() -> UInt8 imports R = Rank { R.ready() }
"#,
    )
    .unwrap();
    let source = contract.join("module.truss");
    fs::write(&source, RANKED_CONTRACT).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let run_stage_one = |action: &str, options: &[&str]| {
        bounded_output(
            Command::new(&stage_one)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action)
                .args(options),
        )
    };
    succeed(run_stage_one("build", &[]));
    succeed(run_stage_one("check", &["--replay-only"]));
    succeed(bounded_output(&mut Command::new(
        package.join("build/aarch64-apple-darwin/ranked"),
    )));
    let audit = |arguments: &[&str]| {
        bounded_output(
            Command::new(env!("CARGO_BIN_EXE_truss"))
                .current_dir(&package)
                .args(["verify-core", "--sequential", "--function", "base"])
                .args(arguments),
        )
    };
    let report = String::from_utf8(succeed(audit(&[]))).unwrap();
    let digest = report
        .lines()
        .find_map(|line| line.strip_prefix("root-contract-sha256 "))
        .unwrap();
    let pinned = ["--expect-contract", digest];
    succeed(audit(&pinned));

    let evidence = fixture.0.join("ranked.proof");
    succeed(provider_cli(
        &package,
        "prove-caller",
        &["-o".as_ref(), evidence.as_os_str()],
    ));
    let receipt = fs::read(&evidence).unwrap();
    assert!(receipt.starts_with(b"TRUSCP\x03\0"));
    let check_caller = |bytes: &[u8]| {
        fs::write(&evidence, bytes).unwrap();
        let pin = truss::digest::sha256(bytes).to_string();
        provider_cli(
            &package,
            "check-caller",
            &[
                "--caller-evidence".as_ref(),
                evidence.as_os_str(),
                "--caller-pin".as_ref(),
                pin.as_ref(),
            ],
        )
    };
    succeed(check_caller(&receipt));

    let alternate = package.join("packages/test/rank-alternate/1.0.0");
    fs::create_dir_all(&alternate).unwrap();
    fs::write(
        alternate.join("package.truss"),
        "package \"test/rank-alternate\" {}",
    )
    .unwrap();
    fs::write(
        alternate.join("module.truss"),
        "implementation Alternate of Rank { function ready() -> UInt8 { let n: UInt8 = 0; n } }",
    )
    .unwrap();
    fs::write(
        &manifest,
        binding.replace("test/rank-inline", "test/rank-alternate"),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(check_caller(&receipt));

    let mut tampered = receipt.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert_rejected(&check_caller(&tampered), &["proof steps differ"]);
    let mut wrong_version = receipt.clone();
    wrong_version[6] = 2;
    assert_rejected(&check_caller(&wrong_version), &["proof steps differ"]);

    let renamed = RANKED_CONTRACT
        .replace("n: UInt64", "step: UInt64")
        .replace("decreases n", "decreases step")
        .replace("if n ==", "if step ==")
        .replace("tally(n - 1)", "tally(step - 1)");
    fs::write(&source, renamed).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(audit(&pinned));

    // The zero-argument clause still holds. The public model changes for
    // other arguments, so the approved root must reject the new definition.
    fs::write(&source, RANKED_CONTRACT.replace("+ 1", "+ 2")).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(audit(&[]));
    assert_rejected(&audit(&pinned), &["root contract differs"]);
    assert_rejected(
        &check_caller(&receipt),
        &["different approved sources or contract imports"],
    );
    fs::write(&source, RANKED_CONTRACT.replace("tally(n - 1)", "tally(n)")).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    assert_rejected(&provider_cli(&package, "check", &[]), &["rank"]);
    assert_rejected(&run_stage_one("check", &[]), &["rank", "proof"]);
    assert_rejected(
        &provider_cli(
            &package,
            "prove-caller",
            &["-o".as_ref(), evidence.as_os_str()],
        ),
        &["rank does not decrease"],
    );
}

const SCOPED_WITNESSES: &str = r#"
record Item { value: UInt64 }

function relative_value(rows: &Slice<Item>, a: UInt64, b: UInt64) -> UInt8
    effects { read(rows) }
    requires 0 < b and b < a and a < rows.len
    requires forall(i, rows.len, forall(j, i, if 0 < j { rows[j - 1].value <= rows[i].value } else { true }))
    ensures rows[b - 1].value <= rows[a].value
    terminates
{
    proof { assert instantiate(x, rows.len, forall(y, x, if 0 < y { rows[y - 1].value <= rows[x].value } else { true }), a, b) }
    0
}

function store_witness(value: UInt64, end: UInt64) -> UInt8
    requires 20 <= value and value < end
    ensures exists(i, end, i >= 20)
    terminates
{
    proof { assert witness(j, end, j >= 20, value) }
    0
}

function use_witness(end: UInt64) -> UInt8
    requires exists(i, end, i >= 20)
    ensures end >= 21
    terminates
{
    proof { assert eliminate(j, end, j >= 20, end >= 21) }
    0
}

function main() -> UInt8 { 0 }
"#;

#[test]
fn both_compilers_check_guarded_reads_and_scoped_existential_witnesses() {
    let bad_inputs = [
        (
            "if 0 < j { rows[j - 1].value <= rows[i].value } else { true }",
            "rows[j - 1].value <= rows[i].value",
        ),
        (
            "20 <= value and value < end",
            "20 <= value and value <= end",
        ),
        (
            "eliminate(j, end, j >= 20, end >= 21)",
            "eliminate(j, end, j >= 20, end >= 22)",
        ),
        (
            "eliminate(j, end, j >= 20, end >= 21)",
            "eliminate(j, end, j >= 20, j >= 20)",
        ),
    ]
    .map(|(good, bad)| {
        assert_eq!(SCOPED_WITNESSES.matches(good).count(), 1);
        SCOPED_WITNESSES.replacen(good, bad, 1)
    });
    check_source_proof_parity(SCOPED_WITNESSES, bad_inputs);
}

#[test]
fn both_compilers_preserve_scoped_record_observations() {
    let source = r#"
record Interval { lo: UInt64, hi: UInt64 }

function main() -> UInt8 {
    let untouched = Interval { lo: 51, hi: 77 }
    let mutable input: [Interval; 2] = [untouched; 2]
    input[0] = Interval { lo: 1, hi: 6 }
    input[1] = Interval { lo: 6, hi: 9 }
    proof {
        assert input[0].lo == 1 and input[0].hi == 6
        assert input[1].lo == 6 and input[1].hi == 9
        assert prove_forall(i, input.len, if i < input.len { input[i].lo < input[i].hi } else { true },
            if i == 0 { input[i].lo == 1 and input[i].hi == 6 } else {
                i == 1 and input[i].lo == 6 and input[i].hi == 9
            })
    }
    0
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replace("input[i].hi == 9", "input[i].hi == 8"),
            source
                .replace("lo: 6, hi: 9", "lo: 6, hi: 5")
                .replace("input[1].hi == 9", "input[1].hi == 5")
                .replace("input[i].hi == 9", "input[i].hi == 5"),
        ],
    );
}

#[test]
fn both_compilers_close_exact_affine_contradictions() {
    let source = r#"
function guarded_sum(a: UInt64, b: UInt64, other: UInt64) -> UInt8
    requires to_natural(a) + b < 100
    ensures forall(i, 1, to_natural(a) + b <= 100)
    terminates
{
    proof { assert prove_forall(i, 1, to_natural(a) + b <= 100, true) }
    0
}
function ordered(a: UInt64, b: UInt64, c: UInt64, other: UInt64) -> UInt8
    requires a <= b and b <= c
    ensures forall(i, 1, a <= c)
    terminates
{
    proof { assert prove_forall(i, 1, a <= c, true) }
    0
}
function main() -> UInt8 {
    if guarded_sum(5, 9, 255) == 0 { ordered(5, 9, 12, 255) } else { 1 }
}
"#;
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for (directory, compiler) in [
        ("bootstrap", bootstrap),
        ("self-hosted", stage_one.as_path()),
    ] {
        let package = fixture.0.join(directory);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            r#"package "live-affine-pairs" {}"#,
        )
        .unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, source).unwrap();
        let run = |arguments: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(arguments),
            )
        };
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        let output = package.join("build/aarch64-apple-darwin");
        succeed(bounded_output(&mut Command::new(
            output.join("live-affine-pairs"),
        )));
        if compiler == stage_one {
            let receipt = fs::read(output.join(".proof-cache")).unwrap();
            assert_eq!(receipt, b"TRAFP\x01\0\0\0\0\0\0");
        }
        for rejected in [
            // The two constant bounds sum to zero, so b + a == 99 remains possible.
            source.replace("+ b <= 100", "+ b < 99"),
            // The first coefficients cancel, but b and other are independent.
            source.replace("+ b <= 100", "+ other <= 100"),
            // Transitivity alone allows equality of all three values.
            source.replace("a <= c", "a < c"),
            // The second premise must connect the two ends of the chain.
            source.replace("b <= c", "b <= other"),
        ] {
            fs::write(&entry, rejected).unwrap();
            assert_rejected(&run(&["check"]), &["proof", "assertion"]);
        }
    }
}

#[test]
fn both_compilers_distinguish_snapshot_observations_from_current_writes() {
    let source = r#"
record Bounds { lo: UInt64, hi: UInt64 }

function put(s: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> UInt8
    effects { read(s), write(s) }
    requires at < s.len
    ensures forall(i, s.len, if i == at { s[i] == value } else { s[i] == old(s[i]) })
    terminates
{ s[at] = value; 0 }

function preserve_entry(s: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> UInt8
    effects { read(s), write(s) }
    requires at < s.len
    requires forall(i, s.len, forall(j, i, s[j] != s[i]))
    ensures forall(there, s.len, forall(here, there, old(s[here]) != old(s[there])))
    terminates
{ s[at] = value; 0 }

function keep_prefix(s: &mutable Slice<UInt8>) -> UInt8
    effects { read(s), write(s) }
    requires 3 <= s.len
    requires forall(i, 2, forall(j, i, s[j] != s[i]))
    ensures forall(i, 2, forall(j, i, s[j] != s[i]))
    terminates
{ s[2] = s[1]; 0 }

function keep_guarded_prefix(s: &mutable Slice<UInt8>, gate: UInt64) -> UInt8
    effects { read(s), write(s) }
    requires 2 <= s.len
    requires forall(i, 1, if 0 < gate { s[i] > 0 } else { true })
    ensures forall(i, 1, if 0 < gate { s[i] > 0 } else { true })
    terminates
{
    proof {
        assert instantiate(i, 1, if 0 < gate { s[i] > 0 } else { true }, 0)
        assert instantiate(i, 1, if 0 < gate { s[i] > 0 } else { true }, 0)
    }
    s[1] = 0
    0
}

function append_record(s: &mutable Slice<Bounds>, used: UInt64, pending: Bounds) -> UInt8
    effects { read(s), write(s) }
    requires used < s.len and pending.lo < pending.hi
    requires forall(i, used, if i < used { s[i].lo < s[i].hi } else { true })
    ensures forall(i, used, if i < used { s[i].lo < s[i].hi } else { true })
    terminates
{ s[used] = pending; 0 }

function main() -> UInt8 {
    let mutable s: [UInt64; 3] = [2, 3, 4]
    if put(&mutable s, 1, 9) == 0 and s[0] == 2 and s[1] == 9 and s[2] == 4 { 0 } else { 1 }
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replacen("s[at] = value", "s[at] = 0", 1),
            source.replace("old(s[here]) != old(s[there])", "s[here] != s[there]"),
            source.replace("s[2] = s[1]", "s[0] = s[1]"),
            source.replace("    s[1] = 0\n    0", "    s[0] = 0\n    0"),
            source.replace("s[used] = pending", "s[0] = Bounds { lo: 9, hi: 1 }"),
        ],
    );
}

#[test]
fn both_compilers_check_erased_sequence_equality_and_definedness() {
    let source = r#"
record Interval { lo: UInt64, hi: UInt64 }

function scalar_identity(value: UInt64) -> UInt8
    ensures concat(empty<UInt64>(), singleton<UInt64>(value)) == singleton<UInt64>(value)
    terminates
{ 0 }

function reconstruct(s: &Slice<Interval>, at: UInt64) -> UInt8
    effects { read(s) }
    requires at <= s.len
    ensures concat(slice(snapshot(s), 0, at), slice(snapshot(s), at, s.len)) == snapshot(s)
        and concat(empty<Interval>(), snapshot(s)) == snapshot(s)
    terminates
{ 0 }

function actual_store(s: &mutable Slice<UInt64>, at: UInt64, value: UInt64) -> UInt8
    effects { read(s), write(s) }
    requires at < s.len
    ensures snapshot(s) == update(old(snapshot(s)), at, value)
    terminates
{ s[at] = value; 0 }

function transfer_window(left: &Slice<UInt8>, right: &Slice<UInt8>, end: UInt64, alias: UInt64) -> UInt8
    effects { read(left), read(right) }
    requires end < left.len and end <= right.len and alias == end
    requires forall(i, 1,
        if i < 1 { slice(snapshot(left), 0, end) == slice(snapshot(right), 0, end) } else { true })
    ensures forall(i, 1,
        if i < 1 { slice(snapshot(left), 0, alias) == slice(snapshot(right), 0, end) } else { true })
    terminates
{ 0 }

function preserve_window(left: &mutable Slice<UInt8>, right: &Slice<UInt8>) -> UInt8
    effects { read(left), write(left), read(right) }
    requires 2 <= left.len and 1 <= right.len
    requires forall(i, 1,
        if i < 1 { slice(snapshot(left), 0, 1) == slice(snapshot(right), 0, 1) } else { true })
    ensures forall(i, 1,
        if i < 1 { slice(snapshot(left), 0, 1) == slice(snapshot(right), 0, 1) } else { true })
    terminates
{
    left[1] = 0
    0
}

function main() -> UInt8 {
    let mutable s: [UInt64; 3] = [2, 3, 4]
    if actual_store(&mutable s, 1, 9) == 0 and s[0] == 2 and s[1] == 9 and s[2] == 4 { 0 } else { 1 }
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replace(
                "requires at <= s.len",
                "requires at <= to_natural(s.len) + 1",
            ),
            source.replace(
                "concat(slice(snapshot(s), 0, at), slice(snapshot(s), at, s.len))",
                "concat(slice(snapshot(s), at, s.len), slice(snapshot(s), 0, at))",
            ),
            source.replace("and alias == end", "and alias <= end"),
            source.replace(
                "slice(snapshot(left), 0, alias)",
                "slice(snapshot(left), 1, to_natural(alias) + 1)",
            ),
            source.replace("left[1] = 0", "left[0] = 0"),
            source.replace("s[at] = value", "s[at] = 0"),
        ],
    );
}

#[test]
fn both_compilers_compose_slice_store_loop_and_call_frames() {
    let renamed = FILL
        .replace("clear_words", "zero_words")
        .replace("clear_at", "zero_cell")
        .replace("position", "cursor");
    let rejection = [
        // The callee's summary permits a nonzero cell after the call.
        ("words[position] == 0 and result", "result"),
        // The compiled body updates a different value.
        ("words[position] = 0", "words[position] = 1"),
        // The exit proof must have established the initialized prefix.
        ("invariant forall(i, position, words[i] == 0)", ""),
        // Strictly decreasing loop measures are a separate obligation.
        ("decreases words.len - position", "decreases 1"),
        // The resulting frame in the caller is shifted by the subview base.
        ("words[first..end]", "words[0..end]"),
    ]
    .map(|(before, after)| {
        assert_eq!(FILL.matches(before).count(), 1, "{before}");
        FILL.replacen(before, after, 1)
    });
    check_source_proof_parity(FILL, rejection);
    check_source_proof_parity(&renamed, []);
}

#[test]
fn both_compilers_check_shared_views_records_and_tagged_calls() {
    let source = include_str!("../fixtures/compositional-read-views.truss");
    check_source_proof_parity(source, [source.replace("Hit(entry.count)", "Hit(0)")]);

    let fixture = Fixture::new();
    let package = fixture.0.join("shared-view-model");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "shared-view-model" {}"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(provider_cli(&package, "build", &[]));
    let wire = String::from_utf8(succeed(provider_cli(
        &package,
        "verify-core",
        &[
            "--sequential".as_ref(),
            "--model-plan".as_ref(),
            "--function".as_ref(),
            "inspect".as_ref(),
            "--replay-only".as_ref(),
        ],
    )))
    .unwrap();
    for operation in [
        "tag-call",
        "return-tag",
        "view-field",
        "window",
        "read-call",
        "reject-tag",
    ] {
        assert!(wire.contains(&format!("[\"{operation}\"")), "{wire}");
    }
    assert!(
        wire.ends_with(",[[[],0],[[0],3],[[0,1,1,0,0],3]]]\n"),
        "{wire}"
    );
}

#[test]
fn sequential_receipt_reconstructs_a_pinned_contract_and_checks_the_call_closure() {
    let fixture = Fixture::new();
    let package = fixture.0.join("sequential");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"sequential\" {}").unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, FILL).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let audit = |arguments: &[&str]| {
        bounded_output(
            Command::new(env!("CARGO_BIN_EXE_truss"))
                .current_dir(&package)
                .args(["verify-core", "--sequential", "--function", "clear_span"])
                .args(arguments),
        )
    };
    let report = String::from_utf8(succeed(audit(&[]))).unwrap();
    let field = |prefix| {
        report
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .unwrap()
    };
    assert_eq!(field("checked-functions "), "3");
    let contract = field("root-contract-sha256 ");
    assert_eq!(contract.len(), 64);
    let pinned = ["--expect-contract", contract];
    assert_eq!(String::from_utf8(succeed(audit(&pinned))).unwrap(), report);
    let replay = ["--expect-contract", contract, "--replay-only"];
    assert_rejected(&audit(&replay), &["proof cache", "proof-cache", "evidence"]);
    let model_replay = [
        "--model-plan",
        "--expect-contract",
        contract,
        "--replay-only",
    ];
    assert_rejected(
        &audit(&model_replay),
        &["proof cache", "proof-cache", "evidence"],
    );
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .arg("build"),
    ));
    assert_eq!(String::from_utf8(succeed(audit(&replay))).unwrap(), report);
    let model = String::from_utf8(succeed(audit(&model_replay))).unwrap();
    assert!(model.starts_with("truss-sequential-model-v1\n"));
    for instruction in ["view-call", "call", "loop", "load", "store", "return"] {
        assert!(model.contains(&format!("[\"{instruction}\"")), "{model}");
    }
    let model_pinned = ["--model-plan", "--expect-contract", contract];
    assert_eq!(
        String::from_utf8(succeed(audit(&model_pinned))).unwrap(),
        model
    );

    let renamed = FILL
        .replace(
            "    let previous = words[position]",
            "    let before = words[position]",
        )
        .replace("    previous\n", "    before\n");
    fs::write(&entry, renamed).unwrap();
    let after = String::from_utf8(succeed(audit(&pinned))).unwrap();
    assert_ne!(report, after);
    assert!(after.contains(field("typed-projection-sha256 ")));
    assert_eq!(
        String::from_utf8(succeed(audit(&model_pinned))).unwrap(),
        model
    );

    let wrong_store = FILL.replace("words[position] = 0", "words[position] = 1");
    fs::write(&entry, wrong_store).unwrap();
    assert_rejected(&audit(&pinned), &["postcondition"]);
    assert_rejected(&audit(&model_pinned), &["postcondition"]);

    let weaker = FILL.replace("and forall(i, result, words[first + i] == 0)", "");
    fs::write(&entry, weaker).unwrap();
    assert_rejected(&audit(&pinned), &["root contract differs"]);
    let vacuous = FILL.replace("requires first <= end", "requires false and first <= end");
    fs::write(&entry, vacuous).unwrap();
    assert_rejected(&audit(&pinned), &["root contract differs"]);

    fs::write(
        &entry,
        r#"
function clear_span(words: &mutable Slice<UInt8>) -> UInt64
    ensures result == words.len
    terminates
    effects { read(words) }
{ words.len }
function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    succeed(audit(&[]));
    assert_rejected(
        &audit(&["--model-plan"]),
        &["outside the independent sequential model"],
    );

    fs::write(
        &entry,
        r#"
function clear_span(words: &mutable Slice<UInt64>, position: UInt64) -> UInt64
    requires position < words.len
    ensures result <= 1
    terminates
    effects { read(words), write(words) }
{
    if position < 1 and position < words.len {
        words[position] = 0
        0
    } else { 1 }
}
function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    let branch = String::from_utf8(succeed(audit(&["--model-plan"]))).unwrap();
    assert!(branch.contains("[\"branch\",[\"and\""), "{branch}");
    assert_ne!(branch, model);
}

#[test]
fn both_compilers_transport_proofs_across_checked_owner_views() {
    let fixture = Fixture::new();
    let package = fixture.0.join("owned-view-frame");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "owned-view-frame" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/linear" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let accepted = include_str!("../fixtures/compositional-word-counts/owned-view-frame.truss");
    let rejected = accepted
        .replace(
            "nested_into_ready(table: W.Counts,",
            "nested_into_ready(table: W.Counts, other: W.Counts,",
        )
        .replace(
            "Error(code) => { return Error(code) }",
            "Error(code) => { W.close(other); return Error(code) }",
        )
        .replace(
            "let ready = collect_framed(counts)",
            "W.close(other)\n            let ready = collect_framed(counts)",
        )
        .replace(
            "let ready = collect_framed(observation.table)",
            "W.close(observation.table)\n    let ready = collect_framed(other)",
        );
    assert_ne!(rejected, accepted);
    fs::write(&entry, accepted).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let self_hosted = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &self_hosted] {
        let run = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                std::time::Duration::from_secs(180),
            )
        };
        fs::write(&entry, accepted).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        // The build replays imported model declarations from their package
        // receipts. The closure audit checks their source with probe rules disabled.
        succeed(run(&[
            "verify-core",
            "--function",
            "nested_into_ready",
            "--no-probe-rules",
        ]));
        fs::write(&entry, &rejected).unwrap();
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["\"code\":\"proof.assertion\""],
        );
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn probe_independence_checks_transitive_dependencies_with_specialized_rules_disabled() {
    let fixture = Fixture::new();
    let package = fixture.0.join("probe-rules");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"probe-rules\" {}").unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function old_fingerprint(key: &Slice<UInt8>) -> UInt64
    effects { read(key) }
    requires key.len == 0
    ensures fnv1a64_fold(key, 0, key.len, result)
    terminates
{ 14695981039346656037 }

function forwards(key: &Slice<UInt8>) -> UInt64
    effects { read(key) }
    requires key.len == 0
    ensures result <= 18446744073709551615
    terminates
{ old_fingerprint(key) }

function length(key: &Slice<UInt8>) -> UInt64
    effects { read(key) }
    ensures result == key.len
    terminates
{ key.len }

record AuditRow { offset: UInt64, length: UInt64 }

function old_index(rows: &Slice<AuditRow>, bytes: &Slice<UInt8>, slots: &Slice<UInt64>) -> UInt64
    effects { read(rows), read(bytes), read(slots) }
    requires rows.len == 0
    ensures result == 0
    terminates
{
    proof { assert probe_index(rows, bytes, slots, rows.len) }
    0
}

function forwards_index(rows: &Slice<AuditRow>, bytes: &Slice<UInt8>, slots: &Slice<UInt64>) -> UInt64
    effects { read(rows), read(bytes), read(slots) }
    requires rows.len == 0
    ensures result == 0
    terminates
{ old_index(rows, bytes, slots) }

function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(provider_cli(&package, "build", &[]));
    let audit = |name: &str| {
        provider_cli(
            &package,
            "verify-core",
            &[
                "--no-probe-rules".as_ref(),
                "--replay-only".as_ref(),
                "--function".as_ref(),
                name.as_ref(),
            ],
        )
    };
    let report = String::from_utf8(succeed(audit("length"))).unwrap();
    assert!(report.contains("checked-functions 1"));
    let report = String::from_utf8(succeed(audit("forwards"))).unwrap();
    assert!(report.contains("checked-functions 2"));
    let report = String::from_utf8(succeed(audit("forwards_index"))).unwrap();
    assert!(report.contains("checked-functions 2"));
}

#[test]
fn both_compilers_audit_a_resolved_probe_rule_closure() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("scoped-probe-audit");
    let contract = package.join("packages/test/audited/1.0.0");
    let provider = package.join("packages/test/audited-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for (directory, manifest, source) in [
        (
            &contract,
            "package \"test/audited\" {}",
            r#"
record AuditRow { offset: UInt64, length: UInt64, count: UInt64 }
contract Audited {
    function length(key: &Slice<UInt8>) -> UInt64 effects { read(key) }
        ensures result == key.len
        terminates
    function legacy_hash(key: &Slice<UInt8>) -> UInt64 effects { read(key) }
        requires key.len == 0
        ensures result == 0
        terminates
    function legacy_vacancy(slots: &Slice<UInt64>) -> UInt64 effects { read(slots) }
        requires slots.len == 1 and slots[0] == 0
        ensures probe_vacancy(slots, 0, result)
        terminates
    function legacy_index(rows: &Slice<AuditRow>, bytes: &Slice<UInt8>, slots: &Slice<UInt64>)
        -> UInt64 effects { read(rows), read(bytes), read(slots) }
        requires rows.len == 0
        ensures result == 0
        terminates
}
"#,
        ),
        (
            &provider,
            "package \"test/audited-inline\" {}",
            r#"
implementation Inline of Audited {
    function length(key: &Slice<UInt8>) -> UInt64 { key.len }
    function legacy_hash(key: &Slice<UInt8>) -> UInt64 { checked_empty_hash(key) }
    private function checked_empty_hash(key: &Slice<UInt8>) -> UInt64 effects { read(key) }
        requires key.len == 0
        ensures result == 0
        terminates
    {
        proof { assert fnv1a64_fold(key, 0, key.len, 14695981039346656037) }
        0
    }
    function legacy_vacancy(slots: &Slice<UInt64>) -> UInt64 {
        let home: UInt64 = 0 modulo slots.len
        proof { assert probe_vacancy_at(slots, 0, home, 0) }
        0
    }
    function legacy_index(rows: &Slice<AuditRow>, bytes: &Slice<UInt8>, slots: &Slice<UInt64>) -> UInt64 {
        proof { assert probe_index(rows, bytes, slots, rows.len) }
        0
    }
}
"#,
        ),
    ] {
        fs::write(directory.join("package.truss"), manifest).unwrap();
        fs::write(directory.join("module.truss"), source).unwrap();
    }
    fs::write(
        package.join("package.truss"),
        r#"package "scoped-probe-audit" {
            requires Audited from "test/audited" version "1.0.0"
            bind Audited to provider "test/audited-inline" version "1.0.0"
        }"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"function main() -> UInt8 imports A = Audited { if A.length(&"abc") == 3 { 0 } else { 1 } }"#,
    )
    .unwrap();
    for (directory, compiler) in [
        ("bootstrap", bootstrap),
        ("self-hosted", stage_one.as_path()),
    ] {
        let output = fixture.0.join(format!("audit-{directory}"));
        let run = |arguments: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(arguments),
            )
        };
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        let build = package.join("build/aarch64-apple-darwin");
        succeed(bounded_output(&mut Command::new(
            build.join("scoped-probe-audit"),
        )));
        let cache = fs::read(build.join(".proof-cache")).unwrap();
        let audit = |name: &str| {
            run(&[
                "verify-core",
                "--function",
                name,
                "--no-probe-rules",
                "--replay-only",
            ])
        };
        let report = String::from_utf8(succeed(audit("Audited.length"))).unwrap();
        assert!(report.contains("without specialized probe or FNV-1a rules for Audited.length"));
        succeed(audit("Audited.legacy_hash"));
        succeed(audit("Audited.legacy_vacancy"));
        succeed(audit("Audited.legacy_index"));
        assert!(!audit("Other.length").status.success());
        assert_eq!(fs::read(build.join(".proof-cache")).unwrap(), cache);
        fs::rename(package.join("build"), output).unwrap();
    }
}

#[test]
fn both_compilers_preserve_and_instantiate_nested_hypotheses() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("compositional-proofs");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"compositional-proofs\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let run = |compiler: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(arguments),
        )
    };
    let executable = package.join("build/aarch64-apple-darwin/compositional-proofs");
    let nested_requirement = "    requires forall(i, s.len, forall(j, i, s[j] != s[i]))\n";
    let mutations = [
        (
            "missing hypothesis",
            SOURCE.replacen(nested_requirement, "", 1),
        ),
        (
            "outer witness outside the slice",
            SOURCE.replace("b < a and a < s.len", "b < a and a <= s.len"),
        ),
        (
            "inner witness outside its range",
            SOURCE.replace("b < a and a < s.len", "b <= a and a < s.len"),
        ),
        (
            "read at the slice extent",
            SOURCE.replace("s[j] != s[i]", "s[j] != s[s.len]"),
        ),
        (
            "binder outside its scope",
            SOURCE.replace("ensures s[b] != s[a]", "ensures s[j] != s[a]"),
        ),
        (
            "caller cannot supply a distinctness premise",
            SOURCE.replace(
                "function main() -> UInt8 { 0 }",
                "function main() -> UInt8 { let repeated: [UInt8; 2] = [3, 3]; keep(&repeated) }",
            ),
        ),
    ];
    fs::write(&entry, SOURCE).unwrap();
    succeed(run(bootstrap, &["lock"]));
    let projection = String::from_utf8(succeed(run(
        bootstrap,
        &["verify-core", "--sequential", "--function", "distinct_at"],
    )))
    .unwrap();
    assert!(projection.contains("checked-functions 1"));
    for compiler in [bootstrap, stage_one.as_path()] {
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&executable)));
        for (name, rejected) in &mutations {
            assert_ne!(rejected, SOURCE, "{name}");
            fs::write(&entry, rejected).unwrap();
            assert_rejected(
                &run(compiler, &["check"]),
                &[
                    "proof",
                    "assertion",
                    "postcondition",
                    "precondition",
                    "bound",
                    "exceed its extent",
                    "unknown",
                    "undeclared",
                ],
            );
        }
    }
}

#[test]
fn both_compilers_exchange_a_portable_derivation_for_an_approved_source_contract() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-subject");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"portable-subject\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let bootstrap_subject = || {
        bounded_output(Command::new(bootstrap).current_dir(&package).args([
            "verify-core",
            "--portable-judgment",
            "--function",
            "distinct_at",
        ]))
    };
    let self_hosted_subject = || {
        bounded_output(
            Command::new(&stage_one)
                .env("PATH", "/nonexistent")
                .arg("portable-judgment")
                .arg(&package)
                .arg("distinct_at"),
        )
    };
    let subject = fixture.0.join("distinct.judgment");
    let approved = succeed(bootstrap_subject());
    assert_eq!(succeed(self_hosted_subject()), approved);
    fs::write(&subject, &approved).unwrap();
    fs::write(
        &entry,
        SOURCE.replace("a: UnsignedWord, b: UnsignedWord", "a: UInt32, b: UInt32"),
    )
    .unwrap();
    let different_type = fixture.0.join("different-type.judgment");
    let typed = succeed(bootstrap_subject());
    assert_ne!(typed, approved);
    assert_eq!(succeed(self_hosted_subject()), typed);
    fs::write(&different_type, typed).unwrap();
    fs::write(
        &entry,
        SOURCE.replace(
            "ensures s[b] != s[a]",
            "ensures s[b] != s[a] and s[a] != s[b]",
        ),
    )
    .unwrap();
    let changed = fixture.0.join("changed.judgment");
    fs::write(&changed, succeed(bootstrap_subject())).unwrap();
    let proof = fixture.0.join("distinct.proof");
    let run = |compiler: &Path, operation: &str, judgment: &Path, evidence: Option<&Path>| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg(operation)
                .arg(judgment)
                .args(evidence),
        )
    };
    for (producer, consumer) in [
        (bootstrap, stage_one.as_path()),
        (stage_one.as_path(), bootstrap),
    ] {
        let derivation = succeed(run(producer, "prove-portable", &subject, None));
        fs::write(&proof, &derivation).unwrap();
        succeed(run(consumer, "replay-portable", &subject, Some(&proof)));
        assert_rejected(
            &run(consumer, "replay-portable", &changed, Some(&proof)),
            &["portable", "subject", "judgment", "proof"],
        );
        assert_rejected(
            &run(consumer, "replay-portable", &different_type, Some(&proof)),
            &["portable", "subject", "judgment", "proof"],
        );
        fs::write(&proof, &derivation[..derivation.len() - 1]).unwrap();
        assert_rejected(
            &run(consumer, "replay-portable", &subject, Some(&proof)),
            &["portable", "truncated", "proof"],
        );
        let mut invalid_bound_reference = derivation.clone();
        let last_word = invalid_bound_reference.len() - 2;
        invalid_bound_reference[last_word..].fill(0xff);
        fs::write(&proof, invalid_bound_reference).unwrap();
        assert_rejected(
            &run(consumer, "replay-portable", &subject, Some(&proof)),
            &["portable", "witness", "proof", "bound"],
        );
    }
}

#[test]
fn both_compilers_instantiate_a_portable_element_comparison() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let subject = fixture.0.join("element.judgment");
    let proof = fixture.0.join("element.proof");
    let package = fixture.0.join("portable-element");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"portable-element\" {}",
    )
    .unwrap();
    let invoke = |compiler: &Path, operation: &str, evidence: Option<&Path>| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg(operation)
                .arg(&subject)
                .args(evidence),
        )
    };
    // forall(i, length(source), source[i] != key), witness < length(source)
    // entails source[witness] != key.
    let nodes: [(u8, u16, u16); 10] = [
        (2, 0, 0), // length(source)
        (3, 0, 0), // bound index
        (5, 0, 1), // source[index]
        (6, 1, 0), // key at the sequence's element sort
        (11, 2, 3),
        (14, 0, 4),
        (1, 2, 0), // witness at natural sort
        (10, 6, 0),
        (5, 0, 6),
        (11, 8, 3),
    ];
    for (sequence, element, wrong_element) in [(2, 8, 64), (3, 64, 8)] {
        let source = format!(
            r#"function absent_at(source: &Slice<UInt{element}>, key: UInt{element}, witness: UInt64)
    -> UInt8 effects {{ read(source) }}
    requires forall(index, source.len, source[index] != key)
    requires witness < source.len
    ensures source[witness] != key
    terminates
{{
    proof {{ assert instantiate(index, source.len, source[index] != key, witness) }}
    0
}}
function main() -> UInt8 {{ 0 }}
"#
        );
        fs::write(package.join("main.truss"), source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        let mut judgment = b"TRJDG\x01\0\0".to_vec();
        judgment.extend_from_slice(&[3, 10, 0, 2, 0, sequence, element, 64]);
        for (tag, a, b) in nodes {
            judgment.push(tag);
            judgment.extend_from_slice(&a.to_le_bytes());
            judgment.extend_from_slice(&b.to_le_bytes());
            judgment.extend_from_slice(&0u16.to_le_bytes());
        }
        judgment.extend_from_slice(&[5, 0, 7, 0, 9, 0]);
        for compiler in [bootstrap, stage_one.as_path()] {
            let projected = succeed(bounded_output(
                Command::new(compiler)
                    .arg("portable-judgment")
                    .arg(&package)
                    .arg("absent_at"),
            ));
            assert_eq!(projected, judgment);
        }
        fs::write(&subject, &judgment).unwrap();

        let c0 = succeed(invoke(bootstrap, "prove-portable", None));
        let c1 = succeed(invoke(&stage_one, "prove-portable", None));
        assert_eq!(c0, c1);
        for compiler in [bootstrap, stage_one.as_path()] {
            fs::write(&proof, &c0).unwrap();
            succeed(invoke(compiler, "replay-portable", Some(&proof)));
            let mut wrong_witness = c0.clone();
            let index = wrong_witness.len() - 4;
            wrong_witness[index..index + 2].copy_from_slice(&3u16.to_le_bytes());
            fs::write(&proof, wrong_witness).unwrap();
            assert_rejected(
                &invoke(compiler, "replay-portable", Some(&proof)),
                &["portable", "witness", "proof", "bound"],
            );
        }
        judgment[14] = wrong_element;
        fs::write(&subject, judgment).unwrap();
        for compiler in [bootstrap, stage_one.as_path()] {
            assert_rejected(
                &invoke(compiler, "prove-portable", None),
                &["portable", "sort", "judgment"],
            );
        }
    }
}

#[test]
fn both_compilers_exchange_a_portable_existential_witness() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-witness");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"portable-witness\" {}",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function observed(value: UInt64, end: UInt64) -> UInt8
    requires value < end
    requires value != 0
    ensures exists(index, end, index != 0)
    terminates
{
    proof { assert witness(index, end, index != 0, value) }
    0
}
function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let approved = succeed(bounded_output(
        Command::new(bootstrap).current_dir(&package).args([
            "verify-core",
            "--portable-judgment",
            "--function",
            "observed",
        ]),
    ));
    let independent = succeed(bounded_output(
        Command::new(&stage_one)
            .arg("portable-judgment")
            .arg(&package)
            .arg("observed"),
    ));
    assert_eq!(approved, independent);
    let subject = fixture.0.join("witness.judgment");
    fs::write(&subject, approved).unwrap();
    let proof = fixture.0.join("witness.proof");
    for (producer, consumer) in [
        (bootstrap, stage_one.as_path()),
        (stage_one.as_path(), bootstrap),
    ] {
        let receipt = succeed(bounded_output(
            Command::new(producer).arg("prove-portable").arg(&subject),
        ));
        fs::write(&proof, &receipt).unwrap();
        let replay = || {
            bounded_output(
                Command::new(consumer)
                    .arg("replay-portable")
                    .arg(&subject)
                    .arg(&proof),
            )
        };
        succeed(replay());
        let index = receipt.len() - 4;
        let mut wrong_witness = receipt;
        wrong_witness[index..index + 2].fill(0xff);
        fs::write(&proof, wrong_witness).unwrap();
        assert_rejected(&replay(), &["portable", "witness"]);
    }
}

#[test]
fn both_compilers_chain_order_on_unsigned_cells() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-cell-order");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-cell-order" {}"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function ordered(cells: &Slice<UInt8>) -> UInt8
    requires cells.len == 4
    requires cells[0] == cells[1]
    requires cells[0] >= cells[2]
    requires cells[1] < cells[3]
    ensures cells[2] < cells[3] and cells[1] == cells[0]
    terminates
    effects { read(cells) }
{ 0 }
function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let project = |compiler: &Path| {
        succeed(bounded_output(
            Command::new(compiler)
                .arg("portable-judgment")
                .arg(&package)
                .arg("ordered"),
        ))
    };
    let approved = project(bootstrap);
    assert_eq!(approved, project(&stage_one));
    let subject = fixture.0.join("order.judgment");
    let proof = fixture.0.join("order.proof");
    fs::write(&subject, approved).unwrap();
    for (producer, consumer) in [
        (bootstrap, stage_one.as_path()),
        (stage_one.as_path(), bootstrap),
    ] {
        let receipt = succeed(bounded_output(
            Command::new(producer).arg("prove-portable").arg(&subject),
        ));
        assert_eq!(&receipt[..8], b"TRLGC\x02\0\0");
        let replay = || {
            bounded_output(
                Command::new(consumer)
                    .arg("replay-portable")
                    .arg(&subject)
                    .arg(&proof),
            )
        };
        fs::write(&proof, &receipt).unwrap();
        succeed(replay());
        let chain = receipt[42..]
            .as_chunks::<7>()
            .0
            .iter()
            .position(|row| row[0] == 7)
            .unwrap();
        let mut wrong = receipt;
        wrong[42 + chain * 7 + 3..42 + chain * 7 + 5].fill(0xff);
        fs::write(&proof, wrong).unwrap();
        assert_rejected(&replay(), &["portable"]);
    }
}

#[test]
fn both_compilers_replay_ranked_prefix_loop_bounds() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("portable-prefix-loop");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "portable-prefix-loop" {}"#,
    )
    .unwrap();
    let source = include_str!("../fixtures/compositional-prefix-loop.truss");
    let update = |text: &str| {
        fs::write(package.join("main.truss"), text).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };
    let project = |compiler: &Path| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .arg("portable-program")
                .arg(&package)
                .arg("fill_prefix"),
        )
    };
    let subject = fixture.0.join("prefix.judgments");
    let proof = fixture.0.join("prefix.proof");
    for text in [
        source.to_string(),
        source.replace("position", "cursor"),
        source.replace("    stop\n}", "    return stop\n}"),
    ] {
        update(&text);
        let approved = succeed(project(bootstrap));
        assert_eq!(approved, succeed(project(&stage_one)));
        assert_eq!(&approved[..8], b"TRJDS\x01\0\0");
        assert_eq!(u16::from_le_bytes(approved[40..42].try_into().unwrap()), 2);
        fs::write(&subject, approved).unwrap();
        for (producer, consumer) in [
            (bootstrap, stage_one.as_path()),
            (stage_one.as_path(), bootstrap),
        ] {
            let proof_bytes = succeed(bounded_output(
                Command::new(producer).arg("prove-portable").arg(&subject),
            ));
            let second =
                44 + usize::from(u16::from_le_bytes(proof_bytes[42..44].try_into().unwrap()));
            assert_eq!(&proof_bytes[44..52], b"TRLGC\x01\0\0");
            assert_eq!(&proof_bytes[second + 2..second + 10], b"TRLGC\x02\0\0");
            fs::write(&proof, proof_bytes).unwrap();
            succeed(bounded_output(
                Command::new(consumer)
                    .arg("replay-portable")
                    .arg(&subject)
                    .arg(&proof),
            ));
            succeed(bounded_output(
                Command::new(consumer)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg("run"),
            ));
        }
    }
    update(&source.replace("requires stop <= words.len", "requires marker <= words.len"));
    let unproved = succeed(project(bootstrap));
    assert_eq!(unproved, succeed(project(&stage_one)));
    fs::write(&subject, unproved).unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        assert_rejected(
            &bounded_output(Command::new(compiler).arg("prove-portable").arg(&subject)),
            &["portable"],
        );
    }
    for source in [
        source.replace("words[position] = marker", "words[stop] = marker"),
        source.replace("position + 1", "position + 2"),
        source.replace("words[i] == marker", "words[i] == 0"),
    ] {
        update(&source);
        for compiler in [bootstrap, stage_one.as_path()] {
            assert_rejected(&project(compiler), &["portable"]);
        }
    }
}

#[test]
fn both_compilers_reject_negative_portable_witnesses() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let subject = fixture.0.join("integer-witness.judgment");
    let proof = fixture.0.join("integer-witness.proof");
    let append = |output: &mut Vec<u8>, rule, operands: [u16; 3]| {
        output.push(rule);
        for operand in operands {
            output.extend_from_slice(&operand.to_le_bytes());
        }
    };

    let mut judgment = b"TRJDG\x01\0\0\0\x08\0\x02\0".to_vec();
    for (rule, a, b) in [
        (4, 0, 0),  // Zero
        (4, 1, 0),  // One
        (18, 0, 1), // Zero - one
        (3, 0, 0),  // Index
        (10, 0, 3), // Zero < index
        (14, 0, 4), // All valid indices below zero satisfy the body
        (10, 2, 0), // The negative witness is less than the extent
        (10, 0, 2), // The negative witness does not satisfy the body
    ] {
        append(&mut judgment, rule, [a, b, 0]);
    }
    judgment.extend_from_slice(&[5, 0, 6, 0, 7, 0]);
    fs::write(&subject, &judgment).unwrap();

    let mut evidence = b"TRLGC\x01\0\0".to_vec();
    evidence.extend_from_slice(truss::digest::sha256(&judgment).as_bytes());
    evidence.extend_from_slice(&3_u16.to_le_bytes());
    append(&mut evidence, 1, [0, 0, 0]);
    append(&mut evidence, 1, [1, 0, 0]);
    append(&mut evidence, 4, [0, 2, 1]);
    fs::write(&proof, &evidence).unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        assert_rejected(
            &bounded_output(
                Command::new(compiler)
                    .arg("replay-portable")
                    .arg(&subject)
                    .arg(&proof),
            ),
            &["portable"],
        );
        assert_rejected(
            &bounded_output(Command::new(compiler).arg("prove-portable").arg(&subject)),
            &["portable"],
        );
    }

    // Both decoders accept the signed term as an ordinary comparison.
    let goal = judgment.len() - 2;
    judgment[goal] = 6;
    fs::write(&subject, judgment).unwrap();
    for (producer, consumer) in [
        (bootstrap, stage_one.as_path()),
        (stage_one.as_path(), bootstrap),
    ] {
        fs::write(
            &proof,
            succeed(bounded_output(
                Command::new(producer).arg("prove-portable").arg(&subject),
            )),
        )
        .unwrap();
        succeed(bounded_output(
            Command::new(consumer)
                .arg("replay-portable")
                .arg(&subject)
                .arg(&proof),
        ));
    }
}

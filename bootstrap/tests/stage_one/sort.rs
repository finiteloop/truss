use super::*;
use std::fmt::Write;

fn byte_keys(source: &mut String) -> Vec<u8> {
    let lab = b"aa\0zz\xffabc\t\t\nAA\xfe0[]abc\0abcabc";
    let mut entries = Vec::new();
    let mut state = 79_u32;
    source.push_str("function run_bytes() -> Bool imports S = Sort effects { write_stdout } {\n");
    writeln!(source, "    let mutable keys: [S.ByteKey; 128] = [").unwrap();
    for id in 0..128 {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let start = ((state >> 12) as usize) % (lab.len() + 1);
        let length = ((state >> 20) as usize) % (lab.len() - start + 1);
        entries.push((start, length, id as u8));
        writeln!(
            source,
            "        S.ByteKey {{ offset: {start}, length: {length}, index: {id} }},"
        )
        .unwrap();
    }
    writeln!(
        source,
        "    ]\n    let data: [UInt8; {}] = {:?}",
        lab.len(),
        lab.as_slice()
    )
    .unwrap();
    source.push_str(
        r#"
    if S.sort_byte_keys(&mutable keys, &data) == false { return false }
    let mutable index: UnsignedWord = 0
    while index < keys.len {
        write_byte(UInt8(keys[index].index));
        index = index + 1
    }
    true
}
"#,
    );
    entries.sort_by(|&(a, x, i), &(b, y, j)| lab[a..a + x].cmp(&lab[b..b + y]).then(i.cmp(&j)));
    entries.into_iter().map(|(_, _, id)| id).collect()
}

const WORDS: &str = r#"
record Entry { witness: UInt8, payload: UInt64 }
function run_words() -> Bool imports S = Sort effects { write_stdout } {
    let mutable keys: [UnsignedWord; 5] = [4, 1, 4, 0, 1]
    let mutable values: [Entry; 5] = [
        Entry { witness: 4, payload: 1099511627776 }, Entry { witness: 1, payload: 1099511627777 },
        Entry { witness: 4, payload: 1099511627778 }, Entry { witness: 0, payload: 1099511627779 },
        Entry { witness: 1, payload: 1099511627780 },
    ]
    if S.sort_by_word<Entry>(&mutable values, &mutable keys) == false { return false }
    let mutable index: UnsignedWord = 0
    while index < keys.len {
        let entry = values[index]
        if UnsignedWord(entry.witness) != keys[index] { return false }
        write_byte(entry.witness);
        write_byte(UInt8(entry.payload - 1099511627776));
        index = index + 1
    }
    let mutable short: [UnsignedWord; 1] = [77]
    if S.sort_by_word<Entry>(&mutable values, &mutable short) or short[0] != 77 { return false }
    true
}

function invalid() -> Bool imports S = Sort {
    let mutable keys: [S.ByteKey; 2] = [
        S.ByteKey { offset: 0, length: 1, index: 3 },
        S.ByteKey { offset: 18446744073709551615, length: 2, index: 2 },
    ]
    S.sort_byte_keys(&mutable keys, &"x") == false and keys[0].index == 3 and keys[1].index == 2
}

function main() -> UInt8 effects { write_stdout } {
    if run_bytes() and run_words() and invalid() { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_sort_ranges_and_keep_generic_values_attached_to_keys() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("sort");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "sort-keys" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    bind Sort to provider "truss/collections/sort/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let mut source = String::new();
    let expected = byte_keys(&mut source);
    source.push_str(WORDS);
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        for args in [&["build"][..], &["check", "--replay-only"][..]] {
            succeed(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args)
                    .output()
                    .unwrap(),
            );
        }
        let out = succeed(
            Command::new(package.join("build/aarch64-apple-darwin/sort-keys"))
                .output()
                .unwrap(),
        );
        assert_eq!(&out[..expected.len()], expected);
        let (records, remainder) = out[expected.len()..].as_chunks::<2>();
        assert!(remainder.is_empty());
        let pairs = records
            .iter()
            .map(|&[key, value]| (key, value))
            .collect::<Vec<_>>();
        assert_eq!(
            pairs.iter().map(|pair| pair.0).collect::<Vec<_>>(),
            [0, 1, 1, 4, 4]
        );
        let mut distinct = pairs;
        distinct.sort_unstable();
        assert_eq!(distinct, [(0, 3), (1, 1), (1, 4), (4, 0), (4, 2)]);
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn binary_search_proves_earliest_match_and_excludes_any_row_after_a_miss() {
    const SOURCE: &str = include_str!("../fixtures/binary-boundary/main.truss");
    const MANIFEST: &str = include_str!("../fixtures/binary-boundary/package.truss");
    const PUBLISHED: &str =
        include_str!("../../../library/collections/sort/inline/inline_sort.truss");

    fn executable_lines<'a>(source: &'a str, first: &str, end: &str) -> Vec<&'a str> {
        let lines: Vec<_> = source
            .lines()
            .skip_while(|line| line.trim() != first)
            .take_while(|line| *line != end)
            .map(str::trim)
            .filter(|line| {
                !line.is_empty()
                    && !line.starts_with("//")
                    && !(line.starts_with("proof {") && line.ends_with('}'))
                    && *line != "invariant low <= boundary and boundary <= high"
            })
            .collect();
        assert!(!lines.is_empty(), "missing {first}");
        lines
    }

    let loop_start = "let mutable low: UnsignedWord = 0";
    assert_eq!(
        executable_lines(SOURCE, loop_start, "}"),
        executable_lines(PUBLISHED, loop_start, "    }"),
    );
    let published_call = "let index = lower_bound_word(keys, key)";
    let checked_call = "let index = lower_bound_word(keys, key, boundary)";
    let mut search = executable_lines(SOURCE, checked_call, "}");
    search[0] = published_call;
    assert_eq!(search, executable_lines(PUBLISHED, published_call, "    }"));

    let fixture = Fixture::new();
    let package = fixture.0.join("boundary-search");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    compiler_package::copy_dependencies(&package);
    let contract = package.join("packages/demo/boundary/1.0.0");
    let provider = package.join("packages/demo/boundary-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    for (path, text) in [
        (entry.clone(), SOURCE),
        (
            contract.join("package.truss"),
            r#"package "demo/boundary" {}"#,
        ),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/binary-boundary/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            r#"package "demo/boundary-inline" {}"#,
        ),
        (
            provider.join("module.truss"),
            "implementation Bound of Boundary { function ready() -> Bool { true } }",
        ),
    ] {
        fs::write(path, text).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/boundary-search");
    let mutations: &[(&str, &str, &[&str])] = &[
        (
            "if keys[middle] < key { low = middle + 1 }",
            "if keys[middle] <= key { low = middle + 1 }",
            &["proof.loop-invariant-back"],
        ),
        (
            "keys[index] == key { Some(index) }",
            "keys[index] != key { Some(index) }",
            &["proof.postcondition", "proof.unestablished"],
        ),
        (
            concat!(
                "    requires if boundary < keys.len and keys[boundary] > key {\n",
                "        forall(later, keys.len - boundary, keys[boundary + later] > key)\n",
                "    } else { true }\n",
            ),
            "",
            &["proof.postcondition", "proof.unestablished"],
        ),
    ];
    for compiler in [bootstrap, stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                std::time::Duration::from_secs(90),
            )
        };
        fs::write(&entry, SOURCE).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
        for &(original, changed, codes) in mutations {
            assert!(SOURCE.contains(original));
            fs::write(&entry, SOURCE.replacen(original, changed, 1)).unwrap();
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), codes);
        }
    }
}

#[test]
fn paired_extraction_parks_the_heap_maximum_and_preserves_the_boundary() {
    const SOURCE: &str = include_str!("../fixtures/heap-boundary/main.truss");
    const CONTRACT: &str = include_str!("../fixtures/heap-boundary/contract.truss");
    const PUBLISHED: &str =
        include_str!("../../../library/collections/sort/inline/inline_sort.truss");

    fn executable_body(module: &str, function: &str, first: &str, end: &str) -> String {
        let (_, body) = module.split_once(function).expect("function is present");
        let lines: Vec<_> = body
            .lines()
            .skip_while(|line| line.trim() != first)
            .take_while(|line| *line != end)
            .map(str::trim)
            .filter(|line| {
                !line.is_empty()
                    && !line.starts_with("proof {")
                    && !line.starts_with("invariant ")
                    && !line.starts_with("decreases ")
            })
            .collect();
        assert_eq!(lines.first(), Some(&first));
        lines.join("\n")
    }

    let swap = executable_body(
        PUBLISHED,
        "private function exchange_pairs<Element>(",
        "let key = keys[first]",
        "    }",
    );
    assert_eq!(
        executable_body(
            SOURCE,
            "function exchange_bounded(",
            "let key = keys[first]",
            "}"
        ),
        swap,
    );
    assert_eq!(
        executable_body(
            SOURCE,
            "function extract_bounded(",
            "let key = keys[0]",
            "}"
        ),
        swap.replace("first", "0").replace("second", "slot"),
    );
    let sift = executable_body(
        PUBLISHED,
        "private function sift_pairs<Element>(",
        "let mutable root = start",
        "    }",
    );
    assert_eq!(
        executable_body(
            SOURCE,
            "function sift_bounded(",
            "let mutable root = start",
            "}"
        ),
        sift.replace(
            "exchange_pairs<Element>(values, keys, root, child)",
            "exchange_bounded(values, keys, root, child, count, peak)",
        ),
    );

    let fixture = Fixture::new();
    let package = fixture.0.join("heap-boundary");
    let contract = package.join("packages/demo/heap/1.0.0");
    let provider = package.join("packages/demo/inline-heap/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    let model = contract.join("module.truss");
    for (path, text) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/heap-boundary/package.truss"),
        ),
        (entry.clone(), SOURCE),
        (contract.join("package.truss"), r#"package "demo/heap" {}"#),
        (model.clone(), CONTRACT),
        (
            provider.join("package.truss"),
            r#"package "demo/inline-heap" {}"#,
        ),
        (
            provider.join("module.truss"),
            "implementation HeapSource of Heap { function ready() -> Bool { true } }",
        ),
    ] {
        fs::write(path, text).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/heap-boundary");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        let build = ["build"];
        let replay = ["check", "--replay-only"];
        let check = ["check", "--diagnostic-format=json"];
        succeed(invoke(&build));
        succeed(invoke(&replay));
        succeed(bounded_output(&mut Command::new(&image)));

        let wrong_edge = CONTRACT.replacen(
            "assert keys[2 * parent + 1] <= peak",
            "assert keys[2 * parent + 2] <= peak",
            1,
        );
        assert_ne!(wrong_edge, CONTRACT);
        fs::write(&model, wrong_edge).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        assert_rejected(&invoke(&check), &["proof.unestablished", "proof.assertion"]);
        fs::write(&model, CONTRACT).unwrap();
        succeed(provider_cli(&package, "lock", &[]));

        let changes: &[(&str, &str, &[&str])] = &[
            (
                "    requires forall(row, suffix, keys[row] <= ceiling)\n",
                "",
                &["proof.assertion"],
            ),
            (
                "    keys[first] = keys[second]",
                "    keys[first] = 99",
                &["proof.assertion"],
            ),
            (
                "sift_bounded(&mutable values[0..slot], &mutable keys[0..slot], slot, 0, peak)",
                "sift_bounded(&mutable values[0..suffix], &mutable keys[0..suffix], slot, 0, peak)",
                &["proof.postcondition", "proof.unestablished"],
            ),
        ];
        for &(original, replacement, codes) in changes {
            let changed = SOURCE.replacen(original, replacement, 1);
            assert_ne!(changed, SOURCE);
            fs::write(&entry, changed).unwrap();
            assert_rejected(&invoke(&check), codes);
        }

        // The checked ceiling is a key law. The paired-row oracle also
        // detects a payload copy to the wrong endpoint.
        let detached = SOURCE.replacen(
            "values[second] = value",
            "values[second] = values[first]",
            1,
        );
        assert_ne!(detached, SOURCE);
        fs::write(&entry, detached).unwrap();
        succeed(invoke(&build));
        succeed(invoke(&replay));
        assert_eq!(
            bounded_output(&mut Command::new(&image)).status.code(),
            Some(1)
        );
        fs::write(&entry, SOURCE).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_prove_complete_heap_restoration_from_a_root_hole() {
    const FRONTIER_LEFT: &str = include_str!("../fixtures/ranked-heap-frontier/left.truss");
    const FRONTIER_RIGHT: &str = include_str!("../fixtures/ranked-heap-frontier/right.truss");
    const PROMOTIONS: &str = include_str!("../fixtures/nonroot-heap-step/main.truss");
    const FIRST_SWAPS: &str = include_str!("../fixtures/root-heap-envelope/main.truss");
    const TERMINALS: &str = include_str!("../fixtures/terminal-heap-step/main.truss");
    const RESTORATION: &str = include_str!("../fixtures/heap-restoration/main.truss");
    const PUBLISHED: &str =
        include_str!("../../../library/collections/sort/inline/inline_sort.truss");

    let left = FRONTIER_LEFT
        .split_once("function continue_left(")
        .unwrap()
        .0;
    let right = FRONTIER_RIGHT
        .split_once("function frontier_right(")
        .unwrap()
        .1
        .split_once("function continue_right(")
        .unwrap()
        .0;
    let (promotions, inspectors) = PROMOTIONS.split_once("function left_except(").unwrap();
    let inspectors = inspectors.split_once("function run_nonroot(").unwrap().0;
    let terminals = TERMINALS.split_once("function left_except(").unwrap().0;
    let first_swaps = FIRST_SWAPS.split_once("function first_sift(").unwrap().0;

    let (_, published_sift) = PUBLISHED
        .split_once("    private function exchange_pairs<Element>(")
        .unwrap();
    let published_sift = published_sift
        .split_once("    function sort_by_word")
        .unwrap()
        .0
        .replace("    private function sift_pairs", "function sift_pairs")
        .replace("Slice<Element>", "Slice<UInt8>")
        .replace("<Element>", "")
        .replace("UnsignedWord", "UInt64");
    let source = format!(
        "{left}\nfunction frontier_right({right}\n{promotions}\n{first_swaps}\n\
         {terminals}\nfunction left_except({inspectors}\n\
         function exchange_pairs({published_sift}\n{RESTORATION}"
    );

    let fixture = Fixture::new();
    let package = fixture.0.join("heap-restoration");
    let contract = package.join("packages/demo/ranked-heap-laws/1.0.0");
    let provider = package.join("packages/demo/inline-ranked-heap-laws/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    for (path, contents) in [
        (
            package.join("package.truss"),
            r#"package "heap-restoration" {
    requires Laws from "demo/ranked-heap-laws" version "1.0.0"
    bind Laws to provider "demo/inline-ranked-heap-laws" version "1.0.0"
}"#,
        ),
        (
            contract.join("package.truss"),
            r#"package "demo/ranked-heap-laws" {}"#,
        ),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/heap-restoration/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            r#"package "demo/inline-ranked-heap-laws" {}"#,
        ),
        (
            provider.join("module.truss"),
            "implementation InlineLaws of Laws { function ready() -> Bool { true } }",
        ),
        (entry.clone(), source.as_str()),
    ] {
        fs::write(path, contents).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/heap-restoration");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                std::time::Duration::from_secs(90),
            )
        };
        let build = ["build"];
        let replay = ["check", "--replay-only"];
        let check = ["check", "--diagnostic-format=json"];

        fs::write(&entry, &source).unwrap();
        succeed(invoke(&build));
        succeed(invoke(&replay));
        succeed(bounded_output(&mut Command::new(&image)));

        for (original, replacement, diagnostic) in [
            (
                "decreases keys.len - hole",
                "decreases keys.len",
                "proof.loop-measure-not-decreasing",
            ),
            (
                "above = frontier.predecessor",
                "above = 0",
                "proof.loop-invariant-back",
            ),
            (
                "keys[child] = key",
                "keys[child] = 18446744073709551615",
                "proof.assertion",
            ),
            (
                "    requires if hole < keys.len and L.left_child(hole) < keys.len {\n        keys[above] >= keys[L.left_child(hole)]\n    } else { true }\n",
                "",
                "proof.call-precondition",
            ),
        ] {
            let changed = source.replacen(original, replacement, 1);
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            assert_rejected(&invoke(&check), &[diagnostic]);
        }

        // The edge theorem is about keys. The native oracle compares payloads too.
        let detached = source.replacen("values[child] = value", "values[child] = values[root]", 1);
        assert_ne!(detached, source);
        fs::write(&entry, detached).unwrap();
        succeed(invoke(&build));
        succeed(invoke(&replay));
        let rejected = bounded_output(&mut Command::new(&image));
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    }
}

#[test]
fn both_compilers_check_heap_edge_parent_windows() {
    const SOURCE: &str = include_str!("../fixtures/heap-edge-window/main.truss");
    const PROMOTION: &str = include_str!("../fixtures/heap-edge-window/promotion.truss");

    let fixture = Fixture::new();
    let package = fixture.0.join("heap-window-laws");
    fs::create_dir_all(&package).unwrap();
    let entry = package.join("main.truss");
    fs::write(
        package.join("package.truss"),
        r#"package "heap-window-laws" {}"#,
    )
    .unwrap();
    fs::write(package.join("promotion.truss"), PROMOTION).unwrap();
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/heap-window-laws");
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
        succeed(bounded_output(&mut Command::new(&image)));

        for (original, replacement, codes) in [
            (
                "lower <= selected and selected < upper",
                "selected < upper",
                &["proof.assertion"][..],
            ),
            (
                "selected < upper and selected != hole",
                "selected <= upper and selected != hole",
                &["proof.assertion"],
            ),
            (
                "selected < upper and selected != hole",
                "selected < upper",
                &["proof.assertion"],
            ),
            (
                "lower <= next and cut <= upper",
                "next <= lower and cut <= upper",
                &["proof.postcondition", "proof.unestablished"],
            ),
            (
                "keys[0] = 0",
                "keys[3] = 18446744073709551615",
                &["proof.postcondition", "proof.unestablished"],
            ),
            (
                "consumes_window(&keys[0..7], lower)",
                "consumes_window(&keys[1..8], lower)",
                &["proof.call-precondition"],
            ),
            (
                "if parent >= lower and parent != hole",
                "if parent >= parent and parent != hole",
                &["source.elaboration", "source.11"],
            ),
        ] {
            let changed = SOURCE.replacen(original, replacement, 1);
            assert_ne!(changed, SOURCE);
            fs::write(&entry, &changed).unwrap();
            assert_rejected(&invoke(&["check", "--diagnostic-format=json"]), codes);
        }
    }
}

const SORT_1_6_PROVIDER: &str =
    include_str!("../../../library/collections/sort/inline/inline_sort.truss");

fn paired_sort_implementation(module: &str) -> &str {
    let first = module.find("    private function exchange_pairs<").unwrap();
    let end = module
        .find("    private function lower_bound_word(")
        .unwrap();
    &module[first..end]
}

fn paired_sort_source(payload: &str, imports: Option<&str>) -> String {
    let mut source = paired_sort_implementation(SORT_1_6_PROVIDER)
        .lines()
        .map(|line| line.strip_prefix("    ").unwrap_or(line))
        .collect::<Vec<_>>()
        .join("\n")
        .replace("private function ", "function ")
        .replace("Slice<Element>", &format!("Slice<{payload}>"))
        .replace("Slice<Value>", &format!("Slice<{payload}>"))
        .replace("<Element>", "")
        .replace("<Value>", "")
        .replace("UnsignedWord", "UInt64");

    // Keep every executable statement from the published specialization.
    for (before, annotated) in [
        (
            "    requires first < values.len and second < values.len and first < keys.len and second < keys.len\n",
            "    requires first < values.len and second < values.len and first < keys.len and second < keys.len\n    requires keys.len == values.len and first < second\n    ensures transposed_pairs(keys, values, first, second)\n",
        ),
        (
            "    requires count <= keys.len and count <= values.len and start < count\n",
            "    requires count <= keys.len and count <= values.len and start < count\n    requires keys.len == values.len\n    ensures permuted_pairs(keys, values)\n",
        ),
        (
            "        invariant root < count\n",
            "        invariant root < count\n        invariant permuted_pairs(keys, values)\n",
        ),
        (
            "keys: &mutable Slice<UInt64>) -> Bool {",
            "keys: &mutable Slice<UInt64>) -> Bool\n    effects { read(values), write(values), read(keys), write(keys) }\n    ensures if result { permuted_pairs(keys, values) } else { true }\n    terminates\n{",
        ),
        (
            "while at > 0 invariant at <= keys.len decreases at {",
            "while at > 0\n        invariant at <= keys.len\n        invariant permuted_pairs(keys, values)\n        decreases at\n    {",
        ),
        (
            "while remaining > 1 invariant remaining <= keys.len decreases remaining {",
            "while remaining > 1\n        invariant remaining <= keys.len\n        invariant permuted_pairs(keys, values)\n        decreases remaining\n    {",
        ),
    ] {
        assert_eq!(source.matches(before).count(), 1, "{before}");
        source = source.replacen(before, annotated, 1);
    }
    if let Some(imports) = imports {
        source = source
            .replace(
                ") -> () effects {",
                &format!(") -> () imports {imports} effects {{"),
            )
            .replace(
                ") -> Bool\n    effects {",
                &format!(") -> Bool imports {imports}\n    effects {{"),
            );
    }
    source
}

#[test]
fn both_compilers_check_the_complete_pair_permutation_of_pinned_sort() {
    const CLIENT: &str = include_str!("../fixtures/paired-permutation/client.truss");
    const INVALID_VIEWS: &str = include_str!("../fixtures/paired-permutation/invalid.truss.in");

    let source = paired_sort_source("UInt8", None);

    let fixture = Fixture::new();
    let package = fixture.0.join("paired-sort");
    fs::create_dir_all(&package).unwrap();
    let entry = package.join("main.truss");
    let invalid = package.join("invalid.truss");
    fs::write(
        package.join("package.truss"),
        "package \"paired-sort\" {}\n",
    )
    .unwrap();
    fs::write(package.join("client.truss"), CLIENT).unwrap();
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let image = package.join("build/aarch64-apple-darwin/paired-sort");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));

        for (before, after) in [
            (
                "    values[second] = value",
                "    values[second] = values[first]",
            ),
            (
                "    values[second] = value",
                "    values[second] = value\n    values[0] = 0",
            ),
            ("        invariant permuted_pairs(keys, values)\n", ""),
        ] {
            let changed = source.replacen(before, after, 1);
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.unestablished", "proof.postcondition"],
            );
        }
        fs::write(&entry, &source).unwrap();
        for case in INVALID_VIEWS.trim().split("\n\n") {
            fs::write(&invalid, case).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.unestablished", "proof.postcondition"],
            );
        }
        fs::remove_file(&invalid).unwrap();
    }
}

#[test]
fn both_compilers_preserve_owned_count_entry_pairs_and_wide_scalars() {
    const COUNT_ENTRY: &str =
        include_str!("../fixtures/paired-record-permutation/count-entry.truss");
    const WIDE: &str = include_str!("../fixtures/paired-record-permutation/wide.truss");
    const STALE: &str = include_str!("../fixtures/paired-record-permutation/stale.truss.in");
    const UNOBSERVED: &str =
        include_str!("../fixtures/paired-record-permutation/unobserved.truss.in");

    let fixture = Fixture::new();
    let record = fixture.0.join("owning-rows");
    let wide = fixture.0.join("wide-payload");
    fs::create_dir_all(&record).unwrap();
    fs::create_dir_all(&wide).unwrap();
    fs::write(
        record.join("package.truss"),
        r#"package "owning-rows" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/linear" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(wide.join("package.truss"), r#"package "wide-payload" {}"#).unwrap();
    compiler_package::copy_dependencies(&record);
    const WORD_FREQUENCY_PROVIDER: &str =
        include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    assert_eq!(
        paired_sort_implementation(SORT_1_6_PROVIDER),
        paired_sort_implementation(WORD_FREQUENCY_PROVIDER),
    );
    let record_source = paired_sort_source("W.CountEntry", Some("W = WordCounts"));
    let record_entry = record.join("main.truss");
    let invalid = record.join("invalid.truss");
    fs::write(&record_entry, &record_source).unwrap();
    fs::write(record.join("client.truss"), COUNT_ENTRY).unwrap();
    fs::write(wide.join("main.truss"), paired_sort_source("UInt64", None)).unwrap();
    fs::write(wide.join("client.truss"), WIDE).unwrap();
    succeed(provider_cli(&record, "lock", &[]));
    succeed(provider_cli(&wide, "lock", &[]));

    let stage_one = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |package: &Path, args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(package)
                    .args(args),
            )
        };
        for (package, name) in [(&record, "owning-rows"), (&wide, "wide-payload")] {
            succeed(invoke(package, &["build"]));
            succeed(invoke(package, &["check", "--replay-only"]));
            let image = package.join("build/aarch64-apple-darwin").join(name);
            succeed(bounded_output(&mut Command::new(&image)));
        }
        let check = ["check", "--diagnostic-format=json"];
        let store = "values[second] = value";
        for field in ["offset", "length", "count"] {
            let row = ["offset", "length", "count"]
                .into_iter()
                .map(|lane| {
                    let value = if lane == field {
                        "0".to_string()
                    } else {
                        format!("value.{lane}")
                    };
                    format!("{lane}: {value}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            let changed = record_source.replacen(
                store,
                &format!("values[second] = W.CountEntry {{ {row} }}"),
                1,
            );
            assert_ne!(changed, record_source);
            fs::write(&record_entry, changed).unwrap();
            assert_rejected(
                &invoke(&record, &check),
                &["proof.unestablished", "proof.postcondition"],
            );
        }
        fs::write(&record_entry, &record_source).unwrap();
        fs::write(&invalid, STALE).unwrap();
        assert_rejected(
            &invoke(&record, &check),
            &["proof.unestablished", "proof.postcondition"],
        );
        fs::write(&invalid, UNOBSERVED).unwrap();
        assert_rejected(
            &invoke(&record, &check),
            &["source.elaboration", "source.11"],
        );
        fs::remove_file(&invalid).unwrap();
    }
}

#[test]
fn both_compilers_audit_owner_reads_in_paired_sums() {
    const LIVE: &str = include_str!("../fixtures/paired-owner-audit/live.truss");
    const MOVED: &str = include_str!("../fixtures/paired-owner-audit/moved.truss.in");
    const OTHER: &str = "    defer release_storage(keys)\n    let other = match allocate<UInt64>(1) { Success(owner) => owner, Error(_) => { return 2 } }\n    release_storage(other)\n";

    let fixture = Fixture::new();
    let package = fixture.0.join("paired-owner-audit");
    fs::create_dir_all(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "paired-owner-audit" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, LIVE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();

    // Shift the proof arena using unrelated valid declarations.
    let with_padding = |count: usize, body: &str| {
        let mut source = String::new();
        for index in 0..count {
            source.push_str(&format!(
                "function padding_{index}() -> UInt64 ensures result == 0 {{ 0 }}\n"
            ));
        }
        source.push_str(body);
        source
    };

    let cases = [
        (3, "", "    release_storage(keys)\n    proof { assert paired_sum(keys, rows, count, 0, 0) }".to_string()),
        (9, "", "    defer release_storage(keys)\n    let values = match allocate<Entry>(1) { Success(owner) => owner, Error(_) => { return 2 } }\n    release_storage(values)\n    proof { assert paired_sum(keys, values, count, 0, 0) }".to_string()),
        (5, "", format!("{OTHER}    proof {{ assert paired_sum(keys, rows, count, other.len, 0) }}")),
        (4, "", format!("{OTHER}    proof {{ assert paired_sum(keys, rows, count, 0, other.len) }}")),
        (
            1,
            "    requires rows.len == 1 and rows[0].count == 1",
            format!("    if initialize_next(keys, UInt64(12)) == false {{ release_storage(keys); return 3 }}\n    proof {{ assert paired_sum(keys, rows, count, 1, 13) }}\n{OTHER}    proof {{ assert paired_sum_at(keys, rows, count, 1, 13, other.len) }}"),
        ),
    ];
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        let image = package.join("build/aarch64-apple-darwin/paired-owner-audit");
        for padding in [0, 3] {
            fs::write(&entry, with_padding(padding, LIVE)).unwrap();
            succeed(invoke(&["build"]));
            succeed(invoke(&["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(&image)));
        }
        for (padding, premise, body) in &cases {
            let source = MOVED.replace("PREMISE", premise).replace("BODY", body);
            fs::write(&entry, with_padding(*padding, &source)).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.unestablished", "source.20"],
            );
        }
    }
}

#[test]
fn both_compilers_transport_count_keys_through_paired_sort() {
    const CLIENT: &str = include_str!("../fixtures/paired-count-order/client.truss");
    const INVALID: &str = include_str!("../fixtures/paired-count-order/invalid.truss.in");
    const SORT_RESULT: &str = "ensures if result { permuted_pairs(keys, values) } else { true }";

    let fixture = Fixture::new();
    let package = fixture.0.join("count-order-composed");
    fs::create_dir_all(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "count-order-composed" {
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/linear" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let implementation = paired_sort_source("W.CountEntry", Some("W = WordCounts"));
    assert_eq!(implementation.matches(SORT_RESULT).count(), 1);
    fs::write(
        package.join("sort.truss"),
        implementation.replace(
            SORT_RESULT,
            "ensures if result { permuted_pairs(keys, values) } else { values.len != keys.len }",
        ),
    )
    .unwrap();
    let client = package.join("main.truss");
    fs::write(&client, CLIENT).unwrap();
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
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/count-order-composed");
        succeed(bounded_output(&mut Command::new(image)));

        let invalid = package.join("invalid.truss");
        let check = ["check", "--diagnostic-format=json"];
        let seed = "    requires paired_sum(keys, rows, count, 3, MAX_INPUT)";
        let complement = "paired_sum(keys, rows, count, keys.len, MAX_INPUT)";
        let swap = "exchange_pairs(rows, keys, 0, 1)";
        for (premise, guarantee, body) in [
            (
                seed,
                "paired_sum(keys, other, count, keys.len, MAX_INPUT)",
                swap,
            ),
            (
                seed,
                "paired_sum(keys, rows, offset, keys.len, MAX_INPUT)",
                swap,
            ),
            (
                seed,
                complement,
                "exchange_pairs(&mutable rows[0..2], &mutable keys[1..3], 0, 1)",
            ),
            ("", complement, swap),
            (
                seed,
                complement,
                "exchange_pairs(rows, keys, 0, 1)\n    keys[2] = 1",
            ),
            (
                "    requires paired_sum(keys, rows, count, 2, MAX_INPUT)",
                "paired_sum(keys, rows, count, 2, MAX_INPUT)",
                "exchange_pairs(rows, keys, 0, 2)",
            ),
            (
                seed,
                "true",
                "proof { assert paired_sum_at(keys, rows, count, 3, MAX_INPUT, 3) }",
            ),
        ] {
            let source = INVALID
                .replace("PREMISE", premise)
                .replace("GUARANTEE", guarantee)
                .replace("BODY", body);
            fs::write(&invalid, source).unwrap();
            assert_rejected(
                &invoke(&check),
                &[
                    "proof.unestablished",
                    "proof.postcondition",
                    "proof.assertion",
                ],
            );
        }
        fs::remove_file(&invalid).unwrap();
        let wrong_key = CLIENT.replace(
            "initialize_next(keys, MAX_INPUT - rows[at].count)",
            "initialize_next(keys, rows[at].count)",
        );
        assert_ne!(wrong_key, CLIENT);
        fs::write(&client, wrong_key).unwrap();
        assert_rejected(&invoke(&check), &["proof.loop-invariant-back"]);
        fs::write(&client, CLIENT).unwrap();
    }
}

#[test]
fn both_compilers_compose_aligned_prefix_permutations_and_suffix_frames() {
    const CLIENT: &str = include_str!("../fixtures/paired-prefix/client.truss");
    const RESULT: &str = "ensures if result { permuted_pairs(keys, values) } else { true }";

    let fixture = Fixture::new();
    let package = fixture.0.join("paired-prefix");
    fs::create_dir_all(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "paired-prefix" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/linear" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let implementation = paired_sort_source("W.CountEntry", Some("W = WordCounts"));
    assert_eq!(implementation.matches(RESULT).count(), 1);
    fs::write(
        package.join("sort.truss"),
        implementation.replace(
            RESULT,
            "ensures if result { permuted_pairs(keys, values) } else { values.len != keys.len }",
        ),
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, CLIENT).unwrap();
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
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/paired-prefix");
        succeed(bounded_output(&mut Command::new(image)));

        for (old, changed) in [
            ("&mutable keys[0..shorter]", "&mutable keys[1..shorter + 1]"),
            (
                "    proof { assert second }",
                "    proof { assert second }\n    keys[active] = 70",
            ),
            (
                "    proof { assert second }",
                "    proof { assert second }\n    rows[active] = W.CountEntry { offset: 3, length: 7, count: 9 }",
            ),
        ] {
            let rejected = CLIENT.replacen(old, changed, 1);
            assert_ne!(rejected, CLIENT);
            fs::write(&entry, rejected).unwrap();
            assert_rejected(
                &invoke(&["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
        fs::write(&entry, CLIENT).unwrap();
    }
}

#[test]
fn both_compilers_verify_the_published_ordered_pair_sort() {
    const CASE: &str =
        include_str!("../../../library/collections/sort/tests/ordered-pairs/main.truss");
    const MANIFEST: &str =
        include_str!("../../../library/collections/sort/tests/ordered-pairs/package.truss");
    const LOCK: &str =
        include_str!("../../../library/collections/sort/tests/ordered-pairs/package.lock");

    let fixture = Fixture::new();
    let package = fixture.0.join("ordered-word-pairs");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("main.truss"), CASE).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("package.lock"), LOCK).unwrap();
    compiler_package::copy_dependencies(&package);

    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(directory)
                .args(args),
            std::time::Duration::from_secs(90),
        )
    };
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["build"]));
        succeed(invoke(compiler, &package, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/ordered-word-pairs");
        succeed(bounded_output(&mut Command::new(image)));
    }

    let (fresh, provider) =
        fresh_provider_consumer(&fixture, "collections/sort/inline", "Sort", MANIFEST, CASE);
    let provider = provider.join("inline_sort.truss");
    let source = fs::read_to_string(&provider).unwrap();
    for compiler in compilers {
        succeed(invoke(compiler, &fresh, &["check"]));
    }
    for (original, changed, rejected) in [
        (
            "values[start] = values[child]",
            "values[start] = value",
            "proof.assertion",
        ),
        (
            "        extract_all_admitted<Payload>(keys, values, shape.left, shape.right);\n",
            "",
            "proof.postcondition",
        ),
    ] {
        let invalid = source.replacen(original, changed, 1);
        assert_ne!(invalid, source);
        fs::write(&provider, invalid).unwrap();
        succeed(provider_cli(&fresh, "lock", &[]));
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &fresh, &["check", "--diagnostic-format=json"]),
                &[rejected, "proof.unestablished"],
            );
        }
    }
}

#[test]
fn both_compilers_verify_the_published_ordered_byte_sort() {
    const SOURCE: &str =
        include_str!("../../../library/collections/sort/tests/ordered-bytes/main.truss");
    const MANIFEST: &str =
        include_str!("../../../library/collections/sort/tests/ordered-bytes/package.truss");
    const LOCK: &str =
        include_str!("../../../library/collections/sort/tests/ordered-bytes/package.lock");

    let fixture = Fixture::new();
    let package = fixture.0.join("ordered-byte-keys");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("main.truss"), SOURCE).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("package.lock"), LOCK).unwrap();
    compiler_package::copy_dependencies(&package);

    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let run = |compiler: &Path, directory: &Path, args: &[&str]| {
        bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(directory)
                .args(args),
            std::time::Duration::from_secs(60),
        )
    };
    for compiler in compilers {
        succeed(run(compiler, &package, &["build"]));
        succeed(run(compiler, &package, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/ordered-byte-keys");
        succeed(bounded_output(&mut Command::new(image)));
    }

    let (fresh, provider) = fresh_provider_consumer(
        &fixture,
        "collections/sort/inline",
        "Sort",
        MANIFEST,
        SOURCE,
    );
    let provider = provider.join("inline_sort.truss");
    let source = fs::read_to_string(&provider).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &fresh, &["check"]));
    }
    for (original, changed) in [
        (
            "return bytes[a.offset + cut] < bytes[b.offset + cut]",
            "return bytes[a.offset + cut] > bytes[b.offset + cut]",
        ),
        ("keys[child] = held", "keys[child] = keys[start]"),
        (
            "function sort_ordered_byte_keys(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>, upper: UInt64) -> Bool {\n        if keys.len == 0 { return true }",
            "function sort_ordered_byte_keys(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>, upper: UInt64) -> Bool {\n        if keys.len == 0 { return false }",
        ),
    ] {
        let invalid = source.replacen(original, changed, 1);
        assert_ne!(invalid, source);
        fs::write(&provider, invalid).unwrap();
        succeed(provider_cli(&fresh, "lock", &[]));
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &fresh, &["check", "--diagnostic-format=json"]),
                &[
                    "proof.postcondition",
                    "proof.assertion",
                    "proof.unestablished",
                ],
            );
        }
    }
    let shifted_arena = SOURCE.replace(
        "check_view_order(&keys, &bytes[0..span]);",
        "check_view_order(&keys, &bytes[1..bytes.len]);",
    );
    assert_ne!(shifted_arena, SOURCE);
    fs::write(package.join("main.truss"), shifted_arena).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &package, &["check", "--diagnostic-format=json"]),
            &["proof.call-precondition"],
        );
    }
}

#[test]
fn both_compilers_check_masked_adjacent_order() {
    const SOURCE: &str = include_str!("../fixtures/masked-adjacent-order/main.truss");

    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for (stage, compiler) in compilers.into_iter().enumerate() {
        let package = fixture.0.join(format!("masked-adjacent-order-{stage}"));
        fs::create_dir(&package).unwrap();
        let module = package.join("main.truss");
        fs::write(&module, SOURCE).unwrap();
        fs::write(
            package.join("package.truss"),
            r#"package "masked-adjacent-order" {}"#,
        )
        .unwrap();

        let run = |args: &[&str]| {
            bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
                std::time::Duration::from_secs(20),
            )
        };
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));

        for (original, changed, rejected) in [
            (
                "    requires rows[first - 1].count != rows[first].count\n",
                "",
                "proof.postcondition",
            ),
            (
                "requires rows[first - 1].count != rows[first].count",
                "requires other[first - 1].count != other[first].count",
                "proof.postcondition",
            ),
            (
                "    requires rows[index].count == rows[index + 1].count\n",
                "",
                "proof.postcondition",
            ),
            (
                "    ensures forall(pair, keys.len - 1,\n        if rows[first + pair].count == rows[(first + 1) + pair].count",
                "    ensures forall(pair, keys.len - 1,\n        if rows[other + pair].count == rows[(other + 1) + pair].count",
                "proof.postcondition",
            ),
            (
                "    keys[2] = replacement",
                "    keys[1] = replacement",
                "proof.postcondition",
            ),
            (
                "    counts\n}",
                r#"    counts[1] = Count { count: counts[0].count, marker: 0 }
    proof {
        assert counts[0].count == counts[1].count
        assert forall(pair, 1, if counts[pair].count == counts[pair + 1].count {
            lex_rank(keys, pair, bytes) <= lex_rank(keys, pair + 1, bytes)
        } else { true })
    }
    counts
}"#,
                "proof.assertion",
            ),
            (
                "lex_rank(carried, pair, arena) <= lex_rank(carried, pair + 1, arena)",
                "lex_rank(keys, pair, arena) <= lex_rank(keys, pair + 1, arena)",
                "source.20",
            ),
            (
                "lex_rank(carried, pair, arena) <= lex_rank(carried, pair + 1, arena)",
                "lex_rank(carried, pair, bytes) <= lex_rank(carried, pair + 1, bytes)",
                "source.20",
            ),
        ] {
            let invalid = SOURCE.replacen(original, changed, 1);
            assert_ne!(invalid, SOURCE);
            fs::write(&module, invalid).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &[rejected, "proof.unestablished"],
            );
        }
    }
}

#[test]
fn both_compilers_replay_scoped_ordered_search() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/sort");
    let author = fixture.0.join("ordered-search-author");
    let provider_source = fs::read_to_string(library.join("inline/inline_sort.truss")).unwrap();
    let (_, routines) = provider_source
        .split_once("    private function lower_bound_word(")
        .unwrap();
    let (routines, _) = routines
        .split_once("    // Bottom-up heap construction")
        .unwrap();
    let body = format!(
        "implementation InlineSort of Sort {{\n    private function lower_bound_word({routines}}}\n"
    );
    let interface_source = fs::read_to_string(library.join("sort.truss")).unwrap();
    let (_, declarations) = interface_source
        .split_once("    function binary_search_word(")
        .unwrap();
    let (declarations, _) = declarations
        .split_once("    // Sort UInt64 keys into")
        .unwrap();
    let contract = "packages/truss/collections/sort/1.0.0";
    let dependency = author.join(contract);
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        format!("contract Sort {{\n    function binary_search_word({declarations}}}\n"),
    )
    .unwrap();
    let source = author.join("inline_sort.truss");
    fs::write(&source, &body).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
}
"#,
    )
    .unwrap();
    succeed(run(bootstrap, &dependency, &["lock"]));
    succeed(run(bootstrap, &dependency, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));

    let evidence = author.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        for verifier in compilers {
            succeed(run(verifier, &author, &["proof", "check"]));
        }
        if writer == bootstrap {
            fs::remove_file(&evidence).unwrap();
        }
    }

    let client = fixture.0.join("ordered-search-client");
    fs::create_dir_all(client.join(contract).parent().unwrap()).unwrap();
    fs::rename(&dependency, client.join(contract)).unwrap();
    let provider = client.join("packages/truss/collections/sort/inline/1.0.0");
    fs::create_dir_all(&provider).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_sort.truss",
    ] {
        fs::copy(author.join(name), provider.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/ordered-binary-search" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    bind Sort to provider "truss/collections/sort/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let main = client.join("main.truss");
    fs::write(&main, "function main() -> UInt8 { 0 }\n").unwrap();
    succeed(run(bootstrap, &client, &["lock"]));
    let lock = fs::read(client.join("package.lock")).unwrap();
    succeed(run(&stage_one, &client, &["lock"]));
    assert_eq!(fs::read(client.join("package.lock")).unwrap(), lock);
    for tool in compilers {
        succeed(run(tool, &client, &["check", "--replay-only"]));
    }
    fs::write(main, r#"function ordered_at(keys: &Slice<UInt64>, key: UInt64) -> UInt64 imports S = Sort effects { read(keys) }
    requires if keys.len > 0 { forall(pair, keys.len - 1, keys[pair] <= keys[pair + 1]) } else { true }
{
    match S.binary_search_ordered_word(keys, key) {
        Some(index) => index,
        None => keys.len,
    }
}

function main() -> UInt8 imports S = Sort {
    let keys: [UInt64; 8] = [2, 2, 5, 5, 5, 6, 8, 12]
    if ordered_at(&keys, 2) != 0 or ordered_at(&keys, 5) != 2
        or ordered_at(&keys, 12) != 7 or ordered_at(&keys, 7) != keys.len
        or ordered_at(&keys[1..7], 5) != 1 or ordered_at(&keys[1..1], 5) != 0 {
        return 1
    }
    match S.binary_search_word(&keys[1..7], 8) {
        Some(found) => { if found == 5 { 0 } else { 2 } },
        None => 3,
    }
}
"#).unwrap();
    let cold = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(
        String::from_utf8_lossy(&cold.stderr)
            .contains("provider truss/collections/sort/inline@1.0.0:Sort replayed=0 searched=0")
    );
    succeed(cold);
    for tool in compilers {
        succeed(run(tool, &client, &["build", "-o", "ordered-search"]));
        succeed(bounded_output(&mut Command::new(
            client.join("ordered-search"),
        )));
    }
    fs::rename(client.join(contract), &dependency).unwrap();
    let certified = fs::read(&evidence).unwrap();
    for (before, after) in [
        (
            "keys[index] == key { Some(index) }",
            "keys[index] != key { Some(index) }",
        ),
        (
            "if keys[middle] < key {\n                low = middle + 1",
            "if keys[middle] <= key {\n                low = middle + 1",
        ),
        (
            "word_suffix_excludes(keys, key, index)",
            "word_suffix_excludes(keys, key, index + 1)",
        ),
    ] {
        let invalid = body.replace(before, after);
        assert_ne!(invalid, body);
        fs::write(&source, invalid).unwrap();
        for tool in compilers {
            assert_rejected(
                &run(tool, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&evidence).unwrap(), certified);
        }
    }
}

#[test]
fn both_compilers_replay_generic_slice_cell_copies() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/collections/sort");
    let inline = fs::read_to_string(repository.join("inline/inline_sort.truss")).unwrap();
    let (_, body) = inline
        .split_once("    private function exchange_pairs<")
        .unwrap();
    let (body, _) = body.split_once("    private function sift_pairs<").unwrap();
    let (head, statements) = body.split_once("    {\n").unwrap();
    let (signature, _) = head.split_once(" effects").unwrap();

    let author = fixture.0.join("generic-copy-author");
    let contract = "packages/truss/collections/sort/1.0.0";
    let dependency = author.join(contract);
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        format!("contract Sort {{\n    function exchange_pairs<{head}}}\n"),
    )
    .unwrap();
    let provider_source = format!(
        "implementation InlineSort of Sort {{\n    function exchange_pairs<{signature}\n    {{\n{statements}}}\n"
    );
    let source = author.join("inline_sort.truss");
    fs::write(&source, &provider_source).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
}
"#,
    )
    .unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &author, &["lock"]));
    let proof = author.join("package.proof");
    succeed(invoke(bootstrap, &author, &["proof", "update"]));
    let approved = fs::read(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), approved);
    succeed(invoke(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("generic-copy-client");
    let provider = client.join("packages/truss/collections/sort/inline/1.0.0");
    fs::create_dir_all(client.join(contract).parent().unwrap()).unwrap();
    fs::rename(&dependency, client.join(contract)).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_sort.truss",
    ] {
        fs::copy(author.join(name), provider.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/generic-slice-copy" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    bind Sort to provider "truss/collections/sort/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"record Payload { point: UInt64, marker: UInt8 }

function main() -> UInt8 imports S = Sort {
    let mutable keys: [UInt64; 2] = [9, 1]
    let mutable scalar: [UInt8; 2] = [16, 32]
    S.exchange_pairs<UInt8>(&mutable scalar, &mutable keys, 0, 1)
    if keys[0] != 1 or keys[1] != 9 or scalar[0] != 32 or scalar[1] != 16 { return 1 }
    let mutable payload: [Payload; 2] = [Payload { point: 15, marker: 1 }, Payload { point: 78, marker: 2 }]
    S.exchange_pairs<Payload>(&mutable payload, &mutable keys, 0, 1)
    if keys[0] == 9 and keys[1] == 1 and payload[0].point == 78 and payload[0].marker == 2
        and payload[1].point == 15 and payload[1].marker == 1 { 0 } else { 2 }
}
"#).unwrap();
    succeed(invoke(bootstrap, &client, &["lock"]));
    let work = invoke(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(
        String::from_utf8_lossy(&work.stderr)
            .contains("provider truss/collections/sort/inline@1.0.0:Sort replayed=0 searched=0")
    );
    succeed(work);
    for compiler in compilers {
        succeed(invoke(compiler, &client, &["check", "--replay-only"]));
        succeed(invoke(compiler, &client, &["build", "-o", "slice-copy"]));
        succeed(bounded_output(&mut Command::new(client.join("slice-copy"))));
    }

    fs::rename(client.join(contract), &dependency).unwrap();
    let invalid = provider_source.replace(
        "values[first] = values[second]",
        "values[first] = keys[second]",
    );
    assert_ne!(invalid, provider_source);
    fs::write(&source, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(
            &invoke(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_compact_byte_key_comparison() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(package).args(args))
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("byte-comparison-author");
    let packages = author.join("packages/truss");
    let sort = packages.join("collections/sort/1.0.0");
    fs::create_dir_all(&sort).unwrap();
    let declarations = fs::read_to_string(library.join("collections/sort/sort.truss")).unwrap();
    let (interface, _) = declarations
        .split_once("    // Sort keys in lexicographic byte order")
        .unwrap();
    fs::write(
        sort.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(sort.join("sort.truss"), format!("{interface}}}\n")).unwrap();
    for (release, coordinate, body) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let target = packages.join(coordinate).join("1.0.0");
        fs::create_dir_all(&target).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(release).join(name), target.join(name)).unwrap();
        }
    }
    let body =
        fs::read_to_string(library.join("collections/sort/inline/inline_sort.truss")).unwrap();
    let (comparison, _) = body.split_once("    private function key_valid(").unwrap();
    let comparison = format!("{comparison}}}\n");
    let source = author.join("inline_sort.truss");
    fs::write(&source, &comparison).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();

    succeed(run(bootstrap, &sort, &["lock"]));
    succeed(run(bootstrap, &sort, &["proof", "update"]));
    succeed(run(bootstrap, &author, &["lock"]));
    let evidence = author.join("package.proof");
    for writer in compilers {
        succeed(run(writer, &author, &["proof", "update"]));
        for verifier in compilers {
            succeed(run(verifier, &author, &["proof", "check"]));
        }
        if writer == bootstrap {
            fs::remove_file(&evidence).unwrap();
        }
    }
    let approved = fs::read(&evidence).unwrap();
    let wrong =
        "left.length < right.length or left.length == right.length and left.index < right.index";
    let invalid = comparison.replace(wrong, "false");
    assert_ne!(invalid, comparison);
    fs::write(&source, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&evidence).unwrap(), approved);
    }
}

#[test]
fn both_compilers_replay_ranked_generic_slice_calls() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let source = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let (_, support) = source
        .split_once("    private function exchange_pairs<")
        .unwrap();
    let (support, _) = support
        .split_once("    private function lower_bound_word")
        .unwrap();
    let original = format!(
        "implementation InlineSort of Sort {{\n    private function exchange_pairs<{support}}}\n"
    );
    let declarations = include_str!("../../../library/collections/sort/sort.truss");
    let (_, declaration) = declarations
        .split_once("    function sort_by_word<")
        .unwrap();
    let (declaration, _) = declaration.split_once("    // For nondecreasing").unwrap();
    let author = fixture.0.join("ranked-slice-author");
    let contract = author.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("sort.truss"),
        format!("contract Sort {{\n    function sort_by_word<{declaration}}}\n"),
    )
    .unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = author.join("inline_sort.truss");
    let proof = author.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &author, &["lock"]));
    succeed(invoke(bootstrap, &author, &["proof", "update"]));
    let accepted = fs::read(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), accepted);
    succeed(invoke(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("ranked-slice-client");
    let copied_contract = client.join("packages/truss/collections/sort/1.0.0");
    let provider = client.join("packages/truss/collections/sort/inline/1.0.0");
    fs::create_dir_all(&copied_contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "sort.truss",
    ] {
        fs::copy(contract.join(name), copied_contract.join(name)).unwrap();
    }
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_sort.truss",
    ] {
        fs::copy(author.join(name), provider.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/ranked-generic-slice" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    bind Sort to provider "truss/collections/sort/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"record Payload { marker: UInt8, original: UInt64 }

function main() -> UInt8 imports S = Sort {
    let mutable short: [UInt64; 1] = [99]
    let mutable bytes: [UInt8; 3] = [80, 20, 40]
    if S.sort_by_word<UInt8>(&mutable bytes, &mutable short) or short[0] != 99
        or bytes[0] != 80 or bytes[1] != 20 or bytes[2] != 40 { return 1 }
    let mutable keys: [UInt64; 3] = [8, 2, 4]
    if S.sort_by_word<UInt8>(&mutable bytes, &mutable keys) == false { return 2 }
    if keys[0] != 2 or keys[1] != 4 or keys[2] != 8 or bytes[0] != 20 or bytes[1] != 40 or bytes[2] != 80 {
        return 3
    }
    let mutable records: [Payload; 3] = [
        Payload { marker: 4, original: 1099511627796 },
        Payload { marker: 8, original: 1099511627816 },
        Payload { marker: 2, original: 1099511627856 },
    ]
    let mutable scrambled: [UInt64; 3] = [4, 8, 2]
    if S.sort_by_word<Payload>(&mutable records, &mutable scrambled) == false { return 4 }
    if scrambled[0] != 2 or scrambled[1] != 4 or scrambled[2] != 8
        or records[0].marker != 2 or records[0].original != 1099511627856
        or records[1].marker != 4 or records[1].original != 1099511627796
        or records[2].marker != 8 or records[2].original != 1099511627816 { return 5 }
    let mutable single: [Payload; 1] = [Payload { marker: 6, original: 17 }]
    if S.sort_by_word<Payload>(&mutable single, &mutable short) and short[0] == 99
        and single[0].marker == 6 and single[0].original == 17 { 0 } else { 6 }
}
"#).unwrap();
    succeed(invoke(bootstrap, &client, &["lock"]));
    let work = invoke(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(
        String::from_utf8_lossy(&work.stderr)
            .contains("provider truss/collections/sort/inline@1.0.0:Sort replayed=0 searched=0")
    );
    succeed(work);
    for compiler in compilers {
        succeed(invoke(
            compiler,
            &client,
            &["build", "--replay-only", "-o", "ranked-slice"],
        ));
        succeed(bounded_output(&mut Command::new(
            client.join("ranked-slice"),
        )));
    }

    for (valid, invalid) in [
        ("root = child", "root = root"),
        (
            "if keys[root] >= keys[child]",
            "if keys[root] >= keys[count]",
        ),
        (
            "count <= keys.len and count <= values.len",
            "count <= keys.len",
        ),
        (
            "exchange_pairs<Element>(values, keys",
            "exchange_pairs<Element>(keys, values",
        ),
        (
            "if values.len != keys.len { return false }",
            "if values.len != keys.len { return true }",
        ),
        (
            "if values.len != keys.len { return false }",
            r#"if values.len != keys.len {
            if values.len > 1 and keys.len > 1 { exchange_pairs<Value>(values, keys, 0, 1) }
            return false
        }"#,
        ),
        (
            "sift_pairs<Value>(values, keys, keys.len, at)",
            "sift_pairs<Value>(values, keys, keys.len, keys.len)",
        ),
        (
            "exchange_pairs<Element>(values, keys, root, child)",
            "sift_pairs<Element>(values, keys, count, child)",
        ),
    ] {
        let invalid = original.replacen(valid, invalid, 1);
        assert_ne!(invalid, original);
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    fs::write(&source, original).unwrap();
    let mut forged = accepted;
    *forged.last_mut().unwrap() ^= 1;
    fs::write(&proof, forged).unwrap();
    for compiler in compilers {
        assert_rejected(
            &invoke(compiler, &author, &["proof", "check"]),
            &["package.proof"],
        );
    }
}

#[test]
fn both_compilers_replay_tracked_record_exchange() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let sort = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let (_, exchange) = sort
        .split_once("    private function exchange_tracked")
        .unwrap();
    let (exchange, _) = exchange
        .split_once("    private function sift_tracked")
        .unwrap();
    let (declaration, body) = exchange.split_once("    {\n").unwrap();
    let (signature, _) = declaration.split_once(" effects").unwrap();
    let original = format!(
        "implementation InlineSort of Sort {{\n    function exchange_tracked{signature}\n    {{\n{body}}}\n"
    );
    let author = fixture.0.join("tracked-record-author");
    let contract = author.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(contract.join("sort.truss"), format!(
        "record ByteKey {{ offset: UnsignedWord, length: UnsignedWord, index: UnsignedWord }}\n\n\
         contract Sort {{\n    function exchange_tracked{declaration}}}\n",
    )).unwrap();
    fs::write(
        author.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = author.join("inline_sort.truss");
    let proof = author.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &author, &["lock"]));
    succeed(invoke(bootstrap, &author, &["proof", "update"]));
    let accepted = fs::read(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "check"]));
    fs::remove_file(&proof).unwrap();
    succeed(invoke(&stage_one, &author, &["proof", "update"]));
    assert_eq!(fs::read(&proof).unwrap(), accepted);
    succeed(invoke(bootstrap, &author, &["proof", "check"]));

    let client = fixture.0.join("tracked-record-client");
    let copied_contract = client.join("packages/truss/collections/sort/1.0.0");
    let provider = client.join("packages/truss/collections/sort/inline/1.0.0");
    fs::create_dir_all(&copied_contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "sort.truss",
    ] {
        fs::copy(contract.join(name), copied_contract.join(name)).unwrap();
    }
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_sort.truss",
    ] {
        fs::copy(author.join(name), provider.join(name)).unwrap();
    }
    fs::write(
        client.join("package.truss"),
        r#"package "example/tracked-record-exchange" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    bind Sort to provider "truss/collections/sort/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(client.join("main.truss"), r#"function has_admitted_indices(keys: &Slice<S.ByteKey>, limit: UInt64) -> Bool
    imports S = Sort effects { read(keys) }
    ensures if result { forall(observed, keys.len, keys[observed].index <= limit) } else { true }
    terminates
{
    let mutable index = 0
    while index < keys.len
        invariant index <= keys.len
        invariant forall(observed, index, keys[observed].index <= limit)
        decreases keys.len - index
    {
        if keys[index].index > limit { return false }
        index = index + 1
    }
    true
}

function main() -> UInt8 imports S = Sort {
    let mutable keys: [S.ByteKey; 3] = [
        S.ByteKey { offset: 5, length: 17, index: 33 },
        S.ByteKey { offset: 2, length: 9, index: 11 },
        S.ByteKey { offset: 4, length: 15, index: 22 },
    ]
    if has_admitted_indices(&keys, 100) == false { return 4 }
    let after = S.exchange_tracked(&mutable keys, 0, 2, 100, 0)
    if after != 2 or keys[2].offset != 5 or keys[2].length != 17 or keys[2].index != 33
        or keys[0].offset != 4 or keys[0].length != 15 or keys[0].index != 22 { return 1 }
    let stationary = S.exchange_tracked(&mutable keys, 0, 2, 100, 1)
    if stationary != 1 or keys[1].offset != 2 or keys[1].length != 9 or keys[1].index != 11 { return 2 }
    let back = S.exchange_tracked(&mutable keys, 1, 1, 100, 1)
    if back == 1 and keys[1].offset == 2 and keys[1].length == 9 and keys[1].index == 11 { 0 } else { 3 }
}
"#).unwrap();
    succeed(invoke(bootstrap, &client, &["lock"]));
    let work = invoke(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(
        String::from_utf8_lossy(&work.stderr)
            .contains("provider truss/collections/sort/inline@1.0.0:Sort replayed=0 searched=0")
    );
    succeed(work);
    for compiler in compilers {
        succeed(invoke(
            compiler,
            &client,
            &["build", "-o", "tracked-records"],
        ));
        succeed(bounded_output(&mut Command::new(
            client.join("tracked-records"),
        )));
    }

    for (valid, invalid) in [
        ("keys[second] = held", "keys[second] = following"),
        (
            "keys[first] = following",
            "keys[first] = ByteKey { offset: following.offset, length: following.length, index: 18446744073709551615 }",
        ),
        (
            "keys[observed].index <= upper, first)",
            "keys[observed].index <= upper, keys.len)",
        ),
        (
            "if tracked == first { second }",
            "if tracked == first { first }",
        ),
    ] {
        let invalid = original.replacen(valid, invalid, 1);
        assert_ne!(invalid, original);
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &author, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_tracked_byte_sort() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let owner = fixture.0.join("byte-sort-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    let declarations = include_str!("../../../library/collections/sort/sort.truss");
    let (declarations, _) = declarations
        .split_once("    // On success keys are nondecreasing")
        .unwrap();
    fs::write(contract.join("sort.truss"), format!("{declarations}}}\n")).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    let source = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let (source, _) = source
        .split_once("    private function exchange_pairs<")
        .unwrap();
    let provider_source = format!("{source}}}\n");
    let entry = owner.join("inline_sort.truss");
    fs::write(&entry, &provider_source).unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    for (release, coordinate, body) in [
        ("memory/bytes", "memory/bytes", "bytes.truss"),
        (
            "memory/bytes/inline",
            "memory/bytes/inline",
            "inline_bytes.truss",
        ),
    ] {
        let dir = owner.join("packages/truss").join(coordinate).join("1.0.0");
        fs::create_dir_all(&dir).unwrap();
        for file in ["package.truss", "package.lock", "package.proof", body] {
            fs::copy(library.join(release).join(file), dir.join(file)).unwrap();
        }
    }
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    let proof = owner.join("package.proof");
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let chosen = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), chosen);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();

    let range = include_str!("../../../library/collections/sort/tests/range/main.truss");
    let (range_setup, unused) = range.split_once("function check_pair_search").unwrap();
    let (_, range_main) = unused.split_once("function main").unwrap();
    let range_main = range_main.replace("    if check_pair_search() == false { return 4 }\n", "");
    let range = format!("{range_setup}function main{range_main}");
    let tracked = include_str!("../../../library/collections/sort/tests/tracked/fixture.truss");
    let (_, tracked) = tracked.split_once("function within_index_bound").unwrap();
    let (tracked_setup, unused) = tracked.split_once("function check_pair_search").unwrap();
    let (_, tracked_main) = unused.split_once("function main").unwrap();
    let tracked_main = tracked_main
        .replace("    if check_pair_search() == false { return 7 }\n", "")
        .replace("    if check_prefix_order() == false { return 8 }\n", "");
    let tracked = format!("function within_index_bound{tracked_setup}function main{tracked_main}");
    for (case, manifest, source) in [
        (
            "range",
            include_str!("../../../library/collections/sort/tests/range/package.truss"),
            range,
        ),
        (
            "tracked",
            include_str!("../../../library/collections/sort/tests/tracked/package.truss"),
            tracked,
        ),
    ] {
        let client = fixture.0.join(case);
        let provider = client.join("packages/truss/collections/sort/inline/1.0.0");
        fs::create_dir_all(&provider).unwrap();
        for (name, body) in [
            ("collections/sort", "sort.truss"),
            ("memory/bytes", "bytes.truss"),
            ("memory/bytes/inline", "inline_bytes.truss"),
        ] {
            let package = client.join("packages/truss").join(name).join("1.0.0");
            fs::create_dir_all(&package).unwrap();
            for file in ["package.truss", "package.lock", "package.proof", body] {
                fs::copy(
                    owner
                        .join("packages/truss")
                        .join(name)
                        .join("1.0.0")
                        .join(file),
                    package.join(file),
                )
                .unwrap();
            }
        }
        for file in [
            "package.truss",
            "package.lock",
            "package.proof",
            "inline_sort.truss",
        ] {
            fs::copy(owner.join(file), provider.join(file)).unwrap();
        }
        fs::write(client.join("package.truss"), manifest).unwrap();
        fs::write(client.join("main.truss"), source).unwrap();
        succeed(invoke(bootstrap, &client, &["lock"]));
        let work = invoke(bootstrap, &client, &["check", "--proof-work-stats"]);
        assert!(
            String::from_utf8_lossy(&work.stderr).contains(
                "provider truss/collections/sort/inline@1.0.0:Sort replayed=0 searched=0"
            )
        );
        succeed(work);
        for compiler in compilers {
            succeed(invoke(
                compiler,
                &client,
                &["build", "-o", "native-byte-sort"],
            ));
            succeed(bounded_output(&mut Command::new(
                client.join("native-byte-sort"),
            )));
        }
    }

    for (before, after) in [
        (
            "position = exchange_tracked(keys, offset + root, offset + child, upper, position)",
            "position = exchange_tracked(keys, offset + root, offset + child, upper, root)",
        ),
        (
            "position = sift_tracked(keys, bytes, first, count, at, upper, position)",
            "position = sift_tracked(keys, bytes, first, count, at, upper, tracked)",
        ),
        (
            "sort_keys(keys, bytes, 0, keys.len, MAX_INDEX)\n        true",
            "sort_keys(keys, bytes, 0, keys.len, MAX_INDEX)\n        false",
        ),
        (
            "sort_keys(keys, bytes, first, end, upper)",
            "sort_keys(keys, bytes, first, end + 1, upper)",
        ),
    ] {
        let invalid = provider_source.replacen(before, after, 1);
        assert_ne!(invalid, provider_source);
        fs::write(&entry, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_paired_heap_swaps() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let (_, swaps) = provider
        .split_once("    private function initial_first_swap_left<")
        .unwrap();
    let (swaps, _) = swaps
        .split_once("    private function initial_frontier_left<")
        .unwrap();
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n    private function initial_first_swap_left<{swaps}}}\n"
    );
    let owner = fixture.0.join("paired-heap-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        "contract Sort { function ready() -> Bool }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (valid, invalid) in [
        ("values[child] = value", "values[child] = values[child]"),
        ("keys[child] = key", "keys[child] = keys[start]"),
        (
            "same_elements_except(keys, start, child)",
            "same_elements_except(keys, start, start)",
        ),
        ("parent >= start and parent != result", "parent >= start"),
        (
            "requires forall(parent, left,",
            "requires true or forall(parent, left,",
        ),
    ] {
        let changed = exact.replacen(valid, invalid, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_guarded_heap_holes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let (sift_declaration, next_sift) = (
        "    private function initial_sift_left_hole<",
        "    private function initial_promote_left_from_right_hole<",
    );
    let (swap_declaration, next_swap) = (
        "    private function first_swap_left<",
        "    private function first_swap_right<",
    );
    let extract = |first: &str, after: &str| {
        provider
            .split_once(first)
            .unwrap()
            .1
            .split_once(after)
            .unwrap()
            .0
    };
    let sift = extract(sift_declaration, next_sift);
    let swap = extract(swap_declaration, next_swap);
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{sift_declaration}{sift}{swap_declaration}{swap}}}\n"
    );
    let owner = fixture.0.join("heap-hole-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        "contract Sort { function ready() -> Bool }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (valid, invalid) in [
        (
            "if keys[root] >= keys[child] { return keys.len }",
            "if keys[root] <= keys[child] { return keys.len }",
        ),
        ("parent >= base and parent != result", "parent >= base"),
        ("and keys[0] == old(keys[1])", "and keys[0] == old(keys[2])"),
    ] {
        let changed = exact.replacen(valid, invalid, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_paired_heap_call_summaries() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let extract = |first: &str, after: &str| {
        provider
            .split_once(first)
            .unwrap()
            .1
            .split_once(after)
            .unwrap()
            .0
    };
    let start = "    private function initial_frontier_left<";
    let frontier = extract(
        start,
        "    private function initial_promote_right_from_right_hole<",
    );
    let promote = "    private function initial_promote_right_from_right_hole<";
    let support = extract(promote, "    private function initial_done(");
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n    private record InitialFrontier {{ predecessor: UInt64, hole: UInt64 }}\n{start}{frontier}{promote}{support}}}\n"
    );
    let owner = fixture.0.join("paired-call-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        "contract Sort { function ready() -> Bool }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (valid, invalid) in [
        (
            "InitialFrontier { predecessor: 2 * above + 1, hole: hole }",
            "InitialFrontier { predecessor: 2 * above + 2, hole: hole }",
        ),
        ("requires base <= above\n", ""),
        (
            "and base <= result.predecessor)",
            "and base <= result.predecessor and same_elements_except(keys, above, above))",
        ),
        ("values[child] = value", "values[child] = values[child]"),
    ] {
        let changed = exact.replacen(valid, invalid, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "check"]),
                &["package.proof"],
            );
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_readonly_heap_closure() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let first = "    private function initial_done(";
    let (_, remaining) = provider.split_once(first).unwrap();
    let (entries, _) = remaining
        .split_once("    private function initial_continue_mixed<")
        .unwrap();
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{first}{entries}}}\n"
    );
    let owner = fixture.0.join("readonly-heap-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        "contract Sort { function ready() -> Bool }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (valid, invalid) in [
        (
            "requires hole >= left and hole >= right",
            "requires hole >= left",
        ),
        (
            "initial_done(&keys, left, right, slot, base)",
            "initial_done(&keys, left, right, above, base)",
        ),
        ("        keys.len\n    }", "        hole\n    }"),
    ] {
        let changed = exact.replacen(valid, invalid, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_ranked_paired_heap_summaries() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let contract = include_str!("../../../library/collections/sort/sort.truss");
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let extract = |source: &'static str, first: &str, end: &str| {
        source
            .split_once(first)
            .unwrap()
            .1
            .split_once(end)
            .unwrap()
            .0
    };
    let model = "    model function left_child(";
    let models = extract(contract, model, "    model lemma heap_same_left_child(");
    let loop_start = "    private function initial_continue_mixed<";
    let ranked = extract(
        provider,
        loop_start,
        "    private function initial_close_frontier<",
    );
    let frontier = "    private function initial_frontier_left<";
    let supports = extract(provider, frontier, "    private function initial_done(");
    let checked = "    private function checked_same_children(";
    let sibling = extract(
        provider,
        checked,
        "    private function checked_same_left_child(",
    );
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n    private record InitialFrontier {{ predecessor: UInt64, hole: UInt64 }}\n{loop_start}{ranked}{frontier}{supports}{checked}{sibling}}}\n"
    );
    let owner = fixture.0.join("ranked-heap-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        format!("contract Sort {{\n    function ready() -> Bool\n{model}{models}}}\n"),
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (before, after) in [
        ("            invariant permuted_pairs(keys, values)\n", ""),
        ("decreases keys.len - hole", "decreases keys.len + hole"),
        (
            "                hole = frontier.hole",
            "                hole = hole",
        ),
        (
            "                above = frontier.predecessor",
            "                above = frontier.hole",
        ),
    ] {
        let changed = exact.replacen(before, after, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}
#[test]
fn both_compilers_replay_paired_heap_construction() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let contract = include_str!("../../../library/collections/sort/sort.truss");
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let extract = |source: &'static str, first: &str, end: &str| {
        source
            .split_once(first)
            .unwrap()
            .1
            .split_once(end)
            .unwrap()
            .0
    };
    let model = "    model function left_child(";
    let models = extract(contract, model, "    model lemma left_without_root(");
    let construction = "    private record InitialFrontier";
    let stages = extract(
        provider,
        construction,
        "    // The shape comes from the actual view extent.",
    );
    let checked = "    private function checked_same_children(";
    let siblings = extract(
        provider,
        checked,
        "    private function checked_same_point(",
    );
    let exact = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{construction}{stages}{checked}{siblings}}}\n"
    );
    let owner = fixture.0.join("heap-construction-author");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("sort.truss"),
        format!("contract Sort {{\n    function ready() -> Bool\n{model}{models}}}\n"),
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n",
    ).unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &exact).unwrap();
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));

    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let selected = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let selected = fs::read(&proof).unwrap();
    for (before, after) in [
        (
            "requires right == start and to_natural(start) + 1 == left",
            "requires right == start and to_natural(start) + 2 == left",
        ),
        (
            "frontier.predecessor, frontier.hole, left, right, base",
            "frontier.predecessor, frontier.predecessor, left, right, base",
        ),
        ("decreases at\n", "decreases keys.len - at\n"),
    ] {
        let changed = exact.replacen(before, after, 1);
        assert_ne!(changed, exact);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), selected);
        }
    }
}

#[test]
fn both_compilers_replay_readonly_heap_bounds() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let contract = include_str!("../../../library/collections/sort/sort.truss");
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let span = |source: &'static str, first: &str, end: &str| {
        let start = source.find(first).unwrap();
        source[start..].split_once(end).unwrap().0
    };
    let models = span(
        contract,
        "    model function left_child(",
        "    model lemma heap_same_point(",
    );
    let park = span(
        provider,
        "    private function park_guarded_prefix<",
        "    private function extract_and_restore<",
    );
    let left = span(
        provider,
        "    private function checked_left_without_root(",
        "    private function checked_next_same(",
    );
    let right_and_bounds = span(
        provider,
        "    private function checked_right_without_root(",
        "    private function checked_same_children(",
    );
    let original = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{park}{left}{right_and_bounds}}}\n"
    );
    let owner = fixture.0.join("readonly-heap-bounds-author");
    let dependency = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        format!("contract Sort {{\n    function ready() -> Bool\n{models}}}\n"),
    )
    .unwrap();
    fs::write(owner.join("package.truss"), "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n").unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), authored);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let accepted = fs::read(&proof).unwrap();
    for (before, after) in [
        (
            "instantiate(row, active, keys[row] <= peak, active - 1)",
            "instantiate(row, active, keys[row] <= peak, active)",
        ),
        (
            "checked_root_bounds_active(&keys, old_left, old_right, active, active, peak);",
            "",
        ),
        (
            "proof { apply root_bounds_active(keys, left, right, count, live, peak) }",
            "proof { assert true }",
        ),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(original, changed);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_paired_prefix_frames() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let original = r#"implementation InlineSort of Sort {
    function ready() -> Bool { true }
    private function swap_first<Payload>(keys: &mutable Slice<UInt64>, values: &mutable Slice<Payload>) -> ()
        effects { read(keys), write(keys), read(values), write(values) }
        requires keys.len == values.len and keys.len == 2
        ensures permuted_pairs(keys, values)
        terminates
    {
        let key = keys[0]
        let value = values[0]
        keys[0] = keys[1]
        values[0] = values[1]
        keys[1] = key
        values[1] = value
        proof { assert transposed_pairs(keys, values, 0, 1) }
    }
    private function keep_boundary<Payload>(keys: &mutable Slice<UInt64>, values: &mutable Slice<Payload>, last: UInt64) -> UInt64
        effects { read(keys), write(keys), read(values), write(values) }
        requires keys.len == values.len and last == 2 and last < keys.len
        ensures permuted_pairs(keys, values) and result == old(keys[last])
        terminates
    {
        swap_first<Payload>(&mutable keys[0..last], &mutable values[0..last]);
        keys[last]
    }
}
"#;
    let owner = fixture.0.join("paired-prefix-author");
    let dependency = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        "contract Sort { function ready() -> Bool }\n",
    )
    .unwrap();
    fs::write(owner.join("package.truss"), "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n").unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, original).unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), authored);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let accepted = fs::read(&proof).unwrap();
    for (before, after) in [
        ("&mutable values[0..last]", "&mutable values[0..last + 1]"),
        ("result == old(keys[last])", "result == old(keys[last - 1])"),
        ("&mutable keys[0..last]", "&mutable keys[1..last]"),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(original, changed);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_paired_extraction() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let contract = include_str!("../../../library/collections/sort/sort.truss");
    let provider = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let span = |source: &'static str, first: &str, end: &str| {
        let start = source.find(first).unwrap();
        source[start..].split_once(end).unwrap().0
    };
    let models = span(
        contract,
        "    model function left_child(",
        "    model predicate byte_key_spans(",
    );
    let frontier = span(
        provider,
        "    private record Frontier",
        "    private function initial_first_swap_left<",
    );
    let sift = span(
        provider,
        "    private function frontier_left<",
        "    private function left_except(",
    );
    let extract = span(
        provider,
        "    private function first_sift<",
        "    private function checked_extend_ordered_suffix(",
    );
    let checked = span(
        provider,
        "    private function checked_extend_ordered_suffix(",
        "    private function before_admitted_byte_keys(",
    );
    let original = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{frontier}{sift}{extract}{checked}}}\n"
    );
    let owner = fixture.0.join("paired-extraction-author");
    let dependency = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        format!("contract Sort {{\n    function ready() -> Bool\n{models}}}\n"),
    )
    .unwrap();
    fs::write(owner.join("package.truss"), "package \"truss/collections/sort/inline\" {\n    requires Sort from \"truss/collections/sort\" version \"1.0.0\"\n}\n").unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            succeed(invoke(reader, &owner, &["proof", "update"]));
            assert_eq!(fs::read(&proof).unwrap(), authored);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let accepted = fs::read(&proof).unwrap();
    for (before, after) in [
        ("&mutable values[0..slot]", "&mutable values[0..active]"),
        (
            "assert keys[slot] == old(keys[0])",
            "assert keys[slot] == old(keys[1])",
        ),
        ("checked_extend_ordered_suffix(&keys, slot, active);", ""),
        ("decreases active", "decreases keys.len - active"),
        ("left = next.left", "left = next.right"),
        (
            "invariant if active < keys.len { keys[0] <= keys[active] } else { true }",
            "invariant true",
        ),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(original, changed);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_division_and_guarded_pair_permutation() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let sorting = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let first = sorting
        .find("    private function shape_for_extent(")
        .unwrap();
    let shape = sorting[first..]
        .split_once("    function sort_ordered_word_pairs<")
        .unwrap()
        .0;
    let shape = shape.replacen(
        "let residue = extent modulo 2",
        "let residue = if extent > 1 { extent modulo 2 } else { extent modulo 2 }",
        1,
    );
    let operations = r#"
    private function exchange<Payload>(keys: &mutable Slice<UInt64>, values: &mutable Slice<Payload>) -> ()
        effects { read(keys), write(keys), read(values), write(values) }
        requires keys.len == values.len and 1 < keys.len
        ensures permuted_pairs(keys, values)
        terminates
    {
        let key = keys[0]
        let value = values[0]
        keys[0] = keys[1]
        values[0] = values[1]
        keys[1] = key
        values[1] = value
        proof { assert transposed_pairs(keys, values, 0, 1) }
    }
    function exchange_if_possible<Payload>(keys: &mutable Slice<UInt64>, values: &mutable Slice<Payload>) -> Bool {
        if keys.len != values.len { return false }
        if keys.len == 0 { return true }
        let shape = shape_for_extent(keys.len)
        if shape.left > 0 { exchange<Payload>(keys, values) }
        true
    }
"#;
    let original = format!(
        "implementation Pairs of PairOrder {{\n    private record Shape {{ left: UInt64, right: UInt64 }}\n{shape}{operations}}}\n"
    );
    let owner = fixture.0.join("guarded-pairs-author");
    let dependency = owner.join("packages/test/pair-order/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"test/pair-order\" {}\n",
    )
    .unwrap();
    fs::write(dependency.join("pair_order.truss"), r#"
contract PairOrder {
    function exchange_if_possible<Payload>(keys: &mutable Slice<UInt64>, values: &mutable Slice<Payload>) -> Bool
        effects { read(keys), write(keys), read(values), write(values) }
        ensures if result { permuted_pairs(keys, values) } else { keys.len != values.len and unchanged(keys) and unchanged(values) }
        terminates
}
"#).unwrap();
    fs::write(owner.join("package.truss"), "package \"test/pairs\" {\n    requires PairOrder from \"test/pair-order\" version \"1.0.0\"\n}\n").unwrap();
    let source = owner.join("pairs.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let accepted = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let accepted = fs::read(&proof).unwrap();
    for (before, after) in [
        ("extent modulo 2", "(extent - 1) modulo 2"),
        ("extent modulo 2", "extent modulo 3"),
        (
            "if keys.len != values.len { return false }",
            "if keys.len != values.len { return true }",
        ),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(original, changed);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
}

#[test]
fn both_compilers_replay_lexical_rank_witness() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let invoke = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let sorting = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let contract = include_str!("../../../library/collections/sort/sort.truss");
    let first = sorting
        .find("    private function before_admitted_byte_keys(")
        .unwrap();
    let comparison = sorting[first..]
        .split_once("    private function byte_initial_done(")
        .unwrap()
        .0;
    let step_start = sorting
        .find("    private function byte_initial_frontier_step(")
        .unwrap();
    let step = sorting[step_start..]
        .split_once("    private function byte_initial_continue_mixed(")
        .unwrap()
        .0;
    let model_start = contract.find("    model function left_child(").unwrap();
    let child_models = contract[model_start..]
        .lines()
        .take(2)
        .collect::<Vec<_>>()
        .join("\n");
    let loop_start = sorting
        .find("    private function byte_initial_continue_mixed(")
        .unwrap();
    let mixed_loop = sorting[loop_start..]
        .split_once("    private function byte_initial_close_frontier(")
        .unwrap()
        .0;
    let frontier = sorting
        .lines()
        .find(|line| line.starts_with("    private record Frontier "))
        .unwrap();
    let key = contract
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    let spans_start = contract
        .find("    model predicate byte_key_spans(")
        .unwrap();
    let spans = contract[spans_start..]
        .split_once("    model predicate byte_key_indices(")
        .unwrap()
        .0;
    let snapshot = r#"
    private function preserve_first(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>)
        -> () effects { read(keys), write(keys), read(bytes) }
        requires keys.len >= 3
        ensures lex_rank(keys, 0, bytes) == old(lex_rank(keys, 0, bytes))
        terminates
    {
        let held = keys[1]
        keys[1] = keys[2]
        keys[2] = held
    }

    private function preserve_first_by_call(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>)
        -> () effects { read(keys), write(keys), read(bytes) }
        requires keys.len >= 3
        ensures lex_rank(keys, 0, bytes) == old(lex_rank(keys, 0, bytes))
        terminates
    {
        preserve_first(keys, bytes)
    }
"#;
    let original = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{frontier}\n{comparison}{step}{mixed_loop}{snapshot}}}\n"
    );
    let owner = fixture.0.join("lexical-witness-author");
    let store = owner.join("packages/truss");
    let dependency = store.join("collections/sort/1.0.0");
    fs::create_dir_all(&dependency).unwrap();
    fs::write(
        dependency.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        dependency.join("sort.truss"),
        format!(
            "{key}\ncontract Sort {{\n    function ready() -> Bool\n{spans}{child_models}\n}}\n"
        ),
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/bytes");
    for (release, directory, source) in [
        ("memory/bytes", ".", "bytes.truss"),
        ("memory/bytes/inline", "inline", "inline_bytes.truss"),
    ] {
        let staged = store.join(release).join("1.0.0");
        fs::create_dir_all(&staged).unwrap();
        for name in ["package.truss", "package.lock", "package.proof", source] {
            fs::copy(library.join(directory).join(name), staged.join(name)).unwrap();
        }
    }
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" {
    requires Sort from "truss/collections/sort" version "1.0.0"
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = owner.join("inline_sort.truss");
    let proof = owner.join("package.proof");
    fs::write(&source, &original).unwrap();
    succeed(invoke(bootstrap, &dependency, &["lock"]));
    succeed(invoke(bootstrap, &dependency, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    for writer in compilers {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        let authored = fs::read(&proof).unwrap();
        for reader in compilers {
            succeed(invoke(reader, &owner, &["proof", "check"]));
            assert_eq!(fs::read(&proof).unwrap(), authored);
        }
        if writer == bootstrap {
            fs::remove_file(&proof).unwrap();
        }
    }
    let accepted = fs::read(&proof).unwrap();
    for (before, after) in [
        (
            "B.matching_prefix(bytes, a.offset,",
            "B.matching_prefix(bytes, b.offset,",
        ),
        (
            "return bytes[a.offset + cut] < bytes[b.offset + cut]",
            "return bytes[a.offset + cut] > bytes[b.offset + cut]",
        ),
        ("and a.index < b.index", "and a.index <= b.index"),
        (
            "lex_rank_witness(keys, left, right, bytes, cut)",
            "lex_rank_witness(keys, left, right, bytes, cut + 1)",
        ),
        (
            "to_natural(keys[at].length) <= bytes.len, left)",
            "to_natural(keys[at].index) <= bytes.len, left)",
        ),
        ("<= bytes.len, right)", "<= bytes.len, keys.len)"),
        ("keys[child] = held", "keys[child] = keys[child]"),
        (
            "old(lex_rank(keys, 0, bytes))",
            "old(lex_rank(keys, 1, bytes))",
        ),
        (
            "        ensures lex_rank(keys, 0, bytes) == old(lex_rank(keys, 0, bytes))\n",
            "",
        ),
        ("hole = frontier.hole", "hole = frontier.predecessor"),
        (
            "return byte_initial_frontier_left(keys, bytes, initial_above, left, right, base)",
            "return byte_initial_frontier_right(keys, bytes, initial_above, left, right, base)",
        ),
        (
            "ensures permuted_elements(keys) and ((result == keys.len or result == 2 * (2 * to_natural(above) + 1) + 1",
            "ensures ((result == keys.len or result == 2 * (2 * to_natural(above) + 1) + 1",
        ),
        (
            "if before_ranked_byte_keys(&keys, bytes, first, first + 1) { first + 1 } else { first }",
            "if before_ranked_byte_keys(&keys, bytes, first, first + 1) { first } else { first + 1 }",
        ),
        (
            "and parent != result { lex_rank(keys, parent, bytes)",
            " { lex_rank(keys, parent, bytes)",
        ),
        (
            "before_admitted_byte_keys(keys, bytes, left, right)",
            "before_admitted_byte_keys(keys, bytes, right, left)",
        ),
    ] {
        let changed = original.replacen(before, after, 1);
        assert_ne!(original, changed);
        fs::write(&source, changed).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
    }
    let false_loop = format!(
        "{}{}",
        original.trim_end().strip_suffix('}').unwrap(),
        r#"    private function false_loop(keys: &mutable Slice<ByteKey>, budget: UInt64) -> UInt64 effects { read(keys), write(keys) }
        requires keys.len > 0
        ensures result == 0
        terminates
    {
        let mutable remaining = budget
        while remaining > 0
            invariant permuted_elements(keys)
            decreases remaining
        {
            remaining = remaining - 1
        }
        1
    }
}
"#,
    );
    fs::write(&source, false_loop).unwrap();
    for compiler in compilers {
        assert_rejected(
            &invoke(compiler, &owner, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(fs::read(&proof).unwrap(), accepted);
    }
}

#[test]
fn both_compilers_replay_published_lexical_bound_instances() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let package = fixture.0.join("park-lexical-key");
    let contract = package.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "truss/collections/sort/inline" { requires Sort from "truss/collections/sort" version "1.0.0" }"#,
    )
    .unwrap();
    let declaration = include_str!("../../../library/collections/sort/sort.truss");
    let key = declaration
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    let models = declaration
        .lines()
        .filter(|line| {
            line.contains("model function left_child(")
                || line.contains("model function right_child(")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let lemmas_start = declaration
        .find("    model lemma byte_left_without_root(")
        .unwrap();
    let lemmas = declaration[lemmas_start..]
        .split_once("    model lemma byte_heap_same_point(")
        .unwrap()
        .0;
    fs::write(
        contract.join("sort.truss"),
        format!("{key}\ncontract Sort {{\n    function ready() -> Bool\n{models}\n{lemmas}}}\n"),
    )
    .unwrap();

    let implementation = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let authored = implementation
        .find("    private function byte_park_guarded_prefix(")
        .unwrap();
    let functions = implementation[authored..]
        .split_once("    private function byte_extract_and_restore(")
        .unwrap()
        .0;
    let source = format!(
        "implementation InlineSort of Sort {{\n    function ready() -> Bool {{ true }}\n{functions}}}\n"
    );
    let body = package.join("inline_sort.truss");
    let evidence = package.join("package.proof");
    fs::write(&body, &source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(at)
                .args(args),
        )
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &package, &["lock"]));
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &package, &["proof", "update"]));
        succeed(invoke(reader, &package, &["proof", "check"]));
        fs::remove_file(&evidence).unwrap();
    }

    let lemma = "proof { apply byte_root_bounds_active(keys, bytes, old_left, old_right, active, active, peak) }";
    for mutated in [
        source.replacen(lemma, "", 1),
        source.replacen(
            "lex_rank(peak, 0, bytes), active - 1)",
            "lex_rank(peak, 0, bytes), active)",
            1,
        ),
        source.replacen(
            lemma,
            &format!("{lemma}\n        keys[0] = ByteKey {{ offset: 0, length: 0, index: 100 }}"),
            1,
        ),
    ] {
        assert_ne!(mutated, source);
        fs::write(&body, mutated).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &package, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!evidence.exists());
        }
    }
}
#[test]
fn both_compilers_replay_fixed_record_array_copy() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let owner = fixture.0.join("record-array-owner");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    let declaration = include_str!("../../../library/collections/sort/sort.truss");
    let key = declaration
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    fs::write(
        contract.join("sort.truss"),
        format!("{key}\ncontract Sort {{ function ready() -> Bool }}\n"),
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" { requires Sort from "truss/collections/sort" version "1.0.0" }"#,
    )
    .unwrap();
    let implementation = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let copy = implementation[implementation
        .find("    private function byte_extract_and_restore(")
        .unwrap()..]
        .split_once("        let mutable peak: [ByteKey; 1]")
        .unwrap()
        .1
        .split_once("\n\n        let parked")
        .unwrap()
        .0;
    let source = format!(
        r#"implementation InlineSort of Sort {{
    function ready() -> Bool {{
        let keys: [ByteKey; 1] = [ByteKey {{ offset: 0, length: 1, index: 7 }}]
        let bytes: [UInt8; 1] = [97]
        copied_peak(&keys, &bytes) == 7
    }}
    private function read_peak(peak: &Slice<ByteKey>) -> UInt64 effects {{ read(peak) }}
        requires peak.len > 0
        ensures result == peak[0].index
        terminates
    {{
        peak[0].index
    }}
    private function copied_peak(keys: &Slice<ByteKey>, bytes: &Slice<UInt8>)
        -> UInt64 effects {{ read(keys), read(bytes) }}
        requires keys.len > 0
        ensures result == keys[0].index
        terminates
    {{
        let mutable peak: [ByteKey; 1]{copy}
        proof {{ assert lex_rank(peak, 0, bytes) == lex_rank(keys, 0, bytes) }}
        read_peak(&peak)
    }}
}}
"#
    );
    let body = owner.join("inline_sort.truss");
    let evidence = owner.join("package.proof");
    fs::write(&body, &source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(at).args(args))
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    let mut published = None;
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        succeed(invoke(reader, &owner, &["proof", "check"]));
        let authored = fs::read(&evidence).unwrap();
        if let Some(previous) = &published {
            assert_eq!(&authored, previous);
        }
        published = Some(authored);
        fs::remove_file(&evidence).unwrap();
    }

    let consumer = fixture.0.join("record-array-consumer");
    let staged_contract = consumer.join("packages/truss/collections/sort/1.0.0");
    let staged_provider = consumer.join("packages/truss/collections/sort/inline/1.0.0");
    fs::create_dir_all(&staged_contract).unwrap();
    fs::create_dir_all(&staged_provider).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "sort.truss",
    ] {
        fs::copy(contract.join(name), staged_contract.join(name)).unwrap();
    }
    for name in ["package.truss", "package.lock", "inline_sort.truss"] {
        fs::copy(owner.join(name), staged_provider.join(name)).unwrap();
    }
    fs::write(staged_provider.join("package.proof"), published.unwrap()).unwrap();
    fs::write(consumer.join("package.truss"), r#"package "record-array-consumer" { requires Sort from "truss/collections/sort" version "1.0.0" bind Sort to provider "truss/collections/sort/inline" version "1.0.0" }"#).unwrap();
    fs::write(
        consumer.join("main.truss"),
        "function main() -> UInt8 imports S = Sort effects {} { if S.ready() { 0 } else { 1 } }\n",
    )
    .unwrap();
    succeed(invoke(bootstrap, &consumer, &["lock"]));
    for compiler in compilers {
        succeed(invoke(compiler, &consumer, &["check", "--replay-only"]));
        succeed(invoke(compiler, &consumer, &["run"]));
    }

    for replacement in [
        "peak[0] = ByteKey { offset: 0, length: 0, index: 0 }",
        "peak[1] = keys[0]",
    ] {
        let mutated = source.replacen("peak[0] = keys[0]", replacement, 1);
        assert_ne!(mutated, source);
        fs::write(&body, mutated).unwrap();
        for compiler in compilers {
            assert_rejected(
                &invoke(compiler, &owner, &["proof", "update"]),
                &["package.proof"],
            );
            assert!(!evidence.exists());
        }
    }
}
#[test]
fn both_compilers_replay_lexical_order_after_prefix_permutation() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let owner = fixture.0.join("lexical-record-prefix");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    let declaration = include_str!("../../../library/collections/sort/sort.truss");
    let key = declaration
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    fs::write(
        contract.join("sort.truss"),
        format!("{key}\ncontract Sort {{ function ready() -> Bool }}\n"),
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" { requires Sort from "truss/collections/sort" version "1.0.0" }"#,
    )
    .unwrap();
    let implementation = include_str!("../../../library/collections/sort/inline/inline_sort.truss");
    let extract = implementation
        .split_once("    private function byte_extract_and_restore(")
        .unwrap()
        .1;
    let order = extract
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix("requires if active < keys.len { forall(pair,")
        })
        .unwrap()
        .strip_suffix(" } else { true }")
        .unwrap();
    let order = format!("forall(pair,{order}");
    let source = format!(
        r#"implementation InlineSort of Sort {{
    function ready() -> Bool {{ true }}
    private function exchange_prefix(keys: &mutable Slice<ByteKey>) -> ()
        effects {{ read(keys), write(keys) }}
        requires keys.len > 1
        ensures permuted_elements(keys)
        terminates
    {{
        let first: UInt64 = 0
        let second: UInt64 = 1
        let held = keys[first]
        keys[first] = keys[second]
        keys[second] = held
        proof {{ assert transposed_elements(keys, first, second) }}
    }}
    private function preserve_tail(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>, other: &Slice<UInt8>,
        active: UInt64) -> () effects {{ read(keys), write(keys), read(bytes), read(other) }}
        requires 1 < active and to_natural(active) + 1 < keys.len
        requires {order}
        ensures permuted_elements(keys) and {order}
        terminates
    {{
        exchange_prefix(&mutable keys[0..active])
    }}
}}
"#
    );
    let body = owner.join("inline_sort.truss");
    let evidence = owner.join("package.proof");
    fs::write(&body, &source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(at).args(args))
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    let mut previous = None;
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        succeed(invoke(reader, &owner, &["proof", "check"]));
        let authored = fs::read(&evidence).unwrap();
        if let Some(previous) = &previous {
            assert_eq!(&authored, previous);
        }
        previous = Some(authored);
        fs::remove_file(&evidence).unwrap();
    }
    for mutated in [
        source.replacen("        ensures permuted_elements(keys)\n", "", 1),
        source.replacen("keys[0..active]", "keys[0..active + 1]", 1),
        source.replacen(
            &format!("ensures permuted_elements(keys) and {order}"),
            &format!("ensures permuted_elements(keys) and {}", order.replace(", bytes)", ", other)")),
            1,
        ),
        source.replacen(
            "exchange_prefix(&mutable keys[0..active])",
            "exchange_prefix(&mutable keys[0..active]);\n        keys[active] = ByteKey { offset: 0, length: 0, index: 0 }",
            1,
        ),
    ] {
        assert_ne!(mutated, source);
        fs::write(&body, mutated).unwrap();
        for compiler in compilers {
            assert_rejected(&invoke(compiler, &owner, &["proof", "update"]), &["package.proof"]);
            assert!(!evidence.exists());
        }
    }
}
#[test]
fn both_compilers_restrict_record_sum_to_checked_prefix() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let owner = fixture.0.join("record-sum-prefix");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    let declaration = include_str!("../../../library/collections/sort/sort.truss");
    let key = declaration
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    let spans = declaration[declaration
        .find("    model predicate byte_key_spans(")
        .unwrap()..]
        .split_once("\n    }")
        .unwrap()
        .0;
    fs::write(
        contract.join("sort.truss"),
        format!("{key}\ncontract Sort {{\n    function ready() -> Bool\n{spans}\n    }}\n}}\n"),
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" { requires Sort from "truss/collections/sort" version "1.0.0" }"#,
    )
    .unwrap();
    let source = r#"implementation InlineSort of Sort {
    function ready() -> Bool { true }
    private function check_spans(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>) -> ()
        effects { read(keys), write(keys), read(bytes) }
        requires byte_key_spans(keys, bytes)
        terminates
    {
    }
    private function shorten_keys(keys: &mutable Slice<ByteKey>, bytes: &Slice<UInt8>, other: &Slice<UInt8>,
        active: UInt64) -> () effects { read(keys), write(keys), read(bytes), read(other) }
        requires 0 < active and active < keys.len
        requires byte_key_spans(keys, bytes)
        terminates
    {
        check_spans(&mutable keys[0..active], bytes)
    }
}
"#;
    let body = owner.join("inline_sort.truss");
    let evidence = owner.join("package.proof");
    fs::write(&body, source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(at).args(args))
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    let mut previous = None;
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        succeed(invoke(reader, &owner, &["proof", "check"]));
        let authored = fs::read(&evidence).unwrap();
        if let Some(previous) = &previous {
            assert_eq!(&authored, previous);
        }
        previous = Some(authored);
        fs::remove_file(&evidence).unwrap();
    }
    let unjustified_sum = r#"implementation InlineSort of Sort {
    function ready() -> Bool { true }
    private function bound_sum(keys: &mutable Slice<ByteKey>) -> () effects { read(keys), write(keys) }
        requires keys.len > 0
        ensures forall(at, keys.len, to_natural(keys[at].offset) + to_natural(keys[at].length) <= 18446744073709551615)
        terminates
    {
    }
}
"#;
    for mutated in [
        source.replacen("keys[0..active], bytes", "keys[0..active], other", 1),
        source.replace("requires 0 < active and active < keys.len\n        requires byte_key_spans(keys, bytes)",
            "requires 0 < active and active + 1 <= keys.len\n        requires forall(at, active, to_natural(keys[at].offset) + to_natural(keys[at].length) <= bytes.len)")
            .replace("keys[0..active], bytes", "keys[0..active + 1], bytes"),
        unjustified_sum.to_owned(),
    ] {
        assert_ne!(mutated, source);
        fs::write(&body, mutated).unwrap();
        for compiler in compilers {
            assert_rejected(&invoke(compiler, &owner, &["proof", "update"]), &["package.proof"]);
            assert!(!evidence.exists());
        }
    }
}

#[test]
fn both_compilers_replay_untouched_records_across_prefix_calls() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let owner = fixture.0.join("record-prefix-epochs");
    let contract = owner.join("packages/truss/collections/sort/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"truss/collections/sort\" {}\n",
    )
    .unwrap();
    let declaration = include_str!("../../../library/collections/sort/sort.truss");
    let key = declaration
        .lines()
        .find(|line| line.starts_with("record ByteKey "))
        .unwrap();
    let lemma = declaration[declaration
        .find("    model lemma byte_extend_ordered_suffix(")
        .unwrap()..]
        .split_once("\n    }")
        .unwrap()
        .0;
    fs::write(
        contract.join("sort.truss"),
        format!("{key}\ncontract Sort {{\n    function ready() -> Bool\n{lemma}\n    }}\n}}\n"),
    )
    .unwrap();
    fs::write(
        owner.join("package.truss"),
        r#"package "truss/collections/sort/inline" { requires Sort from "truss/collections/sort" version "1.0.0" }"#,
    )
    .unwrap();
    let source = r#"implementation InlineSort of Sort {
    function ready() -> Bool { true }
    private function exchange_prefix(keys: &mutable Slice<ByteKey>) -> ()
        effects { read(keys), write(keys) }
        requires keys.len > 1
        ensures permuted_elements(keys)
        terminates
    {
        let first: UInt64 = 0
        let second: UInt64 = 1
        let held = keys[first]
        keys[first] = keys[second]
        keys[second] = held
        proof { assert transposed_elements(keys, first, second) }
    }
    private function read_outside(keys: &mutable Slice<ByteKey>, first: UInt64, second: UInt64, at: UInt64)
        -> UInt64 effects { read(keys), write(keys) }
        requires 1 < second and second < first and first <= at and at < keys.len
        ensures permuted_elements(keys) and result == old(keys[at].index)
        terminates
    {
        exchange_prefix(&mutable keys[0..first]);
        exchange_prefix(&mutable keys[0..second]);
        keys[at].index
    }
    private function extend_order(keys: &Slice<ByteKey>, bytes: &Slice<UInt8>, slot: UInt64, suffix: UInt64)
        -> () effects { read(keys), read(bytes) }
        requires to_natural(slot) + 1 == suffix and suffix < keys.len
        requires lex_rank(keys, slot, bytes) <= lex_rank(keys, slot + 1, bytes)
        requires forall(pair, keys.len - suffix - 1, lex_rank(keys, suffix + pair, bytes) <= lex_rank(keys, (suffix + 1) + pair, bytes))
        ensures forall(pair, keys.len - slot - 1, lex_rank(keys, slot + pair, bytes) <= lex_rank(keys, (slot + 1) + pair, bytes))
        terminates
    {
        proof { apply byte_extend_ordered_suffix(keys, bytes, slot, suffix) }
    }
}
"#;
    let body = owner.join("inline_sort.truss");
    let evidence = owner.join("package.proof");
    fs::write(&body, source).unwrap();
    let invoke = |compiler: &Path, at: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(at).args(args))
    };
    succeed(invoke(bootstrap, &contract, &["lock"]));
    succeed(invoke(bootstrap, &contract, &["proof", "update"]));
    succeed(invoke(bootstrap, &owner, &["lock"]));
    let mut previous = None;
    for (writer, reader) in [(compilers[0], compilers[1]), (compilers[1], compilers[0])] {
        succeed(invoke(writer, &owner, &["proof", "update"]));
        succeed(invoke(reader, &owner, &["proof", "check"]));
        let authored = fs::read(&evidence).unwrap();
        if let Some(previous) = &previous {
            assert_eq!(&authored, previous);
        }
        previous = Some(authored);
        fs::remove_file(&evidence).unwrap();
    }
    for mutated in [
        source.replacen("keys[0..first]", "keys[0..at + 1]", 1),
        source.replacen("keys[0..second]", "keys", 1).replace("&mutable keys);", "keys);"),
        source.replacen(
            "        exchange_prefix(&mutable keys[0..second]);",
            "        keys[at] = ByteKey { offset: 0, length: 0, index: 0 }\n        exchange_prefix(&mutable keys[0..second]);",
            1,
        ),
        source.replacen("        proof { apply byte_extend_ordered_suffix(keys, bytes, slot, suffix) }", "", 1),
    ] {
        assert_ne!(mutated, source);
        fs::write(&body, mutated).unwrap();
        for compiler in compilers {
            assert_rejected(&invoke(compiler, &owner, &["proof", "update"]), &["package.proof"]);
            assert!(!evidence.exists());
        }
    }
}

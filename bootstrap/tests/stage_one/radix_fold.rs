use super::*;

const CONTRACT: &str = include_str!("../fixtures/radix-fold/contract.truss");
const PROVIDER: &str = include_str!("../fixtures/radix-fold/provider.truss");
const STEPS: &str = include_str!("../fixtures/radix-fold/steps.truss");
const GUARDED: &str = include_str!("../fixtures/radix-fold/guarded.truss");
const GUARANTEE: &str =
    "    ensures if result { radix_fold(digits, 0, 1, 0, 10, 48, 9) } else { true }";

fn run(compiler: &Path, package: &Path, args: &[&str]) -> Output {
    bounded_output(
        Command::new(compiler)
            .current_dir(package)
            .env("PATH", "/nonexistent")
            .args(args),
    )
}

fn install(package: &Path, manifest: &str, main: &str, modules: [(&str, &str); 2]) {
    for (coordinate, source) in modules {
        let directory = package.join("packages").join(coordinate).join("1.0.0");
        fs::create_dir_all(&directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            format!("package \"{coordinate}\" {{}}\n"),
        )
        .unwrap();
        fs::write(directory.join("module.truss"), source).unwrap();
    }
    fs::write(package.join("package.truss"), manifest).unwrap();
    fs::write(package.join("main.truss"), main).unwrap();
}

fn build_and_replay(compiler: &Path, package: &Path, image: &str) {
    succeed(run(compiler, package, &["lock"]));
    succeed(run(compiler, package, &["build"]));
    succeed(run(compiler, package, &["check", "--replay-only"]));
    succeed(bounded_output(&mut Command::new(
        package.join("build/aarch64-apple-darwin").join(image),
    )));
}

fn reject(compiler: &Path, package: &Path) {
    succeed(run(compiler, package, &["lock"]));
    assert_rejected(
        &run(compiler, package, &["check"]),
        &["source verification failed"],
    );
}

#[test]
fn radix_fold_checks_backward_writes_and_rejects_invalid_evidence() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("padded");
    install(
        &package,
        r#"package "checked-padded-decimal" {
    requires Decimal from "demo/padded" version "1.0.0"
    bind Decimal to provider "demo/inline-padded" version "1.0.0"
}
"#,
        include_str!("../fixtures/radix-fold/client.truss"),
        [("demo/padded", CONTRACT), ("demo/inline-padded", PROVIDER)],
    );
    let provider = package.join("packages/demo/inline-padded/1.0.0/module.truss");
    let steps = fixture.0.join("steps");
    let guarded = fixture.0.join("guarded");
    fs::create_dir(&steps).unwrap();
    fs::create_dir(&guarded).unwrap();
    fs::write(steps.join("package.truss"), "package \"fold-steps\" {}\n").unwrap();
    fs::write(
        guarded.join("package.truss"),
        "package \"fold-guarded\" {}\n",
    )
    .unwrap();
    for compiler in [c0, c1.as_path()] {
        fs::write(&provider, PROVIDER).unwrap();
        build_and_replay(compiler, &package, "checked-padded-decimal");
        fs::write(
            &provider,
            PROVIDER.replace(
                "UInt8(48 + digit)",
                "UInt8(if quotient == 0 and digit == 0 {49} else {48 + digit})",
            ),
        )
        .unwrap();
        reject(compiler, &package);

        fs::write(steps.join("main.truss"), STEPS).unwrap();
        build_and_replay(compiler, &steps, "fold-steps");
        for source in [
            STEPS.replace(
                "    digits[at] = 57\n",
                "    digits[at] = 57\n    if at + 1 < end { digits[at + 1] = 48 }\n",
            ),
            STEPS.replace(
                "end, end, initial, 10, 48, initial",
                "end, end, initial, 10, 48, to_natural(initial) + 1",
            ),
            STEPS.replace("requires end <= digits.len", "requires end > digits.len"),
            include_str!("../fixtures/radix-fold/same-rank.truss").into(),
            include_str!("../fixtures/radix-fold/non-digit.truss").into(),
        ] {
            fs::write(steps.join("main.truss"), source).unwrap();
            reject(compiler, &steps);
        }

        fs::write(guarded.join("main.truss"), GUARDED).unwrap();
        build_and_replay(compiler, &guarded, "fold-guarded");
        let (callee, caller) = GUARDED.split_at(GUARDED.find("function checked(").unwrap());
        fs::write(
            guarded.join("main.truss"),
            format!(
                "{callee}{}",
                caller.replace(
                    GUARANTEE,
                    "    ensures radix_fold(digits, 0, 1, 0, 10, 48, 9)"
                )
            ),
        )
        .unwrap();
        reject(compiler, &guarded);
    }

    fs::write(provider, PROVIDER).unwrap();
    succeed(run(c0, &package, &["lock"]));
    let evidence = fixture.0.join("caller.proof");
    let path = evidence.to_str().unwrap();
    succeed(run(c0, &package, &["prove-caller", "-o", path]));
    let receipt = fs::read(&evidence).unwrap();
    assert!(receipt.starts_with(b"TRUSCP\x02\0aarch64-apple-darwin"));
    let pin = truss::digest::sha256(&receipt).to_string();
    succeed(run(
        c0,
        &package,
        &[
            "check-caller",
            "--caller-evidence",
            path,
            "--caller-pin",
            &pin,
        ],
    ));
}

#[test]
fn radix_fold_preserves_old_receipts_and_named_models() {
    let fixture = Fixture::new();
    let package = fixture.0.join("legacy");
    install(
        &package,
        r#"package "legacy-named-model" {
    requires Legacy from "demo/legacy-fold" version "1.0.0"
    bind Legacy to provider "demo/inline-legacy-fold" version "1.0.0"
}
"#,
        include_str!("../fixtures/radix-fold/legacy-client.truss"),
        [
            (
                "demo/legacy-fold",
                include_str!("../fixtures/radix-fold/legacy-contract.truss"),
            ),
            (
                "demo/inline-legacy-fold",
                include_str!("../fixtures/radix-fold/legacy-provider.truss"),
            ),
        ],
    );
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    succeed(run(c0, &package, &["lock"]));
    let build = package.join("build/aarch64-apple-darwin");
    fs::create_dir_all(&build).unwrap();
    for (compiler, bytes, pin) in [
        (
            c0,
            &include_bytes!("../fixtures/radix-fold/legacy-c0.affine")[..],
            "54c414c1d2c7012feb9df6a5025f0bf747e193cb87b77fa9155b71451b5c6b94",
        ),
        (
            c1.as_path(),
            &include_bytes!("../fixtures/radix-fold/legacy-c1.affine")[..],
            "cb9f1223b1896f4ed9a5f1587aca73bbafe4fb29cdef7f3586e90eca1a063817",
        ),
    ] {
        assert_eq!(truss::digest::sha256(bytes).to_string(), pin);
        let cache = build.join(".proof-cache");
        fs::write(&cache, bytes).unwrap();
        succeed(run(compiler, &package, &["check", "--replay-only"]));
        assert_eq!(fs::read(cache).unwrap(), bytes);
    }

    let evidence = fixture.0.join("legacy.proof");
    let caller_pin = "5eb35f22a66ed29f76c97e598c841126162e4ffa5df29b1513c6f20538ed82f2";
    fs::write(
        &evidence,
        archived_proof(
            include_str!("../fixtures/radix-fold/legacy-caller.proof"),
            caller_pin,
        ),
    )
    .unwrap();
    succeed(run(
        c0,
        &package,
        &[
            "check-caller",
            "--caller-evidence",
            evidence.to_str().unwrap(),
            "--caller-pin",
            caller_pin,
        ],
    ));
}

#[test]
fn radix_fold_checks_forward_accumulation_and_rejects_stale_prefixes() {
    let fixture = Fixture::new();
    let source = include_str!("../fixtures/radix-fold/forward.truss");
    let package = &fixture.0;
    fs::write(
        package.join("package.truss"),
        "package \"fold-forward\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();

    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, source).unwrap();
        build_and_replay(compiler, package, "fold-forward");
        for changed in [
            source.replace("digits[end] = 55", "digits[end] = 54"),
            source
                .replace("digits[end] = 55", "digits[end] = 58")
                .replace("to_natural(prior) + 7", "to_natural(prior) + 10"),
            source.replace(
                "    digits[end] = 55",
                "    if start < end { digits[start] = 57 }\n    digits[end] = 55",
            ),
            source.replace("prior * 16 + UInt64", "prior * 15 + UInt64"),
        ] {
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            reject(compiler, package);
        }
    }
}

#[test]
fn radix_fold_checks_the_value_in_the_actual_decimal_parser() {
    const CONTRACT: &str = include_str!("../../../library/encoding/numbers/numbers.truss");
    const PROVIDER: &str =
        include_str!("../../../library/encoding/numbers/inline/inline_numbers.truss");
    let fixture = Fixture::new();
    let contract = CONTRACT.replacen(
        "NumberParsed(_) => input.len > 0,",
        "NumberParsed(value) => input.len > 0 and radix_fold(input, 0, input.len, 0, 10, 48, value),",
        1,
    );
    let provider = PROVIDER.replacen(
        "            invariant at <= input.len\n",
        "            invariant at <= input.len\n            invariant radix_fold(input, 0, at, 0, 10, 48, value)\n",
        1,
    );
    assert_ne!(contract, CONTRACT);
    assert_ne!(provider, PROVIDER);
    let package = fixture.0.join("parser");
    install(
        &package,
        r#"package "proved-decimal-parser" {
    requires Numbers from "demo/decimal-fold" version "1.0.0"
    bind Numbers to provider "demo/inline-decimal-fold" version "1.0.0"
}
"#,
        include_str!("../fixtures/radix-fold/parser-client.truss"),
        [
            ("demo/decimal-fold", &contract),
            ("demo/inline-decimal-fold", &provider),
        ],
    );
    let module = package.join("packages/demo/inline-decimal-fold/1.0.0/module.truss");
    let wrong_digit = provider.replace(
        "let next = UInt64(byte - '0')",
        "let next = if byte == '0' { 1 } else { UInt64(byte - '0') }",
    );
    assert_ne!(wrong_digit, provider);
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    for compiler in [c0, c1.as_path()] {
        fs::write(&module, &provider).unwrap();
        build_and_replay(compiler, &package, "proved-decimal-parser");
        fs::write(&module, &wrong_digit).unwrap();
        reject(compiler, &package);
    }
}

#[test]
fn radix_fold_checks_the_mixed_case_hexadecimal_parser() {
    const CONTRACT: &str = include_str!("../../../library/encoding/numbers/numbers.truss");
    const PROVIDER: &str =
        include_str!("../../../library/encoding/numbers/inline/inline_numbers.truss");
    let fixture = Fixture::new();
    let package = fixture.0.join("hex-parser");
    install(
        &package,
        r#"package "checked-mixed-hex" {
    requires Numbers from "demo/hex-fold" version "1.0.0"
    bind Numbers to provider "demo/inline-hex-fold" version "1.0.0"
}
"#,
        include_str!("../fixtures/radix-fold/hex-parser-client.truss"),
        [
            ("demo/hex-fold", CONTRACT),
            ("demo/inline-hex-fold", PROVIDER),
        ],
    );
    let module = package.join("packages/demo/inline-hex-fold/1.0.0/module.truss");
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    for compiler in [c0, c1.as_path()] {
        fs::write(&module, PROVIDER).unwrap();
        build_and_replay(compiler, &package, "checked-mixed-hex");
        for (before, after) in [
            (
                "UInt64(byte - 'a') + 10",
                "if byte == 'a' { 11 } else { UInt64(byte - 'a') + 10 }",
            ),
            ("byte >= '0' and byte <= '9'", "byte >= '0' and byte <= ':'"),
            ("value = value * 16 + next", "value = value * 15 + next"),
        ] {
            assert_eq!(PROVIDER.matches(before).count(), 1);
            fs::write(&module, PROVIDER.replace(before, after)).unwrap();
            succeed(run(compiler, &package, &["lock"]));
            assert_rejected(
                &run(compiler, &package, &["check"]),
                &["loop invariant is not preserved"],
            );
        }
    }
}

#[test]
fn radix_fold_replays_guarded_mixed_case_prefixes_and_rejects_a_wrong_radix() {
    let fixture = Fixture::new();
    let passed = fixture.0.join("guarded-hex-prefix");
    let failed = fixture.0.join("guarded-hex-wrong-radix");
    let source = include_str!("../fixtures/radix-fold/guarded-hex-prefix.truss");
    let manifest = r#"package "guarded-hex-prefix" {}"#;
    for (package, code) in [
        (&passed, source.to_owned()),
        (&failed, source.replace("length * 16", "length * 15")),
    ] {
        fs::create_dir_all(package).unwrap();
        fs::write(package.join("package.truss"), manifest).unwrap();
        fs::write(package.join("main.truss"), code).unwrap();
    }
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    for compiler in [c0, c1.as_path()] {
        build_and_replay(compiler, &passed, "guarded-hex-prefix");
        succeed(run(compiler, &failed, &["lock"]));
        assert_rejected(
            &run(compiler, &failed, &["check"]),
            &["loop invariant is not preserved"],
        );
    }
}

#[test]
fn radix_fold_equal_versioned_windows_determine_equal_values() {
    let fixture = Fixture::new();
    let package = fixture.0.join("fold-equality");
    let source = include_str!("../fixtures/radix-fold/equal-results.truss");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"fold-equality\" {}\n",
    )
    .unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    for compiler in [c0, c1.as_path()] {
        let main = package.join("main.truss");
        fs::write(&main, source).unwrap();
        build_and_replay(compiler, &package, "fold-equality");
        let shared = "requires radix_fold(data, 0, 8, 0, 256, 0, second)";
        for (before, after) in [
            (shared, "requires radix_fold(data, 0, 8, 1, 256, 0, second)"),
            (shared, "requires radix_fold(data, 0, 8, 0, 255, 0, second)"),
            (shared, "requires radix_fold(data, 0, 8, 0, 256, 1, second)"),
            (shared, "requires radix_fold(data, 0, 7, 0, 256, 0, second)"),
            (shared, "requires radix_fold(data, 1, 8, 0, 256, 0, second)"),
            (
                shared,
                "requires if first == 0 { radix_fold(data, 0, 8, 0, 256, 0, second) } else { true }",
            ),
            ("input[1] = 7", "input[0] = 7"),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&main, source.replace(before, after)).unwrap();
            reject(compiler, &package);
        }
    }
}

#[test]
fn both_compilers_verify_framed_radix_records_and_selected_prefixes() {
    const SOURCE: &str = include_str!("../fixtures/radix-fold/framed-records.truss");
    const NONCANONICAL: &str = include_str!("../fixtures/radix-fold/framed-noncanonical.truss");
    let fixture = Fixture::new();
    let package = fixture.0.join("decimal-record-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "decimal-record-prefix" {
    requires Numbers from "truss/encoding/numbers" version "1.0.0"
    bind Numbers to provider "truss/encoding/numbers/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let self_hosted = fixture.stage_one();
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        fs::write(&entry, SOURCE).unwrap();
        build_and_replay(compiler, &package, "decimal-record-prefix");
        let wrong_value = SOURCE
            .replace(
                "format_canonical_decimal(count,",
                "format_canonical_decimal(0,",
            )
            .replace(
                "48, count)\n            assert if written",
                "48, 0)\n            assert if written",
            );
        let wrong_separator = SOURCE
            .replace(
                "prefixes[start + 1 + written] = 9",
                "prefixes[start + 1 + written] = 8",
            )
            .replace(
                "prefixes[start + 1 + written] == 9",
                "prefixes[start + 1 + written] == 8",
            );
        let stale_digits = SOURCE.replacen(
            "        index = index + 1\n",
            "        if index > 0 { prefixes[1] = 48 }\n        index = index + 1\n",
            1,
        );
        let wrong_field = SOURCE.replacen(
            "0, 10, 48, rows[prepared].count)",
            "0, 10, 48, rows[prepared].other)",
            1,
        );
        let bad_witness = SOURCE.replace("else { true }), selected)", "else { true }), rows.len)");
        for (changed, codes) in [
            (wrong_value, &["proof.loop-invariant-back"] as &[_]),
            (wrong_separator, &["proof.loop-invariant-back"]),
            (stale_digits, &["proof.loop-invariant-back"]),
            (wrong_field, &["proof.postcondition", "proof.unestablished"]),
            (bad_witness, &["proof.assertion"]),
        ] {
            assert_ne!(changed, SOURCE);
            fs::write(&entry, changed).unwrap();
            assert!(
                !run(compiler, &package, &["check", "--replay-only"])
                    .status
                    .success()
            );
            assert_rejected(
                &run(compiler, &package, &["check", "--diagnostic-format=json"]),
                codes,
            );
        }
        let start = NONCANONICAL.find("    ensures ").unwrap();
        let end = NONCANONICAL.find("    terminates\n").unwrap();
        let ordinary = format!(
            "{SOURCE}\n{}{}",
            &NONCANONICAL[..start],
            &NONCANONICAL[end..]
        );
        fs::write(&entry, ordinary).unwrap();
        succeed(run(compiler, &package, &["check"]));
        fs::write(&entry, format!("{SOURCE}\n{NONCANONICAL}")).unwrap();
        assert!(
            !run(compiler, &package, &["check", "--replay-only"])
                .status
                .success()
        );
        assert_rejected(
            &run(compiler, &package, &["check", "--diagnostic-format=json"]),
            &["proof.postcondition", "proof.unestablished"],
        );
    }
}

#[test]
fn both_compilers_transport_fixed_radix_windows() {
    const SOURCE: &str = include_str!("../../../library/crypto/sha256/tests/chain-codec.truss");
    let fixture = Fixture::new();
    let package = fixture.0.join("chain-roundtrip");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "chain-roundtrip" {
    requires ByteOrder from "truss/encoding/byte-order" version "1.0.0"
    bind ByteOrder to provider "truss/encoding/byte-order/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let main = package.join("main.truss");
    let self_hosted = fixture.stage_one();
    let bytes = "requires same_bytes(left, COUNT_BYTES, right, COUNT_BYTES, DIGEST_BYTES)";
    let store = "    store_chain(left_bytes, COUNT_BYTES, &left_words)";
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        fs::write(&main, SOURCE).unwrap();
        build_and_replay(compiler, &package, "chain-roundtrip");
        for changed in [
            SOURCE.replacen(
                bytes,
                "requires same_bytes(left, COUNT_BYTES, right, COUNT_BYTES, DIGEST_BYTES - 1)",
                1,
            ),
            SOURCE.replace(store, &format!("    left_words[0] = 99\n{store}")),
            SOURCE
                .replace(
                    "right_bytes.len >= PENDING",
                    "right_bytes.len >= PENDING + 1",
                )
                .replace(
                    "store_chain(right_bytes, COUNT_BYTES,",
                    "store_chain(right_bytes, COUNT_BYTES + 1,",
                ),
        ] {
            assert_ne!(changed, SOURCE);
            fs::write(&main, changed).unwrap();
            assert!(
                !run(compiler, &package, &["check", "--replay-only"])
                    .status
                    .success()
            );
            assert_rejected(
                &run(compiler, &package, &["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
    }
}

#[test]
fn both_compilers_replay_paired_radix_windows() {
    const CLIENT: &str = include_str!("../fixtures/radix-fold/paired-client.truss");
    const PAIR: &str = include_str!("../fixtures/radix-fold/paired-provider.truss");
    const WRONG: &str = "(high - 55296) * 1024 + low - 56320";
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c2 = fixture.stage_one();
    let package = fixture.0.join("radix-fold-pair");
    install(
        &package,
        r#"package "radix-fold-pair" {
    requires Pair from "test/pair" version "1.0.0"
    bind Pair to provider "test/inline-pair" version "1.0.0"
}
"#,
        CLIENT,
        [
            (
                "test/pair",
                include_str!("../fixtures/radix-fold/paired-contract.truss"),
            ),
            ("test/inline-pair", PAIR),
        ],
    );
    let provider = package.join("packages/test/inline-pair/1.0.0/module.truss");
    let entry = package.join("main.truss");
    for compiler in [c0, c2.as_path()] {
        fs::write(&provider, PAIR).unwrap();
        fs::write(&entry, CLIENT).unwrap();
        build_and_replay(compiler, &package, "radix-fold-pair");
        let locked = fs::read(package.join("package.lock")).unwrap();
        assert_eq!(PAIR.matches(WRONG).count(), 1);
        fs::write(&provider, PAIR.replace(WRONG, &format!("{WRONG} + 1"))).unwrap();
        succeed(run(compiler, &package, &["lock"]));
        assert_rejected(
            &run(compiler, &package, &["check", "--diagnostic-format=json"]),
            &["proof.postcondition", "proof.unestablished"],
        );
        assert_rejected(
            &run(
                compiler,
                &package,
                &["check", "--replay-only", "--diagnostic-format=json"],
            ),
            &["proof.stale-evidence", "proof.unestablished"],
        );
        fs::write(&provider, PAIR).unwrap();
        fs::write(package.join("package.lock"), locked).unwrap();
        let changed_window = include_str!("../fixtures/radix-fold/paired-changed-window.truss");
        for index in ["first", "second"] {
            fs::write(
                &entry,
                format!("{CLIENT}{}", changed_window.replace("changed_index", index)),
            )
            .unwrap();
            assert_rejected(
                &run(compiler, &package, &["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
        }
        let direct = "ensures radix_fold_pair(bytes, first, second, 4, 16, ascii_hex, 1024, 55296, 56320, result)";
        let snapshot = "ensures old(radix_fold_pair(bytes, first, second, 4, 16, ascii_hex, 1024, 55296, 56320, target))";
        assert_eq!(CLIENT.matches(direct).count(), 1);
        fs::write(&entry, CLIENT.replace(direct, snapshot)).unwrap();
        assert_rejected(
            &run(compiler, &package, &["check", "--diagnostic-format=json"]),
            &["source.elaboration", "source.11"],
        );
        fs::write(&entry, CLIENT).unwrap();
        succeed(run(compiler, &package, &["check", "--replay-only"]));
    }
}

#[test]
fn both_compilers_reject_packed_window_equality_after_a_partial_frame() {
    const SOURCE: &str = include_str!("../fixtures/radix-fold/base64-partial-frame.truss");
    const END: &str = "    }\n}\n\nfunction main";
    const WRONG: &str = "        assert same_bytes(after, 0, before, 0, 4)\n";
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("package.truss"),
        "package \"base64-partial-frame\" {}\n",
    )
    .unwrap();
    let entry = fixture.0.join("main.truss");
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c2 = fixture.stage_one();
    assert_eq!(SOURCE.matches(END).count(), 1);
    let wrong = SOURCE.replace(END, &format!("{WRONG}{END}"));
    fs::write(&entry, SOURCE).unwrap();
    succeed(run(c0, &fixture.0, &["lock", "--offline"]));
    for compiler in [c0, c2.as_path()] {
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(compiler, &fixture.0, &["check"]));
        fs::write(&entry, &wrong).unwrap();
        assert_rejected(
            &run(compiler, &fixture.0, &["check", "--diagnostic-format=json"]),
            &["proof.assertion"],
        );
    }
}

#[test]
fn base64_quartet_rejects_fresh_wrong_alphabet_packing_and_padding_evidence() {
    let fixture = Fixture::new();
    let package = fresh_provider(&fixture, "encoding/base64/inline");
    let source = package.join("inline_base64.truss");
    let proof = package.join("package.proof");
    let actual = fs::read_to_string(&source).unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c2 = fixture.stage_one();
    let mutations = [
        (
            &["read_full_digit", "read_admitted_digit"][..],
            &[
                (
                    "if byte == '+' { return 62 }",
                    "if byte == '+' { return 63 }",
                ),
                (
                    "if byte == '+' { result == to_natural(byte) + 19 }",
                    "if byte == '+' { result == to_natural(byte) + 20 }",
                ),
            ][..],
        ),
        (
            &["decode_sextets"][..],
            &[(
                "output[2] = UInt8(64 * third_low + fourth)",
                "output[2] = 0",
            )][..],
        ),
        (
            &["finish_double_padding"][..],
            &[("        if packed != 16 * decoded { return false }\n", "")][..],
        ),
        (
            &["finish_single_padding"][..],
            &[("        if packed != 4 * decoded { return false }\n", "")][..],
        ),
        (
            &["write_admitted_prefix"][..],
            &[(
                "            write_admitted_quartet(input, prefix_end, 4 * at, &mutable output[3 * at..3 * at + 3]);",
                "            write_admitted_quartet(input, prefix_end, 4 * at, &mutable output[3 * at..3 * at + 3]);\n            output[3 * at + 2] = 0",
            )][..],
        ),
        (
            &["write_admitted_prefix"][..],
            &[(
                "            write_admitted_quartet(input, prefix_end, 4 * at, &mutable output[3 * at..3 * at + 3]);",
                "            write_admitted_quartet(input, prefix_end, 4 * at, &mutable output[3 * at..3 * at + 3]);\n            if at > 0 { output[3 * at - 1] = 0 }",
            )][..],
        ),
        (
            &["write_admitted_prefix"][..],
            &[(
                "write_admitted_quartet(input, prefix_end, 4 * at,",
                "write_admitted_quartet(input, prefix_end, 0,",
            )][..],
        ),
        (
            &["valid_prefix"][..],
            &[(
                "or byte == '+' or byte == '/') == false { return at }",
                "or byte == '+' or byte == '/' or byte == '=') == false { return at }",
            )][..],
        ),
        (
            &["read_admitted_digit"][..],
            &[(
                "alphabet_byte(snapshot(input), i), index) }",
                "alphabet_byte(snapshot(input), i), prefix_end) }",
            )][..],
        ),
    ];
    for compiler in [c0, c2.as_path()] {
        fs::write(&source, &actual).unwrap();
        if proof.is_file() {
            fs::remove_file(&proof).unwrap();
        }
        succeed(run(c0, &package, &["lock", "--offline"]));
        succeed(run(compiler, &package, &["proof", "update"]));
        for checker in [c0, c2.as_path()] {
            succeed(run(checker, &package, &["proof", "check"]));
        }
        for (operations, edits) in mutations {
            let mut changed = actual.clone();
            for &(before, after) in edits {
                assert_eq!(changed.matches(before).count(), 1);
                changed = changed.replace(before, after);
            }
            fs::write(&source, changed).unwrap();
            if proof.is_file() {
                fs::remove_file(&proof).unwrap();
            }
            succeed(run(c0, &package, &["lock", "--offline"]));
            let rejected = run(compiler, &package, &["proof", "update"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(!rejected.status.success(), "{edits:?} unexpectedly passed");
            assert!(
                operations
                    .iter()
                    .any(|operation| diagnostic.contains(operation)),
                "expected {operations:?} to reject {edits:?}: {diagnostic}"
            );
        }
    }
}

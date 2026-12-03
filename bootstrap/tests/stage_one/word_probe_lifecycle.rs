use super::*;

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "checks the current WordCounts hash provider and its proof mutations"
)]
fn both_compilers_check_the_linked_word_hash_index_lifecycle() {
    let fixture = Fixture::new();
    let package = fixture.0.join("word-counts-hash-lifecycle");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "word-counts-hash-lifecycle" {
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/hash" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        package.join("observation.truss"),
        include_str!("../../../library/collections/word-counts/tests/heap/observation.truss"),
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        "function main() -> UInt8 effects { host_io } { run_compositional_observation(true) }\n",
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let provider_path =
        package.join("packages/truss/collections/word-counts/hash/1.0.0/hash_word_counts.truss");
    let author = fresh_provider(&fixture, "collections/word-counts/hash");
    let authored = author.join("hash_word_counts.truss");
    let source = fs::read_to_string(&provider_path).unwrap();
    let invoke = |compiler: &Path, root: &Path, args: &[&str]| {
        bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(root)
                .args(args),
            std::time::Duration::from_secs(300),
        )
    };
    let stage = |body: &str| {
        fs::write(&provider_path, body).unwrap();
        succeed(invoke(bootstrap, &package, &["lock", "--offline"]));
    };
    let mutations = [
        (
            "if saved == 0 {\n                proof { assert bucket_vacant",
            "if saved == 0 or seen == 0 {\n                proof { assert bucket_vacant",
            "locate_compositional_outcome",
        ),
        (
            "let slot = if seen < tail { home + seen } else { seen - tail }",
            "let slot = if seen < tail { home + seen } else { 0 }",
            "locate_compositional_outcome",
        ),
        (
            "apply stopped_excludes_key(snapshot(rows), snapshot(bytes), snapshot(buckets), snapshot(key), home, seen)",
            "apply stopped_excludes_key(snapshot(rows), snapshot(bytes), snapshot(buckets), snapshot(key), home, to_natural(seen) + 1)",
            "locate_compositional",
        ),
        (
            "let hash = fingerprint(key)\n        locate_compositional(rows, bytes, buckets, key, hash)",
            "let hash = fingerprint(key)\n        locate_compositional(rows, bytes, buckets, key, bitwise_xor(hash, 1))",
            "find_exact",
        ),
        (
            "let marker = i + 1\n        let at = found.at",
            "let marker = i\n        let at = found.at",
            "publish_indexed_row",
        ),
        (
            "buckets[at] = marker\n        proof {",
            "buckets[at] = marker\n        if at > 0 { buckets[at - 1] = 0 }\n        proof {",
            "publish_vacancy",
        ),
        (
            "buckets[at] = marker\n        proof {",
            "buckets[at] = marker\n        if at + 1 < buckets.len { buckets[at + 1] = 0 }\n        proof {",
            "publish_vacancy",
        ),
        (
            "rows[index] = CountEntry { offset: entry.offset, length: entry.length, count: entry.count + 1 }",
            "rows[index] = CountEntry { offset: 0, length: entry.length, count: entry.count + 1 }",
            "increment_row",
        ),
    ];
    for (anchor, _, _) in mutations {
        assert_eq!(
            source.matches(anchor).count(),
            1,
            "mutation anchor {anchor}"
        );
    }
    for compiler in [bootstrap, stage_one.as_path()] {
        stage(&source);
        succeed(invoke(
            compiler,
            &package,
            &["build", "--offline", "--locked"],
        ));
        let replay = || {
            invoke(
                compiler,
                &package,
                &["check", "--offline", "--locked", "--replay-only"],
            )
        };
        succeed(replay());
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/word-counts-hash-lifecycle"),
        )));
        // The application build replays imported models from their receipts.
        // The closure audit checks their source with the probe rules disabled.
        let audit_source = |function: &str| {
            invoke(
                compiler,
                &package,
                &["verify-core", "--function", function, "--no-probe-rules"],
            )
        };
        for function in ["WordCounts.find_exact", "WordCounts.publish_indexed_row"] {
            succeed(audit_source(function));
        }
        let check_source = || {
            invoke(
                compiler,
                &author,
                &["check", "--offline", "--locked", "--diagnostic-format=json"],
            )
        };
        fs::write(&authored, &source).unwrap();
        succeed(check_source());
        for (anchor, replacement, function) in mutations {
            let changed = source.replacen(anchor, replacement, 1);
            stage(&changed);
            assert!(
                !replay().status.success(),
                "{} replayed stale evidence for {function}",
                compiler.display()
            );
            if function == "find_exact" {
                // The source closure checks the changed fingerprint argument at the call.
                let rejected = audit_source("WordCounts.find_exact");
                let diagnostic = String::from_utf8_lossy(&rejected.stderr);
                let bootstrap_precondition = diagnostic.contains(
                    "find_exact: precondition of locate_compositional is not established",
                );
                let self_hosted_precondition = diagnostic
                    .contains("call precondition is not established")
                    && diagnostic.contains("hash == key_fingerprint(snapshot(key), key.len)");
                assert!(
                    !rejected.status.success()
                        && (bootstrap_precondition || self_hosted_precondition),
                    "{} did not reject the wrong fingerprint argument: {diagnostic}",
                    compiler.display()
                );
                continue;
            }
            fs::write(&authored, &changed).unwrap();
            let rejected = check_source();
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            let in_changed_function = diagnostic
                .split_once("\"file\":\"hash_word_counts.truss\"")
                .and_then(|(_, location)| location.split_once("\"line\":"))
                .and_then(|(_, line)| line.split(',').next())
                .and_then(|line| line.parse::<usize>().ok())
                .and_then(|line| {
                    changed
                        .lines()
                        .take(line)
                        .filter_map(|line| {
                            line.strip_prefix("    private function ")
                                .or_else(|| line.strip_prefix("    function "))
                        })
                        .last()
                })
                .is_some_and(|declaration| {
                    declaration.split_once('(').map(|(name, _)| name) == Some(function)
                });
            assert!(
                !rejected.status.success()
                    && (diagnostic.contains("\"code\":\"proof.")
                        || diagnostic.contains("\"code\":\"source.209\""))
                    && !diagnostic.contains("\"code\":\"proof.budget\"")
                    && !diagnostic.contains("\"code\":\"proof.invalid-evidence\"")
                    && (diagnostic.contains(function) || in_changed_function),
                "{} did not reject the changed proof for {function}: {diagnostic}",
                compiler.display()
            );
        }
    }
}

#[test]
fn both_compilers_lower_legacy_row_rejections() {
    check_legacy_proof(
        "legacy-row-rejection",
        include_str!("../fixtures/compositional-word-counts/legacy-row-rejection.truss"),
        &[(
            "word_key_reject_at(rows, bytes, query, 0, 1)",
            "word_key_reject_at(rows, bytes, query, 0, 0)",
        )],
        &[],
    );
}

#[test]
fn both_compilers_lower_legacy_word_uniqueness() {
    check_legacy_proof(
        "legacy-word-uniqueness",
        include_str!("../fixtures/compositional-word-counts/legacy-word-uniqueness.truss"),
        &[
            (
                "    requires unique_word_keys(rows, bytes)\n    requires first < rows.len",
                "    requires first < rows.len",
            ),
            (
                "Entry { offset: selected.offset, length: selected.length, count: 0 }",
                "Entry { offset: 0, length: selected.length, count: 0 }",
            ),
            (
                "    requires same_bytes(bytes, rows[0].offset, key, 0, key.len)\n",
                "",
            ),
            (
                "    requires unique_word_keys(input, bytes) and word_key_absent(input, bytes, key)",
                "    requires unique_word_keys(input, bytes)",
            ),
            (
                "initialize_next(rows, Entry { offset: offset, length: key.len, count: 1 })",
                "initialize_next(rows, Entry { offset: 0, length: key.len, count: 1 })",
            ),
        ],
        &["append_first", "append_next_key", "refresh"],
    );
}

#[test]
fn both_compilers_lower_legacy_vacancy() {
    check_legacy_proof(
        "legacy-vacancy",
        include_str!("../fixtures/compositional-word-counts/legacy-vacancy.truss"),
        &[
            (
                "probe_vacancy_at(buckets, hash, home, position)",
                "probe_vacancy_at(buckets, hash, to_natural(home) + 1, position)",
            ),
            (
                "probe_vacancy_at(buckets, hash, home, 0)",
                "probe_vacancy_at(buckets, hash, home, 1)",
            ),
        ],
        &[],
    );
}

#[test]
fn both_compilers_preserve_the_legacy_empty_index_contract() {
    check_legacy_proof(
        "legacy-empty-index",
        include_str!("../fixtures/compositional-word-counts/legacy-empty-index.truss"),
        &[
            (
                "probe_index_or_empty(rows, arena, ring, 1)",
                "probe_index(rows, arena, ring, 1)",
            ),
            (
                "probe_index_or_empty(rows, arena, ring, 1)",
                "probe_index_or_empty(rows, arena, ring, 2)",
            ),
        ],
        &[],
    );
}

fn check_legacy_proof(name: &str, accepted: &str, rejections: &[(&str, &str)], audited: &[&str]) {
    let fixture = Fixture::new();
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        format!("package \"{name}\" {{}}"),
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, accepted).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let self_hosted = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &self_hosted] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, accepted).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        for function in audited {
            let audit = succeed(run(&[
                "verify-core",
                "--function",
                function,
                "--no-probe-rules",
                "--replay-only",
            ]));
            assert!(String::from_utf8_lossy(&audit).contains(&format!("rules for {function}")));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin").join(name),
        )));
        for &(old, new) in rejections {
            assert_eq!(accepted.matches(old).count(), 1, "mutation anchor {old}");
            fs::write(&entry, accepted.replace(old, new)).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["\"code\":\"proof.assertion\""],
            );
        }
    }
}

#[test]
fn both_compilers_reuse_word_key_absence_with_both_bindings() {
    check_word_count_case("exact-lookup", "queries.truss", &[]);
}

#[test]
fn both_compilers_check_exact_bounded_word_observation() {
    check_word_count_case(
        "exact-bounded",
        "observation.truss",
        &[
            (
                include_str!("../fixtures/compositional-word-counts/invalid-span.truss"),
                "reject_invalid_span",
                "assert W.rows_unique",
            ),
            (
                include_str!("../fixtures/compositional-word-counts/duplicate-spelling.truss"),
                "reject_duplicate_spelling",
                "assert W.rows_unique",
            ),
        ],
    );
}

#[test]
#[cfg_attr(
    not(feature = "extended-tests"),
    ignore = "long proof fixture; enable extended-tests to run"
)]
fn both_compilers_check_selected_word_key_counts() {
    check_word_count_case("selected-key", "selected-key.truss", &[]);
}

#[test]
fn both_compilers_reject_stale_selected_word_key_facts() {
    let fixture = Fixture::new();
    let lane = fixture.0.join("selected-key-rejections");
    fs::create_dir(&lane).unwrap();
    let inputs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/collections/word-counts/tests/selected-key");
    for name in ["package.truss", "package.lock"] {
        fs::copy(inputs.join(name), lane.join(name)).unwrap();
    }
    compiler_package::copy_dependencies(&lane);
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let check = |compiler: &Path, args: &[&str]| {
        bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&lane)
                .args(args)
                .arg("--diagnostic-format=json"),
            std::time::Duration::from_secs(120),
        )
    };
    for (source, function, goal) in [
        (
            include_str!("../fixtures/compositional-word-counts/unadmitted-key-span.truss"),
            "reject_unadmitted_growth",
            "W.key_absent(snapshot(rows), snapshot(updated)",
        ),
        (
            include_str!("../fixtures/compositional-word-counts/changed-query-arena.truss"),
            "reject_changed_arena",
            "W.key_absent(snapshot(rows), snapshot(changed)",
        ),
        (
            include_str!("../fixtures/compositional-word-counts/changed-query-row.truss"),
            "reject_changed_spelling",
            "W.key_absent(snapshot(rows), snapshot(arena)",
        ),
        (
            include_str!("../fixtures/compositional-word-counts/unrelated-query-witness.truss"),
            "reject_unrelated_witness",
            "W.key_matches(snapshot(rows), snapshot(arena)",
        ),
    ] {
        fs::write(lane.join("main.truss"), source).unwrap();
        assert_word_count_rejection(bootstrap, check(bootstrap, &["check"]), function, goal);
        assert_word_count_rejection(
            &stage_one,
            check(
                &stage_one,
                &["verify-core", "--no-probe-rules", "--function", function],
            ),
            function,
            goal,
        );
    }
}

fn check_word_count_case(case: &str, shared: &str, negative_callers: &[(&str, &str, &str)]) {
    let fixture = Fixture::new();
    let suite = fixture.0.join(case);
    let linear = suite.join("tests").join(case);
    let hash = linear.join("hash");
    fs::create_dir_all(&hash).unwrap();
    let cases = include_str!("../../../library/collections/word-counts/package.tests")
        .lines()
        .filter(|line| {
            line.strip_prefix(case)
                .is_some_and(|rest| rest.starts_with('-'))
        })
        .collect::<Vec<_>>();
    let (bindings, remainder) = cases.as_chunks::<2>();
    assert_eq!(bindings.len(), 2);
    assert!(remainder.is_empty());
    fs::write(
        suite.join("package.tests"),
        format!("{}\n", cases.join("\n")),
    )
    .unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/collections/word-counts/tests")
        .join(case);
    fs::copy(source.join(shared), linear.join(shared)).unwrap();
    for (package, source) in [(&linear, source.clone()), (&hash, source.join("hash"))] {
        for name in ["main.truss", "package.truss", "package.lock"] {
            fs::copy(source.join(name), package.join(name)).unwrap();
        }
        compiler_package::copy_dependencies(package);
    }
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    // Each invocation proves and then strictly replays a whole provider binding.
    let native_timeout = std::time::Duration::from_secs(1200);
    for compiler in [bootstrap, stage_one.as_path()] {
        for [run, replay] in bindings {
            let run = run.split_whitespace().next().unwrap();
            let replay = replay.split_whitespace().next().unwrap();
            assert_eq!(replay.strip_suffix("-replay"), Some(run));
            succeed(bounded_output_for(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&suite)
                    .args(["test", "--case", run, "--case", replay]),
                native_timeout,
            ));
        }
    }
    // Materialize the shared source under both locks for the separate caller
    // evidence interface. The native test above exercised the source overlay.
    fs::copy(linear.join(shared), hash.join(shared)).unwrap();
    let evidence = suite.join("exact-lookup.proof");
    let issued = succeed(bounded_output(
        Command::new(bootstrap)
            .env("PATH", "/nonexistent")
            .current_dir(&linear)
            .args(["prove-caller", "-o"])
            .arg(&evidence),
    ));
    let identity = |report: &[u8], label: &str| {
        let text = std::str::from_utf8(report).unwrap();
        let (key, digest) = text
            .lines()
            .filter_map(|line| line.split_once(' '))
            .find(|(key, _)| *key == label)
            .unwrap();
        assert_eq!(key, label);
        assert_eq!(digest.len(), 64);
        assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
        digest.to_owned()
    };
    let pin = identity(&issued, "caller-sha256");
    let replay = |package: &Path| {
        succeed(bounded_output(
            Command::new(bootstrap)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(["check-caller", "--caller-evidence"])
                .arg(&evidence)
                .args(["--caller-pin", &pin]),
        ))
    };
    let linear_report = replay(&linear);
    let hash_report = replay(&hash);
    for report in [&linear_report, &hash_report] {
        assert_eq!(identity(report, "caller-sha256"), pin);
    }
    for label in ["source-sha256", "contract-sha256"] {
        assert_eq!(
            identity(&linear_report, label),
            identity(&hash_report, label)
        );
    }
    assert_ne!(
        identity(&linear_report, "lock-sha256"),
        identity(&hash_report, "lock-sha256")
    );
    if !negative_callers.is_empty() {
        fs::remove_file(linear.join(shared)).unwrap();
    }
    for &(source, function, goal) in negative_callers {
        fs::write(linear.join("main.truss"), source).unwrap();
        for compiler in [bootstrap, stage_one.as_path()] {
            let rejected = bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&linear)
                    .args(["check", "--diagnostic-format=json"]),
            );
            assert_word_count_rejection(compiler, rejected, function, goal);
        }
    }
}

fn assert_word_count_rejection(compiler: &Path, output: Output, function: &str, goal: &str) {
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success()
            && diagnostic.contains("proof.assertion")
            && (diagnostic.contains(function) || diagnostic.contains(goal)),
        "{} did not reject {function}: {diagnostic}",
        compiler.display()
    );
}

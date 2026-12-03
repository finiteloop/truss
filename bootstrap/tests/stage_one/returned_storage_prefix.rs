use super::*;
use truss::digest::sha256;

const CONTRACT: &str = include_str!("../fixtures/returned-storage-prefix/contract.truss");
const PROVIDER: &str = include_str!("../fixtures/returned-storage-prefix/provider.truss");
const APPLICATION: &str = include_str!("../fixtures/returned-storage-prefix/main.truss");

fn release(root: &Path, name: &str, source: &str) -> PathBuf {
    let directory = root.join("packages/local").join(name).join("1.0.0");
    fs::create_dir_all(&directory).unwrap();
    fs::write(
        directory.join("package.truss"),
        format!("package \"local/{name}\" {{}}\n"),
    )
    .unwrap();
    let module = directory.join("module.truss");
    fs::write(&module, source).unwrap();
    module
}

fn select_provider(package: &Path, name: &str) {
    fs::write(
        package.join("package.truss"),
        format!(
            r#"package "returned-prefix" {{
    requires CertifiedSlots from "local/certified-slots" version "1.0.0"
    bind CertifiedSlots to provider "local/{name}" version "1.0.0"
}}
"#
        ),
    )
    .unwrap();
}

fn replace_once(before: &str, needle: &str, replacement: &str) -> String {
    assert_eq!(before.matches(needle).count(), 1, "{needle}");
    before.replacen(needle, replacement, 1)
}

#[test]
fn both_compilers_export_returned_storage_prefixes_and_replay_checked_moves() {
    let fixture = Fixture::new();
    let package = fixture.0.join("returned-prefix");
    fs::create_dir(&package).unwrap();
    let caller_source = package.join("main.truss");
    fs::write(&caller_source, APPLICATION).unwrap();
    let declaration = release(&package, "certified-slots", CONTRACT);
    let provider = release(&package, "checked-slots", PROVIDER);
    let alternate = replace_once(
        PROVIDER,
        "    function build(count:",
        r#"    private function other_key(excluded: UInt64) -> UInt64
        ensures result != excluded
        terminates
    {
        if excluded != 0 { 0 } else { 1 }
    }

    function build(count:"#,
    );
    let alternate = replace_once(
        &alternate,
        "let key = if excluded == 0 { 1 } else { 0 }",
        "let key = other_key(excluded)",
    );
    release(&package, "alternate-slots", &alternate);
    select_provider(&package, "checked-slots");
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [c0, stage_one.as_path()];
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let exercise = |compiler: &Path| {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/returned-prefix"),
        )));
    };
    for compiler in compilers {
        exercise(compiler);
    }
    let proof = fixture.0.join("returned-prefix.caller");
    succeed(provider_cli(
        &package,
        "prove-caller",
        &["-o".as_ref(), proof.as_os_str()],
    ));
    let bytes = fs::read(&proof).unwrap();
    assert!(bytes.starts_with(b"TRUSCP\x02\0"));
    let pin = sha256(&bytes).to_string();
    select_provider(&package, "alternate-slots");
    for compiler in compilers {
        exercise(compiler);
        let report = succeed(provider_cli(
            &package,
            "check-caller",
            &[
                "--caller-evidence".as_ref(),
                proof.as_os_str(),
                "--caller-pin".as_ref(),
                pin.as_ref(),
            ],
        ));
        assert!(String::from_utf8_lossy(&report).contains(&format!("caller-sha256 {pin}")));
    }
    assert_eq!(fs::read(&proof).unwrap(), bytes);
    select_provider(&package, "checked-slots");

    for changed in [
        replace_once(
            PROVIDER,
            "Certified { audit: audit, rows: rows }",
            "Certified { audit: rows, rows: audit }",
        ),
        replace_once(PROVIDER, "if uniform(&input, value)", "if true"),
    ] {
        fs::write(&provider, changed).unwrap();
        succeed(run(c0, &["lock"]));
        for compiler in compilers {
            assert_rejected(&run(compiler, &["check"]), &["source verification"]);
            assert_proof_rejected(
                &run(compiler, &["check", "--replay-only"]),
                "source verification",
                true,
            );
        }
    }
    fs::write(&provider, PROVIDER).unwrap();

    for changed in [
        replace_once(
            APPLICATION,
            "rows[prior].key != excluded, position)",
            "rows[prior].key != excluded, rows.len)",
        ),
        replace_once(
            APPLICATION,
            "let observed = read_without_scan(&rows, excluded, 1)",
            "rows[1] = C.Row { key: excluded, value: 37 }; let observed = read_without_scan(&rows, excluded, 1)",
        ),
        replace_once(
            APPLICATION,
            "let observed = read_without_scan(&rows, excluded, 1)",
            "if audit.len < 3 { release_storage(rows); release_storage(audit); return 0 }; let observed = read_without_scan(&audit, excluded, 1)",
        ),
        replace_once(
            APPLICATION,
            "Error(original) => { release_storage(original); 0 },",
            r#"Error(original) => {
                if original.len < 3 { release_storage(original); return 0 }
                let observed = word_at(&original, value, 1)
                release_storage(original)
                observed
            },"#,
        ),
    ] {
        fs::write(&caller_source, changed).unwrap();
        succeed(run(c0, &["lock"]));
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &["check"]),
                &[
                    "source verification",
                    "call precondition is not established",
                ],
            );
        }
    }

    fs::write(&caller_source, APPLICATION).unwrap();
    let excessive = replace_once(
        CONTRACT,
        "forall(prior, table.rows.len, table.rows[prior].key != excluded)",
        "forall(prior, to_natural(table.rows.len) + 1, table.rows[prior].key != excluded)",
    );
    fs::write(&declaration, excessive).unwrap();
    succeed(run(c0, &["lock"]));
    for compiler in compilers {
        assert_rejected(&run(compiler, &["check"]), &["source verification"]);
    }

    let invalid_old: [(String, &[&str]); 2] = [
        (
            replace_once(
                CONTRACT,
                "table.rows[prior].key != excluded",
                "old(table.rows[prior].key) != excluded",
            ),
            // The result binding has no function-entry name.
            &[
                "unknown name table",
                "old sequence universals require",
                "malformed or unsupported proof expression",
            ],
        ),
        (
            replace_once(
                CONTRACT,
                "requires forall(prior, ready.len, ready[prior] == value)",
                "requires forall(prior, ready.len, old(ready)[prior] == value)",
            ),
            &[
                "old sequence universals require",
                "proof indexing requires a named sequence",
                "malformed or unsupported proof expression",
            ],
        ),
    ];
    for (changed, diagnostics) in invalid_old {
        fs::write(&declaration, changed).unwrap();
        for compiler in compilers {
            succeed(run(compiler, &["lock"]));
            assert_rejected(&run(compiler, &["check"]), diagnostics);
        }
    }
}

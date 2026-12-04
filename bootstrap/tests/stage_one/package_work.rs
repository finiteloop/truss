use super::*;
use std::os::unix::fs::MetadataExt;
use truss::digest::sha256;

const PROVIDER_PATH: &str = "packages/example/inline-step/1.0.0/inline_step.truss";

fn package(root: &Path, name: &str, body: &str, guarantee: &str) -> PathBuf {
    let package = root.join(name);
    let contract = package.join("packages/example/step/1.0.0");
    let provider = package.join(PROVIDER_PATH).parent().unwrap().to_owned();
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "package-fixture" {
    requires Step from "example/step" version "1.0.0"
    bind Step to provider "example/inline-step" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        "// A file fence follows the helper.\nfunction input() -> UInt8 ensures result == 7 { 7 }\n",
    )
    .unwrap();
    fs::write(
        package.join("run.truss"),
        "// UTF-8 résumé 🦀\nfunction main() -> UInt8 imports S = Step { S.advance(input()) }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/step\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("step.truss"),
        format!("contract Step {{ function advance(value: UInt8) -> UInt8\n    requires value < 255\n    ensures {guarantee}\n    terminates\n}}\n"),
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"example/inline-step\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join(PROVIDER_PATH),
        format!("implementation Inline of Step {{ function advance(value: UInt8) -> UInt8 {{ {body} }} }}\n"),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    package
}

#[test]
fn both_compilers_batch_check_and_build_linux_packages() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compiler = fixture.stage_one();
    for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        let target_root = fixture.0.join(target);
        let packages = [target_root.join("first"), target_root.join("second")];
        for package in &packages {
            fs::create_dir_all(package).unwrap();
            fs::write(
                package.join("package.truss"),
                "package \"batch-example\" {}\n",
            )
            .unwrap();
            fs::write(
                package.join("main.truss"),
                "function next(value: UInt8) -> UInt8 requires value < 255 ensures result > value terminates { value + 1 }\nfunction main() -> UInt8 { next(41) }\n",
            )
            .unwrap();
            succeed(bounded_output(
                Command::new(bootstrap)
                    .env("PATH", "/nonexistent")
                    .args(["lock", "--offline", "--target", target])
                    .arg(package),
            ));
        }
        for stage in [bootstrap, &compiler] {
            let batch = |action, flags: &[&str]| {
                bounded_output(
                    Command::new(stage)
                        .env("PATH", "/nonexistent")
                        .args(["batch", action])
                        .args(flags)
                        .arg(&packages[0])
                        .args(["--target", target])
                        .arg(&packages[1]),
                )
            };
            succeed(batch("check", &[]));
            succeed(batch("build", &[]));
            succeed(batch("check", &["--replay-only"]));
            for package in &packages {
                let target_dir = package.join("build").join(target);
                let image = fs::read(target_dir.join("batch-example")).unwrap();
                assert!(image.starts_with(b"\x7fELF"));
                assert!(target_dir.join(".proof-cache").is_file());
                assert!(!package.join("build/aarch64-apple-darwin").exists());
                fs::remove_dir_all(target_dir).unwrap();
            }
            assert!(!batch("check", &["--target", target]).status.success());
        }
    }
}

#[test]
fn self_hosted_batch_reuses_tokens_and_rechecks_retained_evidence() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let base = package(&fixture.0, "base", "value", "result >= value");
    let implementation = package(
        &fixture.0,
        "private-edit",
        "/* length changes 🦀 */ value + 1",
        "result >= value",
    );
    let public = package(
        &fixture.0,
        "public-edit",
        "value + 1",
        "result >= value and result <= value + 1",
    );

    let batch = |action: &str, flags: &[&str], packages: &[&Path]| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .args(["batch", action])
                .args(flags)
                .args(packages),
        )
    };
    let ordinary = |action: &str, package: &Path, flags: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .arg(action)
                .args(flags)
                .arg(package),
        )
    };
    let packages = [&*base, &*base, &*implementation, &*public];
    let output = batch("build", &["--package-work-stats"], &packages);
    let measured = String::from_utf8(output.stderr.clone()).unwrap();
    assert!(
        output.status.success() && output.stdout.is_empty(),
        "{output:?}"
    );
    let expected = [
        ("lexed=3 reused=0", &base),
        ("lexed=0 reused=3", &base),
        ("lexed=1 reused=2", &implementation),
        ("lexed=3 reused=0", &public),
    ];
    let expected =
        expected.map(|(counts, path)| format!("package-work {counts} {}", path.display()));
    assert_eq!(
        measured
            .lines()
            .filter(|line| line.starts_with("package-work "))
            .collect::<Vec<_>>(),
        expected
    );

    let build = Path::new("build/aarch64-apple-darwin");
    for package in [&base, &implementation, &public] {
        let image = package.join(build).join("package-fixture");
        let receipt = package.join(build).join(".proof-cache");
        let stamp = package.join(build).join(".proof-snapshot");
        let warm_image = fs::read(&image).unwrap();
        let warm_receipt = fs::read(&receipt).unwrap();
        let warm_stamp = fs::read(&stamp).unwrap();
        let artifacts = [&image, &receipt, &stamp];
        let inodes = artifacts.map(|path| fs::metadata(path).unwrap().ino());
        succeed(ordinary("check", package, &[]));
        assert_eq!(
            artifacts.map(|path| fs::metadata(path).unwrap().ino()),
            inodes
        );
        assert_eq!(fs::read(&image).unwrap(), warm_image);
        assert_eq!(fs::read(&receipt).unwrap(), warm_receipt);
        assert_eq!(fs::read(&stamp).unwrap(), warm_stamp);
        let receipt_inode = fs::metadata(&receipt).unwrap().ino();
        succeed(ordinary("build", package, &[]));
        assert_eq!(fs::metadata(&receipt).unwrap().ino(), receipt_inode);
        assert_eq!(fs::read(&image).unwrap(), warm_image);
        fs::remove_dir_all(package.join("build")).unwrap();
        succeed(ordinary("build", package, &[]));
        assert_eq!(fs::read(&image).unwrap(), warm_image);
        assert_eq!(fs::read(&receipt).unwrap(), warm_receipt);
        assert_eq!(fs::read(&stamp).unwrap(), warm_stamp);
        let run = bounded_output(&mut Command::new(image));
        assert_eq!(
            run.status.code(),
            Some(if package == &base { 7 } else { 8 })
        );
    }
    succeed(batch("check", &["--replay-only"], &packages));

    let receipt = base.join(build).join(".proof-cache");
    let stamp = base.join(build).join(".proof-snapshot");
    let original_receipt = fs::read(&receipt).unwrap();
    let original_stamp = fs::read(&stamp).unwrap();
    fs::remove_file(&stamp).unwrap();
    succeed(ordinary("check", &base, &["--replay-only"]));
    succeed(ordinary("check", &base, &[]));
    assert!(!stamp.exists());
    let invalid = b"malformed affine proof evidence";
    let mut damaged_stamp = original_stamp.clone();
    damaged_stamp[72..104].copy_from_slice(sha256(invalid).as_bytes());
    fs::write(&stamp, &damaged_stamp).unwrap();
    fs::write(&receipt, invalid).unwrap();
    assert!(
        !ordinary("check", &base, &["--replay-only"])
            .status
            .success()
    );
    succeed(ordinary("check", &base, &[]));
    assert_eq!(fs::read(&receipt).unwrap(), invalid);
    assert_eq!(fs::read(&stamp).unwrap(), damaged_stamp);
    succeed(ordinary("build", &base, &[]));
    assert_eq!(fs::read(&receipt).unwrap(), original_receipt);
    assert_eq!(fs::read(&stamp).unwrap(), original_stamp);

    // A fresh proof fails after a provider edit despite the reused caller.
    let rejected = package(&fixture.0, "proof-failure", "0", "result >= value");
    let diagnostic = ["--diagnostic-format=json"];
    let warm_failure = batch("build", &diagnostic, &[&base, &rejected]);
    let cold_failure = ordinary("build", &rejected, &diagnostic);
    assert!(!warm_failure.status.success() && !cold_failure.status.success());
    assert_eq!(warm_failure.stderr, cold_failure.stderr);
    assert!(
        String::from_utf8_lossy(&cold_failure.stderr)
            .contains("packages/example/inline-step/1.0.0/inline_step.truss")
    );
    assert!(!rejected.join(build).exists());

    // Changing locked bytes must be caught before reading any cached tokens.
    let image = implementation.join(build).join("package-fixture");
    let prior = fs::read(&image).unwrap();
    fs::write(
        implementation.join(PROVIDER_PATH),
        "// changed after lock\n",
    )
    .unwrap();
    let stale = batch("build", &diagnostic, &[&base, &implementation]);
    let cold_stale = ordinary("build", &implementation, &diagnostic);
    assert!(!stale.status.success());
    assert_eq!(stale.stderr, cold_stale.stderr);
    assert!(String::from_utf8_lossy(&cold_stale.stderr).contains("stale package.lock"));
    assert_eq!(fs::read(image).unwrap(), prior);
}

#[test]
fn self_hosted_edited_package_replays_only_current_obligations() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = |name, body| {
        let root = package(&fixture.0, name, body, "result >= value");
        fs::write(
            root.join("stable.truss"),
            "function stable(value: UInt64) -> UInt64\n    requires value <= 50\n    ensures result == value + 1\n    terminates\n{ value + 1 }\n",
        )
        .unwrap();
        fs::write(
            root.join("run.truss"),
            "function main() -> UInt8 imports S = Step {\n    if stable(6) == 7 { S.advance(input()) } else { 0 }\n}\n",
        )
        .unwrap();
        root
    };
    let edited = source("edited", "value");
    let clean = source("clean", "value + 1");
    let ordinary = |args: &[&str], root: &Path| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .args(args)
                .arg(root),
        )
    };
    let measured = |action: &str, root: &Path| {
        let output = ordinary(&["batch", action, "--package-work-stats"], root);
        let stderr = String::from_utf8(output.stderr.clone()).unwrap();
        succeed(output);
        stderr
            .lines()
            .find_map(|line| {
                line.strip_prefix("proof-work replayed=")
                    .map(|count| count.split_once(' ').unwrap().0.parse::<usize>().unwrap())
            })
            .unwrap_or(0)
    };
    let build = Path::new("build/aarch64-apple-darwin");
    let receipt = edited.join(build).join(".proof-cache");
    let stamp = edited.join(build).join(".proof-snapshot");
    let provider = edited.join(PROVIDER_PATH);
    let lock = edited.join("package.lock");
    let change = |root: &Path, name: &str| fs::copy(root.join(name), edited.join(name)).unwrap();
    let strict = ["check", "--replay-only"];
    let final_image = edited.join(build).join("package-fixture");

    assert_eq!(measured("build", &edited), 0);
    let old_provider = fs::read(&provider).unwrap();
    let old_lock = fs::read(&lock).unwrap();
    let old_receipt = fs::read(&receipt).unwrap();
    let old_stamp = fs::read(&stamp).unwrap();
    assert_eq!(&old_stamp[..8], b"TRUSSP07");

    let run_source = edited.join("run.truss");
    let original = fs::read_to_string(&run_source).unwrap();
    let modified = original.replace("stable(6) == 7", "stable(5) == 6");
    assert_ne!(modified, original);
    let artifacts = [&final_image, &receipt, &stamp];
    let before = artifacts.map(|path| (fs::read(path).unwrap(), fs::metadata(path).unwrap().ino()));
    fs::write(&run_source, modified).unwrap();
    assert!(measured("check", &edited) > 0);
    assert_eq!(
        artifacts.map(|path| (fs::read(path).unwrap(), fs::metadata(path).unwrap().ino())),
        before
    );
    fs::write(&run_source, original).unwrap();

    assert_eq!(measured("build", &clean), 0);
    let canonical = ["package-fixture", ".proof-cache", ".proof-snapshot"]
        .map(|name| (name, fs::read(clean.join(build).join(name)).unwrap()));
    assert_ne!(canonical[1].1, old_receipt);
    let check_output = || {
        for (name, expected) in &canonical {
            assert_eq!(&fs::read(edited.join(build).join(name)).unwrap(), expected);
        }
        succeed(ordinary(&strict, &edited));
        assert_eq!(
            bounded_output(&mut Command::new(&final_image))
                .status
                .code(),
            Some(8)
        );
    };
    change(&clean, PROVIDER_PATH);
    change(&clean, "package.lock");
    assert!(!ordinary(&strict, &edited).status.success());
    assert!(measured("build", &edited) > 0);
    check_output();

    // Leave the framing and key table intact and change a premise reference
    // in every retained certificate. The stamp digest now matches the bytes.
    let mut rejected = old_receipt.clone();
    assert_eq!(&rejected[..8], b"TRAFP\x01\x00\x00");
    let mut at = 12;
    while at < rejected.len() {
        let payload = u32::from_le_bytes(rejected[at + 32..at + 36].try_into().unwrap()) as usize;
        assert_eq!(rejected[at + 40], 0);
        rejected[at + 41..at + 43].copy_from_slice(&255_u16.to_le_bytes());
        at += 36 + payload;
    }
    assert_eq!(at, rejected.len());
    let mut damaged = old_stamp.clone();
    damaged[72..104].copy_from_slice(sha256(&rejected).as_bytes());
    fs::write(&provider, &old_provider).unwrap();
    fs::write(&lock, &old_lock).unwrap();
    fs::write(&stamp, &damaged).unwrap();
    fs::write(&receipt, &rejected).unwrap();
    assert!(!ordinary(&strict, &edited).status.success());
    succeed(ordinary(&["check"], &edited));
    assert_eq!(fs::read(&stamp).unwrap(), damaged);
    assert_eq!(fs::read(&receipt).unwrap(), rejected);
    change(&clean, PROVIDER_PATH);
    change(&clean, "package.lock");
    assert_eq!(measured("check", &edited), 0);
    assert_eq!(fs::read(&stamp).unwrap(), damaged);
    assert_eq!(fs::read(&receipt).unwrap(), rejected);
    assert_eq!(measured("build", &edited), 0);
    check_output();

    // A partially published pair carries the new receipt and the old stamp.
    fs::write(&stamp, &old_stamp).unwrap();
    assert_eq!(measured("build", &edited), 0);
    check_output();

    let invalid = source("invalid", "0");
    change(&invalid, PROVIDER_PATH);
    change(&invalid, "package.lock");
    let command = ["build", "--diagnostic-format=json"];
    let seeded_failure = ordinary(&command, &edited);
    let cold_failure = ordinary(&command, &invalid);
    assert!(!seeded_failure.status.success() && !cold_failure.status.success());
    assert_eq!(seeded_failure.stderr, cold_failure.stderr);
    let check = ["check", "--diagnostic-format=json"];
    let retained_failure = ordinary(&check, &edited);
    let fresh_failure = ordinary(&check, &invalid);
    assert!(!retained_failure.status.success() && !fresh_failure.status.success());
    assert_eq!(retained_failure.stderr, fresh_failure.stderr);
    assert_eq!(fs::read(&final_image).unwrap(), canonical[0].1);
    assert_eq!(fs::read(&receipt).unwrap(), canonical[1].1);
    assert_eq!(fs::read(&stamp).unwrap(), canonical[2].1);
}

#[test]
fn self_hosted_session_replays_shared_caller_certificates() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let suite = fixture.0.join("shared-caller");
    let common = r#"function shared(left: UInt64, right: UInt64) -> UInt64
    requires left <= 1024 and right <= 1024
    ensures result == left + right and result <= 2048
    terminates
{ left + right }
"#;
    let first = suite.join("tests/first");
    let second = suite.join("tests/second");
    let rejected = suite.join("tests/rejected");
    for (root, name, source) in [
        (
            &first,
            "first",
            "function main() -> UInt8 { if shared(100, 200) == 300 { 0 } else { 1 } }\n",
        ),
        (
            &second,
            "second",
            "function changed(value: UInt64) -> UInt64 { value }\nfunction main() -> UInt8 { if shared(999, 1000) == 1999 { 0 } else { 1 } }\n",
        ),
        (
            &rejected,
            "rejected",
            "function main() -> UInt8 { if shared(1025, 0) == 1025 { 0 } else { 1 } }\n",
        ),
    ] {
        fs::create_dir_all(root).unwrap();
        fs::write(
            root.join("package.truss"),
            format!("package \"{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(root.join("main.truss"), source).unwrap();
        succeed(provider_cli(root, "lock", &[]));
    }
    fs::write(suite.join("shared.truss"), common).unwrap();
    fs::write(
        suite.join("package.tests"),
        concat!(
            "first at tests/first with . run\n",
            "rejected at tests/rejected with . reject proof.call-precondition\n",
            "second at tests/second with . run\n",
            "strict-first at tests/first with . replay\n",
            "strict-second at tests/second with . replay\n",
        ),
    )
    .unwrap();
    let tests = |args: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .arg("test")
                .arg(&suite)
                .args(args),
        )
    };
    succeed(tests(&["--case", "rejected"]));
    succeed(tests(&[]));
    succeed(tests(&[
        "--case",
        "strict-first",
        "--case",
        "strict-second",
    ]));
    let build = "build/aarch64-apple-darwin";
    let receipts =
        [&first, &second].map(|path| fs::read(path.join(build).join(".proof-cache")).unwrap());
    assert!(!rejected.join(build).exists());

    for root in [&first, &second] {
        fs::remove_dir_all(root.join("build")).unwrap();
        fs::write(root.join("shared.truss"), common).unwrap();
    }
    let output = bounded_output(
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .args(["batch", "build", "--package-work-stats"])
            .args([&first, &second]),
    );
    let statistics = String::from_utf8(output.stderr.clone()).unwrap();
    succeed(output);
    let replayed = statistics.lines().find_map(|line| {
        let (count, path) = line.strip_prefix("proof-work replayed=")?.split_once(' ')?;
        (Path::new(path) == second).then(|| count.parse::<usize>().unwrap())
    });
    assert!(replayed.is_some_and(|count| count > 0), "{statistics}");
    for (root, overlay_receipt) in [&first, &second].into_iter().zip(receipts) {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(root)
                .env("PATH", "/nonexistent")
                .args(["check", "--replay-only"]),
        ));
        assert_eq!(
            fs::read(root.join(build).join(".proof-cache")).unwrap(),
            overlay_receipt
        );
    }
}

use super::*;

#[test]
fn both_compilers_link_and_replay_counted_environment() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/env");
    let compilers = [bootstrap, stage_one.as_path()];

    for (platform, target, case) in [
        ("darwin", "aarch64-apple-darwin", "lookup"),
        ("linux", "aarch64-unknown-linux-gnu", "linux-lookup"),
        ("linux", "x86_64-unknown-linux-gnu", "linux-lookup"),
    ] {
        let package = fixture.0.join(target);
        fs::create_dir(&package).unwrap();
        let case = source.join("tests").join(case);
        for file in ["package.truss", "package.lock"] {
            fs::copy(case.join(file), package.join(file)).unwrap();
        }
        fs::copy(
            source.join("tests/lookup/main.truss"),
            package.join("main.truss"),
        )
        .unwrap();
        compiler_package::copy_dependencies_for_target(&package, target);

        for (stage, compiler) in ["bootstrap", "self-hosted"].into_iter().zip(compilers) {
            let image = package.join(stage);
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["build", "--offline", "--locked", "--target", target, "-o"])
                    .arg(&image),
            ));
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["check", "--replay-only", "--target", target]),
            ));
            if platform == "darwin"
                || (target == "x86_64-unknown-linux-gnu"
                    && cfg!(all(target_os = "linux", target_arch = "x86_64")))
            {
                exercise_environment(&image);
            }
        }

        if platform == "darwin" {
            let image = package.join("self-hosted");
            let audit = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &[
                    OsStr::new("--host"),
                    OsStr::new("--image"),
                    image.as_os_str(),
                ],
            )))
            .unwrap();
            assert!(
                audit.contains("scope bounded process environment name search and value reads"),
                "{audit}"
            );
            assert!(audit.contains("env_value_byte"), "{audit}");
        } else if target == "aarch64-unknown-linux-gnu" {
            audit_linux_environment(&package, target);
        } else {
            audit_amd64_environment(&package, target);
        }
    }

    let package = fixture.0.join("darwin-provider");
    compiler_package::copy_published_package(&source.join("system"), &package, Some("macos"));
    compiler_package::copy_dependencies(&package);
    replay_and_reject_environment(&package, compilers);
}

fn exercise_environment(image: &Path) {
    succeed(bounded_output(
        Command::new(image)
            .env_clear()
            .env("TRUSS_ENV_CHECK_EXISTING", "A=Z")
            .env("TRUSS_ENV_CHECK_EMPTY", "")
            .env("TRUSS_ENV_CHECK_OVERSIZE", "X".repeat(65_536))
            .env("TRUSS_ENV_CHECK_MAXIMUM", "Y".repeat(65_535)),
    ));
    // Command stores overrides in key order. The marker precedes the filler
    // entries so the fixture can select its entry-budget branch.
    let mut exhausted = Command::new(image);
    exhausted.env_clear().env("TRUSS_ENV_CHECK_ENTRY_MODE", "");
    for index in 0..4096 {
        exhausted.env(format!("TRUSS_ENV_DUMMY_{index}"), "");
    }
    succeed(bounded_output(&mut exhausted));
}

fn audit_linux_environment(package: &Path, target: &str) {
    let image = package.join("bootstrap");
    let audit = String::from_utf8(succeed(provider_cli(
        package,
        "verify",
        &[
            OsStr::new("--target"),
            OsStr::new(target),
            OsStr::new("--image"),
            image.as_os_str(),
        ],
    )))
    .unwrap();
    assert!(
        audit.contains(
            "checked process environment entry, local name search, and counted byte reads"
        ),
        "{audit}"
    );

    let mut bytes = fs::read(&image).unwrap();
    let prefix: Vec<u8> = [
        0xd53b_d049_u32, // mrs x9, tpidr_el0
        0xa940_0923,     // ldp x3, x2, [x9]
        0xd37d_f063,     // lsl x3, x3, #3
        0x8b03_0042,     // add x2, x2, x3
        0x9100_2042,     // add x2, x2, #8
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    let start = bytes
        .windows(prefix.len())
        .position(|window| window == prefix)
        .unwrap();
    let cap = start + 9 * 4; // MOVZ X3, #4096
    assert_eq!(&bytes[cap..cap + 4], &0xd282_0003_u32.to_le_bytes());
    bytes[cap..cap + 4].copy_from_slice(&0xd280_0023_u32.to_le_bytes());
    let changed = package.join("changed-environment");
    fs::write(&changed, bytes).unwrap();
    let result = provider_cli(
        package,
        "verify",
        &[
            OsStr::new("--target"),
            OsStr::new(target),
            OsStr::new("--image"),
            changed.as_os_str(),
        ],
    );
    assert_rejected(&result, &["ELF process environment thunk changed"]);
}

fn audit_amd64_environment(package: &Path, target: &str) {
    let image = package.join("bootstrap");
    let verify = |executable: &Path| {
        provider_cli(
            package,
            "verify",
            &[
                OsStr::new("--target"),
                OsStr::new(target),
                OsStr::new("--image"),
                executable.as_os_str(),
            ],
        )
    };
    succeed(verify(&image));
    let bytes = fs::read(&image).unwrap();
    let budget = b"\x49\x8b\x0c\x24\x49\x8d\x54\xcc\x10\xb9\x00\x10\x00\x00";
    let offset = bytes
        .windows(budget.len())
        .position(|seq| seq == budget)
        .unwrap();
    let bound = b"\x48\x81\xfe\xff\xff\x00\x00\x77\x04\x0f\xb6\x04\x37";
    let value = bytes
        .windows(bound.len())
        .position(|seq| seq == bound)
        .unwrap();
    for (name, byte, diagnostic) in [
        (
            "entry-budget",
            offset + 11,
            "changed amd64 EnvFind syscall thunk",
        ),
        (
            "value-budget",
            value + 4,
            "changed amd64 EnvValueByte syscall thunk",
        ),
    ] {
        let mut modified = bytes.clone();
        modified[byte] ^= 1;
        let changed = package.join(name);
        fs::write(&changed, modified).unwrap();
        assert_rejected(&verify(&changed), &[diagnostic]);
    }
}

fn replay_and_reject_environment(package: &Path, compilers: [&Path; 2]) {
    let proof = package.join("macos/package.proof");
    let accepted = fs::read(&proof).unwrap();
    let source = package.join("macos/darwin_env.truss");
    let original = fs::read_to_string(&source).unwrap();
    let guard = "if count > destination.len { return EnvInsufficient(count) }";
    assert_eq!(original.matches(guard).count(), 1);
    for compiler in compilers {
        let command = |operation: &str| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(package)
                    .args(["proof", operation]),
            )
        };
        succeed(command("check"));
        fs::remove_file(&proof).unwrap();
        succeed(command("update"));
        assert_eq!(fs::read(&proof).unwrap(), accepted);
        for replacement in [
            "",
            "if count > destination.len { if destination.len > 0 { destination[0] = 0 }; return EnvInsufficient(count) }",
        ] {
            fs::write(&source, original.replace(guard, replacement)).unwrap();
            assert_rejected(&command("check"), &["package.proof"]);
            assert_rejected(&command("update"), &["package.proof", "lookup"]);
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
        fs::write(&source, &original).unwrap();
    }
}

use super::*;

#[test]
fn both_compilers_link_and_replay_explicit_subprocess_environment() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let system = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system");
    let source = system.join("subprocess");
    let compilers = [bootstrap, stage_one.as_path()];

    for (platform, target, case) in [
        ("darwin", "aarch64-apple-darwin", "replace"),
        ("linux", "aarch64-unknown-linux-gnu", "linux-replace"),
    ] {
        let package = fixture.0.join(platform);
        fs::create_dir(&package).unwrap();
        let case = source.join("tests").join(case);
        for file in ["package.truss", "package.lock"] {
            fs::copy(case.join(file), package.join(file)).unwrap();
        }
        fs::copy(
            source.join("tests/replace/main.truss"),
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
            if platform == "darwin" {
                succeed(bounded_output(
                    Command::new(&image)
                        .env_clear()
                        .env("TRUSS_SUBPROCESS_PARENT_ONLY", "parent")
                        .env("TRUSS_SUBPROCESS_OVERRIDE", "parent"),
                ));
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
                audit.contains(
                    "scope bounded explicit child argv and envp tables, spawn, and exact-child wait"
                ),
                "{audit}"
            );
        } else {
            audit_linux_subprocess(&package, target);
        }
    }

    let producer = fixture.0.join("darwin-provider");
    compiler_package::copy_published_package(&source.join("system"), &producer, Some("macos"));
    compiler_package::copy_dependencies(&producer);
    replay_and_reject_subprocess(&producer, compilers);
}

fn audit_linux_subprocess(package: &Path, target: &str) {
    let verify = |image: &Path| {
        provider_cli(
            package,
            "verify",
            &[
                OsStr::new("--target"),
                OsStr::new(target),
                OsStr::new("--image"),
                image.as_os_str(),
            ],
        )
    };
    let image = package.join("bootstrap");
    let audit = String::from_utf8(succeed(verify(&image))).unwrap();
    assert!(
        audit.contains("checked explicit child argv and envp tables, link, and thunk"),
        "{audit}"
    );

    let mut bytes = fs::read(&image).unwrap();
    let entry: Vec<u8> = [
        0xf140_40bf_u32, // cmp x5, #65536
        0x5400_02a8,     // b.hi failure
        0xd110_03ff,     // sub sp, sp, #1024
        0x9100_03ec,     // mov x12, sp
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    let start = bytes
        .windows(entry.len())
        .position(|window| window == entry)
        .unwrap();
    let child_envp = start + (24 + 98) * 4;
    assert_eq!(
        &bytes[child_envp..child_envp + 4],
        &0x9120_83e2_u32.to_le_bytes()
    );
    bytes[child_envp..child_envp + 4].copy_from_slice(&0xd503_201f_u32.to_le_bytes());
    let changed = package.join("changed-subprocess");
    fs::write(&changed, bytes).unwrap();
    assert_rejected(
        &verify(&changed),
        &["ELF explicit subprocess environment thunk changed"],
    );
}

fn replay_and_reject_subprocess(package: &Path, compilers: [&Path; 2]) {
    let proof = package.join("macos/package.proof");
    let accepted = fs::read(&proof).unwrap();
    let source = package.join("macos/darwin_subprocess.truss");
    let original = fs::read_to_string(&source).unwrap();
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
        for (before, after) in [
            (
                "if path.len < 2 or path.len > PATH_LIMIT",
                "if path.len < 2",
            ),
            ("if arguments[arguments.len - 1] != 0 { return false }", ""),
            (
                "if environment[environment.len - 1] != 0 { return false }",
                "",
            ),
        ] {
            assert_eq!(original.matches(before).count(), 1);
            fs::write(&source, original.replace(before, after)).unwrap();
            assert_rejected(&command("check"), &["package.proof"]);
            assert_rejected(&command("update"), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), accepted);
        }
        fs::write(&source, &original).unwrap();
    }
}

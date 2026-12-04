use super::*;
use std::io::Write;

fn git(repository: &Path, arguments: &[&str]) {
    succeed(bounded_output(
        Command::new("git")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .current_dir(repository)
            .args([
                "-c",
                "user.name=Truss Tests",
                "-c",
                "user.email=tests@example.org",
            ])
            .args(arguments),
    ));
}

fn publish(repository: &Path, package: &str, source: &str, coordinate: &str) {
    git(
        repository,
        &[
            "add",
            "--",
            &format!("{package}/{source}"),
            &format!("{package}/package.truss"),
            &format!("{package}/package.lock"),
            &format!("{package}/package.proof"),
        ],
    );
    git(repository, &["commit", "-qm", coordinate]);
    git(repository, &["tag", coordinate]);
}

fn copy_release(source: &Path, destination: &Path, filename: &str) {
    fs::create_dir_all(destination).unwrap();
    for file in ["package.truss", "package.lock", "package.proof", filename] {
        fs::copy(source.join(file), destination.join(file)).unwrap();
    }
}

#[test]
fn both_compilers_select_private_provider_variants_from_the_output_target() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, self_hosted.as_path()];
    let app = fixture.0.join("app");
    let contract = app.join("packages/example/target-value/1.0.0");
    let provider = app.join("packages/example/target-value/implementation/1.0.0");
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env_clear()
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    fs::create_dir_all(&contract).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/target-value\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("value.truss"),
        "contract Value { function read() -> UInt8 effects {} terminates }\n",
    )
    .unwrap();
    succeed(run(bootstrap, &contract, &["lock", "--offline"]));
    succeed(run(bootstrap, &contract, &["proof", "update"]));
    copy_release(
        &contract,
        &provider.join("packages/example/target-value/1.0.0"),
        "value.truss",
    );
    fs::write(
        provider.join("package.truss"),
        r#"package "example/target-value/implementation" {
    variant "aarch64-apple-darwin" path "macos"
    variant "aarch64-unknown-linux-gnu" path "linux"
}
"#,
    )
    .unwrap();
    fs::write(
        app.join("package.truss"),
        r#"package "variant-client" {
    requires Value from "example/target-value" version "1.0.0"
    bind Value to provider "example/target-value/implementation" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(
        app.join("main.truss"),
        "function main() -> UInt8 imports V = Value { V.read() }\n",
    )
    .unwrap();

    let lock = app.join("package.lock");
    let targets = [
        ("aarch64-apple-darwin", "macos", 17),
        ("aarch64-unknown-linux-gnu", "linux", 23),
    ];
    for (index, (target, variant, result)) in targets.into_iter().enumerate() {
        let selected = provider.join(variant);
        fs::create_dir(&selected).unwrap();
        fs::write(
            selected.join("package.truss"),
            r#"package "example/target-value/implementation" {
    requires Value from "example/target-value" version "1.0.0"
}
"#,
        )
        .unwrap();
        fs::write(
            selected.join("value.truss"),
            format!("implementation SelectedValue of Value {{ function read() -> UInt8 {{ {result} }} }}\n"),
        )
        .unwrap();
        let lock_args = ["lock", "--offline", "--target", target];
        succeed(run(compilers[index], &provider, &lock_args));
        succeed(run(
            compilers[index],
            &provider,
            &["proof", "update", "--target", target],
        ));
        let proof = fs::read(selected.join("package.proof")).unwrap();
        let mut approved_lock = Vec::new();
        for compiler in compilers {
            succeed(run(
                compiler,
                &provider,
                &["proof", "check", "--target", target],
            ));
            succeed(run(compiler, &app, &lock_args));
            let current_lock = fs::read(&lock).unwrap();
            if approved_lock.is_empty() {
                let pin = format!(
                    "proof example/target-value/implementation 1.0.0 {}",
                    truss::digest::sha256(&proof)
                );
                assert!(String::from_utf8_lossy(&current_lock).contains(&pin));
                approved_lock = current_lock;
            } else {
                assert_eq!(current_lock, approved_lock);
            }
            succeed(run(
                compiler,
                &app,
                &["build", "--locked", "--target", target, "-o", "image"],
            ));
            if variant == "macos" {
                let output = bounded_output(&mut Command::new(app.join("image")));
                assert_eq!(output.status.code(), Some(result), "{output:?}");
            } else {
                let image = fs::read(app.join("image")).unwrap();
                assert_eq!(&image[0..4], b"\x7fELF");
                assert_eq!(&image[18..20], &183u16.to_le_bytes());
            }
        }
    }
    let combined = fs::read(&lock).unwrap();
    assert!(combined.starts_with(
        b"truss-bootstrap-lock-set-v1\ntargets aarch64-apple-darwin aarch64-unknown-linux-gnu\n"
    ));
    let legacy_name = "package.aarch64-unknown-linux-gnu.lock";
    assert!(!app.join(legacy_name).exists());
    assert!(!provider.join(legacy_name).exists());
    for compiler in compilers {
        for (target, _, _) in targets {
            succeed(run(
                compiler,
                &app,
                &["check", "--locked", "--target", target],
            ));
            succeed(run(
                compiler,
                &app,
                &["lock", "--offline", "--target", target],
            ));
            assert_eq!(fs::read(&lock).unwrap(), combined);
        }
    }
    assert!(!provider.join("package.proof").exists());
    for compiler in compilers {
        assert_rejected(
            &run(
                compiler,
                &app,
                &["lock", "--offline", "--target", "x86_64-unknown-linux-gnu"],
            ),
            &[
                "example/target-value/implementation has no variant for target x86_64-unknown-linux-gnu",
                "example/target-value/implementation has no package variant for x86_64-unknown-linux-gnu",
            ],
        );
    }

    let workspace = &fixture.0;
    let private = workspace.join("private-client");
    fs::create_dir(&private).unwrap();
    fs::write(workspace.join("truss.workspace"), "").unwrap();
    fs::write(
        private.join("package.truss"),
        r#"package "private-client" {
    requires Value from path "../app/packages/example/target-value/1.0.0"
    bind Value to provider path "../app/packages/example/target-value/implementation/1.0.0/macos"
}
"#,
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &private, &["lock", "--offline"]),
            &["private variant", "private package variant"],
        );
    }
}

#[test]
fn hierarchical_first_party_git_packages_resolve_without_an_index() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/checked-store");
    let origin = fixture.0.join("official-origin");
    let contract = origin.join("library/fixtures/store");
    let provider = contract.join("inline");
    let app = fixture.0.join("app");
    let cache = fixture.0.join("cache");
    let command = |compiler: &Path, root: &Path, arguments: &[&str], offline: bool| {
        let mut command = Command::new(compiler);
        command
            .env("TRUSS_PACKAGE_CACHE", &cache)
            .env("TRUSS_STANDARD_LIBRARY_REPOSITORY", &origin)
            .current_dir(root)
            .args(arguments);
        if offline {
            command.env("PATH", "/nonexistent");
        }
        bounded_output(&mut command)
    };

    copy_release(
        &example.join("packages/example/word-store/1.0.0"),
        &contract,
        "word_store.truss",
    );
    fs::write(
        contract.join("package.truss"),
        "package \"truss/fixtures/store\" {}\n",
    )
    .unwrap();
    succeed(command(bootstrap, &contract, &["lock", "--offline"], true));
    succeed(command(bootstrap, &contract, &["proof", "update"], true));
    git(&origin, &["init", "-q"]);

    copy_release(
        &example.join("packages/example/inline-store/1.0.0"),
        &provider,
        "inline_store.truss",
    );
    fs::write(
        provider.join("package.truss"),
        "package \"truss/fixtures/store/inline\" {\n    requires Store from \"truss/fixtures/store\" version \"1.0.0\"\n}\n",
    ).unwrap();
    copy_release(
        &contract,
        &provider.join("packages/truss/fixtures/store/1.0.0"),
        "word_store.truss",
    );
    succeed(command(bootstrap, &provider, &["lock", "--offline"], true));
    succeed(command(bootstrap, &provider, &["proof", "update"], true));
    publish(
        &origin,
        "library/fixtures/store/inline",
        "inline_store.truss",
        "truss/fixtures/store/inline@1.0.0",
    );
    publish(
        &origin,
        "library/fixtures/store",
        "word_store.truss",
        "truss/fixtures/store@1.0.0",
    );

    fs::create_dir(&app).unwrap();
    fs::copy(example.join("main.truss"), app.join("main.truss")).unwrap();
    fs::write(
        app.join("package.truss"),
        "package \"hierarchical-consumer\" {\n    requires Store from \"truss/fixtures/store\" version \"1.0.0\"\n    bind Store to provider \"truss/fixtures/store/inline\" version \"1.0.0\"\n}\n",
    ).unwrap();
    succeed(command(bootstrap, &app, &["lock"], false));
    let sidecar = app.join("package.sources.lock");
    let approved = fs::read_to_string(&sidecar).unwrap();
    assert!(
        approved.contains("\tlibrary/fixtures/store\t"),
        "{approved}"
    );
    assert!(
        approved.contains("\tlibrary/fixtures/store/inline\t"),
        "{approved}"
    );

    fs::write(
        &sidecar,
        approved.replace(
            "\tlibrary/fixtures/store/inline\t",
            "\tlibrary/fixtures/store\t",
        ),
    )
    .unwrap();
    assert_rejected(
        &command(bootstrap, &app, &["fetch", "--locked"], false),
        &["first-party release must use library/fixtures/store/inline"],
    );
    fs::write(&sidecar, approved).unwrap();
    fs::remove_dir_all(app.join("packages")).unwrap();
    fs::remove_dir_all(&cache).unwrap();
    succeed(command(bootstrap, &app, &["fetch", "--locked"], false));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        succeed(command(compiler, &app, &["build", "--replay-only"], true));
    }
}

#[test]
fn locked_git_packages_replay_offline_and_update_as_a_graph() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/checked-store");
    let contract_origin = fixture.0.join("contract-origin");
    let provider_origin = fixture.0.join("provider-origin");
    let contract = contract_origin.join("word-store");
    let provider = provider_origin.join("inline-store");
    let app = fixture.0.join("app");
    let cache = fixture.0.join("cache");
    let command = |compiler: &Path, root: &Path, arguments: &[&str], offline: bool| {
        let mut command = Command::new(compiler);
        command
            .env("TRUSS_PACKAGE_CACHE", &cache)
            .current_dir(root)
            .args(arguments);
        if offline {
            command.env("PATH", "/nonexistent");
        }
        bounded_output(&mut command)
    };

    copy_release(
        &example.join("packages/example/word-store/1.0.0"),
        &contract,
        "word_store.truss",
    );
    copy_release(
        &example.join("packages/example/inline-store/1.0.0"),
        &provider,
        "inline_store.truss",
    );
    git(&contract_origin, &["init", "-q"]);
    git(&provider_origin, &["init", "-q"]);
    publish(
        &contract_origin,
        "word-store",
        "word_store.truss",
        "example/word-store@1.0.0",
    );
    publish(
        &provider_origin,
        "inline-store",
        "inline_store.truss",
        "example/inline-store@1.0.0",
    );

    fs::create_dir(&app).unwrap();
    fs::copy(example.join("main.truss"), app.join("main.truss")).unwrap();
    let manifest = app.join("package.truss");
    fs::write(
        &manifest,
        format!(
            "package \"git-consumer\" {{\n\
             requires Store from \"example/word-store\" version \"1.0.0\"\n\
             bind Store to provider \"example/inline-store\" version \"1.0.0\"\n\
             source \"example/word-store\" git \"file://{}\" subdir \"word-store\"\n\
             source \"example/inline-store\" git \"file://{}\" subdir \"inline-store\"\n\
             }}\n",
            contract_origin.display(),
            provider_origin.display(),
        ),
    )
    .unwrap();
    succeed(command(bootstrap, &app, &["lock"], false));
    let release_lock = app.join("package.lock");
    let acquisition_lock = app.join("package.sources.lock");
    let baseline =
        [&manifest, &release_lock, &acquisition_lock].map(|path| fs::read(path).unwrap());
    let self_hosted = fixture.stage_one();
    assert_rejected(
        &command(&self_hosted, &app, &["lock"], true),
        &["use the installed truss lock command for Git package locks"],
    );
    let compilers = [bootstrap, self_hosted.as_path()];
    for compiler in compilers {
        succeed(command(compiler, &app, &["build", "--replay-only"], true));
    }

    let mut edited_manifest = baseline[0].clone();
    edited_manifest
        .extend_from_slice(b"\n// Local edit while preparing the locked release inputs.\n");
    fs::write(&manifest, &edited_manifest).unwrap();
    let refused = command(bootstrap, &app, &["fetch", "--locked"], true);
    assert_rejected(&refused, &["package.truss and package.lock disagree"]);
    let workspace = fixture.0.join("truss.workspace");
    fs::write(&workspace, "# The app uses the published releases.\n").unwrap();
    fs::remove_dir_all(app.join("packages")).unwrap();
    succeed(command(bootstrap, &app, &["fetch", "--locked"], true));
    assert_eq!(fs::read(&manifest).unwrap(), edited_manifest);
    assert_eq!(fs::read(&release_lock).unwrap(), baseline[1]);
    assert_eq!(fs::read(&acquisition_lock).unwrap(), baseline[2]);
    fs::remove_file(&workspace).unwrap();
    fs::write(&manifest, &baseline[0]).unwrap();

    writeln!(
        fs::OpenOptions::new()
            .append(true)
            .open(contract.join("word_store.truss"))
            .unwrap(),
        "\n// Snapshot for the next release."
    )
    .unwrap();
    publish(
        &contract_origin,
        "word-store",
        "word_store.truss",
        "example/word-store@1.0.1",
    );
    git(&contract_origin, &["tag", "-f", "example/word-store@1.0.0"]);
    git(&contract_origin, &["tag", "example/word-store@1.1.0"]);
    git(&contract_origin, &["tag", "example/word-store@2.0.0"]);

    copy_release(
        &contract,
        &provider.join("packages/example/word-store/1.0.1"),
        "word_store.truss",
    );
    let provider_manifest = provider.join("package.truss");
    fs::write(
        &provider_manifest,
        fs::read_to_string(&provider_manifest)
            .unwrap()
            .replace("1.0.0", "1.0.1"),
    )
    .unwrap();
    fs::remove_file(provider.join("package.proof")).unwrap();
    succeed(command(bootstrap, &provider, &["lock"], true));
    succeed(command(bootstrap, &provider, &["proof", "update"], true));
    publish(
        &provider_origin,
        "inline-store",
        "inline_store.truss",
        "example/inline-store@1.0.1",
    );

    fs::remove_dir_all(app.join("packages")).unwrap();
    succeed(command(bootstrap, &app, &["fetch", "--locked"], true));
    fs::remove_dir_all(app.join("packages")).unwrap();
    fs::remove_dir_all(&cache).unwrap();
    succeed(command(bootstrap, &app, &["fetch", "--locked"], false));
    for compiler in compilers {
        succeed(command(compiler, &app, &["check", "--replay-only"], true));
    }
    let outdated = command(bootstrap, &app, &["outdated"], false);
    let report = String::from_utf8_lossy(&outdated.stdout).into_owned();
    succeed(outdated);
    for available in ["1.0.1", "1.1.0", "2.0.0"] {
        assert!(report.contains(available), "{report}");
    }
    assert!(
        !command(
            bootstrap,
            &app,
            &["update", "example/word-store@2.0.0"],
            false
        )
        .status
        .success()
    );
    succeed(command(
        bootstrap,
        &app,
        &["update", "--patch", "--dry-run"],
        false,
    ));
    assert_eq!(
        [&manifest, &release_lock, &acquisition_lock].map(|path| fs::read(path).unwrap()),
        baseline,
    );
    succeed(command(bootstrap, &app, &["update", "--patch"], false));
    let updated = fs::read_to_string(&manifest).unwrap();
    assert_eq!(updated.matches("version \"1.0.1\"").count(), 2, "{updated}");
    for compiler in compilers {
        succeed(command(compiler, &app, &["check", "--replay-only"], true));
    }
    fs::remove_file(app.join("packages/example/inline-store/1.0.1/package.proof")).unwrap();
    for compiler in compilers {
        assert!(
            !command(compiler, &app, &["check", "--replay-only"], true)
                .status
                .success()
        );
    }

    fs::remove_dir_all(app.join("packages")).unwrap();
    succeed(command(bootstrap, &app, &["fetch", "--locked"], true));
    let frame = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/frame-check/packages");
    for (path, source) in [
        ("net/frame-length/1.0.0", "frame_length.truss"),
        ("net/big-endian-frame-length/1.0.0", "big_endian.truss"),
    ] {
        let staged = app.join("packages").join(path);
        fs::create_dir_all(&staged).unwrap();
        for file in ["package.truss", source] {
            fs::copy(frame.join(path).join(file), staged.join(file)).unwrap();
        }
    }
    let mixed = updated.replace(
        "}\n",
        "requires FrameLength from \"net/frame-length\" version \"1.0.0\"\n\
         bind FrameLength to provider \"net/big-endian-frame-length\" version \"1.0.0\"\n}\n",
    );
    fs::write(&manifest, mixed).unwrap();
    succeed(command(bootstrap, &app, &["lock"], false));
    git(&provider_origin, &["tag", "example/inline-store@1.0.2"]);
    succeed(command(bootstrap, &app, &["update", "--patch"], false));
    let updated = fs::read_to_string(&manifest).unwrap();
    assert!(
        updated.contains("\"example/inline-store\" version \"1.0.2\""),
        "{updated}"
    );
    assert!(
        updated.contains("\"net/frame-length\" version \"1.0.0\""),
        "{updated}"
    );
    for compiler in compilers {
        succeed(command(compiler, &app, &["check"], true));
    }
}

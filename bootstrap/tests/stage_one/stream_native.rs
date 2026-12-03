use super::*;

#[test]
fn both_compilers_replay_and_link_native_stream_relays() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stream = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/io/stream");
    let compilers = [bootstrap, self_hosted.as_path()];

    for (platform, target, case, lock) in [
        ("darwin", "aarch64-apple-darwin", "relay", "package.lock"),
        (
            "linux",
            "aarch64-unknown-linux-gnu",
            "linux-relay",
            "package.aarch64-unknown-linux-gnu.lock",
        ),
    ] {
        let package = fixture.0.join(platform);
        fs::create_dir(&package).unwrap();
        let case = stream.join("native/tests").join(case);
        for file in ["package.truss", lock] {
            fs::copy(case.join(file), package.join(file)).unwrap();
        }
        fs::copy(
            stream.join("native/tests/relay/main.truss"),
            package.join("main.truss"),
        )
        .unwrap();
        compiler_package::copy_dependencies_for_target(&package, target);
        for (label, compiler) in ["bootstrap", "self-hosted"].into_iter().zip(compilers) {
            let image = package.join(label);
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
                succeed(bounded_output(&mut Command::new(image)));
            }
        }
        let image = package.join(if platform == "darwin" {
            "self-hosted"
        } else {
            "bootstrap"
        });
        let mut args = if platform == "darwin" {
            vec![OsStr::new("--host")]
        } else {
            vec![OsStr::new("--target"), OsStr::new(target)]
        };
        args.extend([OsStr::new("--image"), image.as_os_str()]);
        let audit = String::from_utf8(succeed(provider_cli(&package, "verify", &args))).unwrap();
        for expected in if platform == "darwin" {
            [
                "darwin.libSystem.pipe.owned-descriptor-pair.v1",
                "darwin.libSystem.ioctl.nonblocking.v1",
            ]
        } else {
            [
                "checked file descriptor I/O links and thunks",
                "checked nonblocking pipe link and thunks",
            ]
        } {
            assert!(audit.contains(expected), "{audit}");
        }
    }

    let producer = fixture.0.join("producer");
    compiler_package::copy_published_package(
        &stream.join("native/system"),
        &producer,
        Some("macos"),
    );
    compiler_package::copy_dependencies(&producer);
    check_stream_frame(&producer, compilers);

    let rejected = fixture.0.join("closed-owner");
    let rejected_source = stream.join("native/tests/closed-owner");
    fs::create_dir(&rejected).unwrap();
    for file in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(rejected_source.join(file), rejected.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&rejected);
    for compiler in compilers {
        assert_rejected(
            &bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&rejected)
                    .args(["check", "--diagnostic-format=json"]),
            ),
            &["uninitialized"],
        );
    }
}

fn check_stream_frame(package: &Path, compilers: [&Path; 2]) {
    let evidence = package.join("macos/package.proof");
    let pinned = fs::read(&evidence).unwrap();
    let source = package.join("macos/darwin_native_stream.truss");
    let original = fs::read_to_string(&source).unwrap();
    let copy_prefix = "        B.copy(&mutable output[0..count], 0, &scratch, 0, count);\n";
    let unframed = original.replace(
        copy_prefix,
        &format!("{copy_prefix}        if count < output.len {{ output[count] = 0 }}\n"),
    );
    assert_ne!(original, unframed);
    let invoke = |tool: &Path, operation: &str| {
        bounded_output(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(invoke(compiler, "check"));
        fs::remove_file(&evidence).unwrap();
        succeed(invoke(compiler, "update"));
        for replay in compilers {
            succeed(invoke(replay, "check"));
        }
        let accepted = fs::read(&evidence).unwrap();

        fs::write(&source, &unframed).unwrap();
        assert_rejected(&invoke(compiler, "check"), &["package.proof"]);
        assert_rejected(&invoke(compiler, "update"), &["package.proof", "read"]);
        assert_eq!(fs::read(&evidence).unwrap(), accepted);
        fs::write(&source, &original).unwrap();
        fs::write(&evidence, &pinned).unwrap();
    }
}

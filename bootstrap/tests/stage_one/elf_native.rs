use super::*;

fn amd64_fixture_report(name: &str) -> String {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let check = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/linux-amd64")
        .join(name)
        .join("check.sh");
    let report = succeed(bounded_output(
        Command::new("sh")
            .arg(check)
            .arg(env!("CARGO_BIN_EXE_truss"))
            .arg(compiler),
    ));
    String::from_utf8(report).unwrap()
}

#[test]
fn both_compilers_check_amd64_elf_relocation_and_image_bytes() {
    let report = amd64_fixture_report("elf-writer");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} malformed-object rejection and complete ELF byte agreement pass"
        )));
    }
}

#[test]
fn both_compilers_check_amd64_target_identity() {
    assert!(
        amd64_fixture_report("target-selection")
            .contains("C0 and C2 workspace development lock bytes agree for all three triples")
    );
}

#[test]
fn both_compilers_check_amd64_host_thunk_bytes() {
    let report = amd64_fixture_report("host-thunks");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} source, strict replay and exact byte parity across all 27 thunks pass"
        )));
    }
    assert!(
        report
            .contains("linked checker rejects separate stdio, directory-lock and digest mutations")
    );
}

#[test]
fn both_compilers_check_amd64_checked_core_emission() {
    let report = amd64_fixture_report("self-hosted-emission");
    for stage in ["c0", "c2"] {
        for role in ["straight-line", "control", "divide-zero"] {
            assert!(report.contains(&format!(
                "{stage} amd64 {role} fresh and replay outputs agree"
            )));
        }
    }
    assert!(report.contains("rejected bad-proof before publishing an amd64 image"));
}

#[test]
fn both_compilers_replay_amd64_borrowed_and_frame_results() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let target = "x86_64-unknown-linux-gnu";
    let borrowed = fixture.0.join("borrowed");
    fs::create_dir(&borrowed).unwrap();
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux-amd64/borrowed-result");
    for file in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(source.join(file), borrowed.join(file)).unwrap();
    }
    let frame = fixture.0.join("frame");
    copy_frame_package(&frame);
    succeed(bounded_output(
        Command::new(bootstrap)
            .args(["lock", "--offline", "--target", target])
            .arg(&frame),
    ));
    for (package, name) in [
        (&borrowed, "amd64-borrowed-result"),
        (&frame, "frame-check"),
    ] {
        let image = package.join("build").join(target).join(name);
        for compiler in [bootstrap, self_hosted.as_path()] {
            let build = |replay: bool| {
                let mut command = Command::new(compiler);
                command
                    .env("PATH", "/nonexistent")
                    .args(["build", "--offline", "--locked", "--target", target])
                    .arg(package);
                if replay {
                    command.arg("--replay-only");
                }
                succeed(bounded_output(&mut command));
            };
            build(false);
            let fresh = fs::read(&image).unwrap();
            assert_eq!(&fresh[18..20], &[62, 0]);
            build(true);
            assert_eq!(fs::read(&image).unwrap(), fresh);
            if compiler == bootstrap {
                succeed(bounded_output(
                    Command::new(bootstrap)
                        .args(["verify", "--target", target])
                        .arg(package)
                        .arg("--image")
                        .arg(&image),
                ));
            }
        }
    }
}

#[test]
fn both_compilers_check_amd64_signed_arithmetic() {
    let report = amd64_fixture_report("self-hosted-signed");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} amd64 checked Result built and strictly replayed"
        )));
        assert!(report.contains(&format!(
            "{stage} rejected the false signed subtraction postcondition"
        )));
    }
}

#[test]
fn both_compilers_check_amd64_host_lowering() {
    let report = amd64_fixture_report("self-hosted-host");
    for stage in ["c0", "c2"] {
        for role in ["map", "files", "process-run", "multipage-frame"] {
            assert!(report.contains(&format!("{stage} {role} fresh and replay outputs agree")));
        }
    }
    assert!(report.contains("ambiguous descriptor rejected before publishing an image"));
}

#[test]
fn both_compilers_check_amd64_service_daemon() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let check = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/linux-amd64/self-hosted-daemon/check.sh");
    let report = succeed(bounded_output_for(
        Command::new("sh")
            .arg(check)
            .arg(env!("CARGO_BIN_EXE_truss"))
            .arg(compiler),
        std::time::Duration::from_secs(90),
    ));
    let report = String::from_utf8(report).unwrap();
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!("{stage} daemon fresh and replay outputs agree")));
        assert!(report.contains(&format!(
            "{stage} rejected raw subprocess stdio before publication"
        )));
    }
    assert!(
        report.contains(
            "all 20 daemon thunk bodies match the independently verified bootstrap image"
        )
    );
}

#[test]
fn both_compilers_check_amd64_record_arrays() {
    let report = amd64_fixture_report("self-hosted-record-array");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} checked record array built and strictly replayed"
        )));
    }
}

#[test]
fn both_compilers_check_amd64_root_proof_build() {
    let report = amd64_fixture_report("proof-build");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} replayed native amd64 output and rejected other-target and forged receipts"
        )));
    }
    assert!(report.contains("both stages preserve the published InlineBytes proof"));
}

#[test]
fn both_compilers_check_amd64_socket_projections() {
    let report = amd64_fixture_report("socket-projections");
    for role in ["tcp", "tcp-reactor", "udp", "unix", "unix-reactor"] {
        assert!(report.contains(&format!(
            "{role}: offline source and replay, verified C0 thunk suffix and C2 extent guards agree"
        )));
    }
}

#[test]
fn both_compilers_check_amd64_masked_modulo() {
    let report = amd64_fixture_report("masked-modulo");
    assert!(report.contains("C2 linked the exact 3/21/32/63-bit mask instructions"));
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} strictly replayed the independently authored amd64 mask proof"
        )));
        assert!(report.contains(&format!(
            "{stage} rejected the forged 63-to-62-bit claim before publication"
        )));
    }
}

#[test]
fn both_compilers_check_amd64_typed_storage() {
    let report = amd64_fixture_report("self-hosted-storage");
    for stage in ["c0", "c2"] {
        for role in ["owned-storage", "record-storage"] {
            assert!(report.contains(&format!(
                "{stage} {role} source, strict replay and linked map/unmap pass"
            )));
        }
    }
    assert!(report.contains("both stages reject reuse after release"));
}

#[test]
fn both_compilers_check_amd64_inline_array_copy() {
    let report = amd64_fixture_report("self-hosted-inline-array");
    for stage in ["c0", "c2"] {
        assert!(report.contains(&format!(
            "{stage} inline array copy checked, built, strictly replayed and linked"
        )));
    }
}

#[test]
fn self_hosted_elf_writer_matches_the_bootstrap_for_the_same_object() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mut source = include_bytes!("../../../compiler/elf.truss").to_vec();
    source.extend_from_slice(
        br#"

function main() -> UInt8 effects { write_stdout } {
    let code: [UnsignedWord; 3] = [1384121664, 3596551104, 402653182]
    let mutable rejected: [UInt8; 204] = [73; 204]
    if elf_link(&code, 12, &mutable rejected) != 0 or rejected[0] != 73 { return 1 }
    let invalid: [UnsignedWord; 1] = [4294967296]
    if elf_link(&invalid, 0, &mutable rejected) != 0 or rejected[0] != 73 { return 2 }
    let mutable image: [UInt8; 204] = [171; 204]
    let size = elf_link(&code, 8, &mutable image)
    if size != image.len { return 3 }
    let mutable cursor: UnsignedWord = 0
    while cursor < size {
        write_byte(image[cursor]);
        cursor = cursor + 1
    }
    0
}
"#,
    );
    let driver =
        fixture.save_executable(&succeed(fixture.compile(&compiler, &source)), "elf-writer");
    let actual = succeed(bounded_output(&mut Command::new(driver)));

    let assembly = fixture.0.join("reference.s");
    fs::write(
        &assembly,
        ".text\n.globl _main\nhelper:\nmov w0, #42\nret\n_main:\nb helper\n",
    )
    .unwrap();
    let reference = fixture.0.join("reference");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("assemble")
            .arg(assembly)
            .args(["--target", "aarch64-unknown-linux-gnu", "-o"])
            .arg(&reference),
    ));
    assert_eq!(actual, fs::read(reference).unwrap());
}

#[test]
fn self_hosted_linux_package_locks_checks_builds_and_replays() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("package");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"pure-exit\" {}\n").unwrap();
    let source = package.join("main.truss");
    fs::write(
        &source,
        r#"function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    value + 1
}

function main() -> UInt8 {
    let answer = increment(41)
    proof { assert answer == 42 }
    answer
}
"#,
    )
    .unwrap();
    let c2 = |action: &str, flags: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .arg(action)
                .arg(&package)
                .args(flags),
        )
    };
    let linux = ["--target", LINUX];
    succeed(c2("lock", &[]));
    let darwin_lock = fs::read(package.join("package.lock")).unwrap();
    succeed(c2("check", &[]));
    for action in ["lock", "check", "build"] {
        succeed(c2(action, &linux));
    }
    let lock = package.join("package.lock");
    let self_hosted_pins = fs::read(&lock).unwrap();
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("lock")
            .arg(&package)
            .args(linux),
    ));
    assert_eq!(fs::read(&lock).unwrap(), self_hosted_pins);
    assert_eq!(
        package_lock::project(&package, "aarch64-apple-darwin"),
        darwin_lock
    );
    let output = package.join("build").join(LINUX).join("pure-exit");
    let image = fs::read(&output).unwrap();
    assert!(image.starts_with(b"\x7fELF\x02\x01\x01"));
    assert_eq!(u16::from_le_bytes(image[18..20].try_into().unwrap()), 183);
    assert!(output.with_file_name(".proof-cache").is_file());
    succeed(c2(
        "build",
        &["--target", LINUX, "--locked", "--replay-only"],
    ));
    assert_eq!(fs::read(&output).unwrap(), image);

    fs::write(&source, "function main() -> UInt8 { 42 }\n").unwrap();
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .args(["proof", "update"])
            .arg(&package),
    ));
    succeed(c2("check", &["--target", LINUX, "--replay-only"]));
    succeed(c2("build", &["--target", LINUX, "--replay-only"]));
    assert!(
        fs::read(output)
            .unwrap()
            .starts_with(b"\x7fELF\x02\x01\x01")
    );
}

#[test]
fn both_compilers_build_and_replay_linux_concurrency() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let check =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux-concurrency/check.sh");
    for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        let images = fixture.0.join(target);
        succeed(bounded_output(
            Command::new("sh")
                .arg(&check)
                .arg("--stage")
                .arg(images)
                .arg(target)
                .arg(env!("CARGO_BIN_EXE_truss"))
                .arg(&compiler),
        ));
    }
}

#[test]
fn both_linux_targets_reproduce_self_hosted_static_images() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let bootstrap = env!("CARGO_BIN_EXE_truss");
    let package = fixture.0.join("static");
    let scratch = fixture.0.join("scratch");
    fs::create_dir(&package).unwrap();
    fs::create_dir(&scratch).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"static-check\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    value + 1
}

function main() -> UInt8 { increment(41) }
"#,
    )
    .unwrap();

    for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        succeed(bounded_output(
            Command::new(bootstrap)
                .args(["lock", "--offline", "--target", target])
                .arg(&package),
        ));
        let output = fixture.0.join(target);
        let build = |output: Option<&Path>| {
            let mut command = Command::new(&compiler);
            command
                .env("PATH", "/nonexistent")
                .args(["build", "--offline", "--locked", "--target", target])
                .arg(&package);
            if let Some(output) = output {
                command.arg("-o").arg(output);
            }
            succeed(bounded_output(&mut command));
        };
        build(Some(&output));
        let verify = |image: &Path, replay: bool| {
            let mut command = Command::new(bootstrap);
            command
                .env("TMPDIR", &scratch)
                .args(["verify", "--target", target, "--compiler"])
                .arg(&compiler)
                .arg(&package)
                .arg("--image")
                .arg(image);
            if replay {
                command.arg("--replay-only");
            }
            let result = bounded_output(&mut command);
            assert!(fs::read_dir(&scratch).unwrap().next().is_none());
            result
        };
        let build_directory = package.join("build").join(target);
        let cache = build_directory.join(".proof-cache");
        let default_image = build_directory.join("static-check");
        let rejected = verify(&output, true);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr)
                .contains("could not read retained proof cache")
        );
        succeed(verify(&output, false));
        assert!(!cache.exists());
        assert!(!default_image.exists());

        build(None);
        let receipt = fs::read(&cache).unwrap();
        let image = fs::read(&default_image).unwrap();
        assert_eq!(fs::read(&output).unwrap(), image);
        let report = String::from_utf8(succeed(verify(&output, true))).unwrap();
        assert!(report.contains("reproduced complete Linux ELF image"));
        assert!(report.contains(&format!("target {target}")));
        assert!(report.contains("scope byte equality under the supplied compiler"));

        let mut altered = image.clone();
        *altered.last_mut().unwrap() ^= 1;
        fs::write(&output, &altered).unwrap();
        let rejected = verify(&output, true);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("image differs from"));
        assert_eq!(fs::read(&output).unwrap(), altered);
        assert_eq!(fs::read(&default_image).unwrap(), image);
        assert_eq!(fs::read(&cache).unwrap(), receipt);
    }
}

#[test]
fn self_hosted_standard_byte_io_matches_the_bootstrap_thunk_abi() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const STDIO_BYTES: usize = (13 + 13 + 3) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("stdio");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"stdio\" {}\n").unwrap();
    fs::write(
        package.join("main.truss"),
        include_bytes!("../fixtures/linux-stdio/main.truss"),
    )
    .unwrap();
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .arg(action)
                .arg(&package)
                .args(["--target", LINUX]),
        ));
    }
    let self_hosted = fs::read(package.join("build").join(LINUX).join("stdio")).unwrap();
    let bootstrap_image = fixture.0.join("bootstrap-stdio");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("build")
            .arg(&package)
            .args(["--target", LINUX, "-o"])
            .arg(&bootstrap_image),
    ));
    let bootstrap = fs::read(bootstrap_image).unwrap();
    let text_end = self_hosted.len() - STDIO_BYTES;
    assert_eq!(
        &self_hosted[text_end..],
        &bootstrap[bootstrap.len() - STDIO_BYTES..]
    );
    assert_eq!(
        branch_link_destinations(&self_hosted, text_end),
        [text_end, text_end + 52, text_end + 104, text_end]
    );
}

#[test]
fn self_hosted_linux_typed_storage_matches_bootstrap_mapping_abi() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const MAP_BYTES: usize = 6 * 4;
    const UNMAP_BYTES: usize = 3 * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("storage");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"storage\" {}\n").unwrap();
    fs::write(
        package.join("main.truss"),
        include_bytes!("../fixtures/linux-storage/main.truss"),
    )
    .unwrap();
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .arg(action)
                .arg(&package)
                .args(["--target", LINUX]),
        ));
    }
    let self_hosted = fs::read(package.join("build").join(LINUX).join("storage")).unwrap();
    let bootstrap_image = fixture.0.join("bootstrap-storage");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("build")
            .arg(&package)
            .args(["--target", LINUX, "-o"])
            .arg(&bootstrap_image),
    ));
    let bootstrap = fs::read(bootstrap_image).unwrap();
    let map_start = self_hosted.len() - MAP_BYTES - UNMAP_BYTES;
    let unmap_start = self_hosted.len() - UNMAP_BYTES;
    assert_eq!(
        self_hosted[map_start..],
        bootstrap[bootstrap.len() - MAP_BYTES - UNMAP_BYTES..]
    );
    let calls = branch_link_destinations(&self_hosted, map_start);
    assert!(calls.contains(&map_start));
    assert!(calls.contains(&unmap_start));
    assert!(
        calls
            .iter()
            .all(|&target| target < map_start || target == map_start || target == unmap_start)
    );
}

#[test]
fn self_hosted_linux_clock_matches_bootstrap_thunk_abi() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const MONOTONIC_BYTES: usize = 22 * 4;
    const REALTIME_BYTES: usize = 11 * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("clock");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_clock(&package);
    let invoke = |arguments: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args(arguments),
        )
    };
    for action in ["lock", "check", "build"] {
        succeed(invoke(&[action, "--target", LINUX]));
    }
    succeed(invoke(&[
        "build",
        "--target",
        LINUX,
        "--locked",
        "--replay-only",
    ]));
    let self_hosted = fs::read(package.join("build").join(LINUX).join("linux-clock")).unwrap();
    let image = fixture.0.join("bootstrap-clock");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let thunk_extent = MONOTONIC_BYTES + REALTIME_BYTES;
    let monotonic = self_hosted.len() - thunk_extent;
    let realtime = self_hosted.len() - REALTIME_BYTES;
    assert_eq!(
        self_hosted[monotonic..],
        bootstrap[bootstrap.len() - thunk_extent..]
    );
    let calls = branch_link_destinations(&self_hosted, monotonic);
    assert!(calls.contains(&monotonic));
    assert!(calls.contains(&realtime));
    assert!(
        calls
            .iter()
            .all(|&at| at < monotonic || at == monotonic || at == realtime)
    );
}

#[test]
fn self_hosted_linux_regions_replay_and_match_mapping_thunks() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const MAPPING_BYTES: usize = (6 + 3) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("regions");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_regions(&package);
    let invoke = |arguments: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args(arguments),
        )
    };
    succeed(invoke(&["lock", "--target", LINUX, "--offline"]));
    succeed(invoke(&["check", "--target", LINUX, "--locked"]));
    succeed(invoke(&["build", "--target", LINUX, "--locked"]));
    let executable = package.join("build").join(LINUX).join("linux-regions");
    let self_hosted = fs::read(&executable).unwrap();
    succeed(invoke(&[
        "build",
        "--target",
        LINUX,
        "--locked",
        "--replay-only",
    ]));
    assert_eq!(fs::read(&executable).unwrap(), self_hosted);
    let image = fixture.0.join("bootstrap-regions");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let mmap = self_hosted.len() - MAPPING_BYTES;
    let munmap = self_hosted.len() - 3 * 4;
    assert_eq!(
        self_hosted[mmap..],
        bootstrap[bootstrap.len() - MAPPING_BYTES..]
    );
    let calls = branch_link_destinations(&self_hosted, mmap);
    assert!(calls.contains(&mmap));
    assert!(calls.contains(&munmap));
    assert!(
        calls
            .iter()
            .all(|&at| at < mmap || at == mmap || at == munmap)
    );
}

#[test]
fn self_hosted_linux_descriptor_io_matches_bootstrap_thunks() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const FD_BYTES: usize = (3 + linux_packages::OPEN_THUNK_WORDS + 3 + 3) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("fd-io");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"fd-io\" {}\n").unwrap();
    let source = include_str!("../fixtures/linux-fd-io/main.truss");
    fs::write(package.join("main.truss"), source).unwrap();
    let invoke = |action| {
        bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        )
    };
    for action in ["lock", "check", "build"] {
        succeed(invoke(action));
    }
    let self_hosted = fs::read(package.join("build").join(LINUX).join("fd-io")).unwrap();
    let image = fixture.0.join("bootstrap-fd");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - FD_BYTES;
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - FD_BYTES..]
    );
    let calls = branch_link_destinations(&self_hosted, start);
    let close = start + 12 + 4 * linux_packages::OPEN_THUNK_WORDS;
    let thunks = [start, start + 12, close, close + 12];
    for thunk in thunks {
        assert!(calls.contains(&thunk));
    }
    assert!(calls.iter().filter(|&&at| at == start).count() >= 2);
    assert!(calls.iter().all(|at| *at < start || thunks.contains(at)));

    fs::write(
        package.join("main.truss"),
        source.replace("\"open_checked\"", "\"open\""),
    )
    .unwrap();
    let rejected = invoke("check");
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("Linux packages do not support host I/O")
    );
}

#[test]
fn self_hosted_linux_positioned_file_operations_match_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const THUNKS: usize = 4 * 3 * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("positioned-io");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_positioned_io(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let self_hosted = fs::read(
        package
            .join("build")
            .join(LINUX)
            .join("linux-positioned-io"),
    )
    .unwrap();
    let image = fixture.0.join("bootstrap-positioned");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - THUNKS;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - THUNKS..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let entries = [start, start + 12, start + 24, start + 36];
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );
}

#[test]
fn self_hosted_linux_file_metadata_and_directory_batches_match_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const THUNKS: usize = (10 + 7) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("file-metadata");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_file_metadata(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let executable = package
        .join("build")
        .join(LINUX)
        .join("linux-file-metadata");
    let self_hosted = fs::read(&executable).unwrap();
    let image = fixture.0.join("bootstrap-file-metadata");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - THUNKS;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - THUNKS..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let entries = [start, start + 40];
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        linux_packages::prepare_file_metadata(&package);
        let status = Command::new(executable)
            .current_dir(&package)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
    }

    let lock = fs::read(package.join("package.lock")).unwrap();
    assert_rejected(
        &bounded_output(Command::new(&compiler).current_dir(&package).arg("lock")),
        &["truss/io/regular-files/system has no variant for target aarch64-apple-darwin"],
    );
    assert_eq!(fs::read(package.join("package.lock")).unwrap(), lock);
}

#[test]
fn self_hosted_linux_file_publication_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const THUNKS: usize = (3 + linux_packages::OPEN_THUNK_WORDS + 3 + 3 + 8 + 6 + 10 + 7) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("file-publication");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_file_publication(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let executable = package
        .join("build")
        .join(LINUX)
        .join("linux-file-publication");
    let image = fixture.0.join("bootstrap-file-publication");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let self_hosted = fs::read(&executable).unwrap();
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - THUNKS;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - THUNKS..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let close = 3 + linux_packages::OPEN_THUNK_WORDS;
    let entries = [
        start,
        start + 12,
        start + 4 * close,
        start + 4 * (close + 3),
        start + 4 * (close + 6),
        start + 4 * (close + 14),
        start + 4 * (close + 20),
        start + 4 * (close + 30),
    ];
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let status = Command::new(executable)
            .current_dir(&package)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
        linux_packages::check_file_publication(&package);
    }
}

#[test]
fn self_hosted_linux_process_run_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const RUN_BYTES: usize = 116 * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("process-run");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_process_run(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let executable = package.join("build").join(LINUX).join("linux-process-run");
    let image = fixture.0.join("bootstrap-process-run");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let self_hosted = fs::read(&executable).unwrap();
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - RUN_BYTES;
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - RUN_BYTES..]
    );
    assert_eq!(self_hosted[176..196], bootstrap[176..196]);
    let calls = branch_link_destinations(&self_hosted, start);
    assert!(calls.contains(&start));
    assert!(calls.iter().all(|&entry| entry <= start));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_process_run(&executable, &package);
}

#[test]
fn self_hosted_linux_compiler_file_thunks_match_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const THUNKS: usize = (13 + linux_packages::OPEN_THUNK_WORDS + 3 + 60) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("compiler-files");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_compiler_files(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let executable = package
        .join("build")
        .join(LINUX)
        .join("linux-compiler-files");
    let image = fixture.0.join("bootstrap-compiler-files");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let self_hosted = fs::read(&executable).unwrap();
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - THUNKS;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - THUNKS..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let close = start + 4 * (13 + linux_packages::OPEN_THUNK_WORDS);
    assert_eq!(
        truss::digest::sha256(&self_hosted[start + 13 * 4..close]).to_string(),
        linux_packages::OPEN_THUNK_DIGEST
    );
    let entries = [start, start + 13 * 4, close, close + 3 * 4];
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_compiler_files(&executable, &package);
}

#[test]
fn self_hosted_linux_image_identity_matches_the_linked_prefix() {
    use truss::digest::sha256;

    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const DATA: usize = 16;
    const THUNK: usize = 44;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("image-identity");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_image_identity(&package);
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let executable = package
        .join("build")
        .join(LINUX)
        .join("linux-image-identity");
    let image = fixture.0.join("bootstrap-image-identity");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let digest = self_hosted.len() - DATA;
    let start = digest - THUNK;
    let bootstrap_digest = bootstrap.len() - DATA;
    assert_eq!(
        self_hosted[start..digest],
        bootstrap[bootstrap_digest - THUNK..bootstrap_digest]
    );
    assert_eq!(
        self_hosted[digest..],
        sha256(&self_hosted[..digest]).as_bytes()[..DATA]
    );
    assert!(branch_link_destinations(&self_hosted, start).contains(&start));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_image_identity(&executable);
}

#[test]
fn self_hosted_linux_files_provider_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const STABLE_PREAD_BYTES: usize = 20;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("files");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_files(&package);
    let command = |action| {
        bounded_output(Command::new(&compiler).current_dir(&package).args([
            action,
            "--offline",
            "--target",
            LINUX,
        ]))
    };
    succeed(command("lock"));
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "build",
            "--locked",
            "--replay-only",
            "--target",
            LINUX,
        ]),
    ));
    let executable = package.join("build").join(LINUX).join("linux-files");
    let image = fixture.0.join("bootstrap-files");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let start = self_hosted.len() - STABLE_PREAD_BYTES;
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - STABLE_PREAD_BYTES..]
    );
    assert!(branch_link_destinations(&self_hosted, start).contains(&start));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_files(&executable, &package);

    linux_packages::stage_raw_stable_pread(&package);
    succeed(command("lock"));
    let unsafe_route = command("check");
    assert!(!unsafe_route.status.success(), "{unsafe_route:?}");
    let error = String::from_utf8_lossy(&unsafe_route.stderr);
    assert!(
        error.contains("linux_files.truss")
            && error.contains("Linux packages do not support host I/O"),
        "{error}"
    );
}

#[test]
fn both_compilers_use_the_linux_test_lock_and_baseline() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    for (stage, compiler) in [
        ("bootstrap", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("self-hosted", stage_one.as_path()),
    ] {
        let suite = fixture.0.join(stage);
        fs::create_dir(&suite).unwrap();
        fs::write(
            suite.join("package.tests"),
            "checked check\nrejected reject proof.assertion\n",
        )
        .unwrap();
        for (name, source) in [
            ("checked", "function main() -> UInt8 { 0 }\n"),
            (
                "rejected",
                "function main() -> UInt8 { proof { assert 1 == 2 }; 0 }",
            ),
        ] {
            let package = suite.join("tests").join(name);
            fs::create_dir_all(&package).unwrap();
            fs::write(
                package.join("package.truss"),
                format!("package \"{name}\" {{}}\n"),
            )
            .unwrap();
            fs::write(package.join("main.truss"), source).unwrap();
            succeed(bounded_output(
                Command::new(compiler).current_dir(&package).args([
                    "lock",
                    "--offline",
                    "--target",
                    LINUX,
                ]),
            ));
            assert!(package.join("package.lock").is_file());
            assert!(
                !package
                    .join("package.aarch64-unknown-linux-gnu.lock")
                    .exists()
            );
        }
        let run = |options: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&suite)
                    .env("PATH", "/nonexistent")
                    .args(["test", "--target", LINUX])
                    .args(options),
            )
        };
        let initial = run(&[]);
        assert!(initial.status.success(), "{stage}: {initial:?}");
        let diagnostics = String::from_utf8_lossy(&initial.stderr);
        for name in ["checked", "rejected"] {
            let expected = format!("test {name}");
            assert!(
                diagnostics.lines().any(|line| line == expected),
                "{stage}: {diagnostics}"
            );
        }
        assert_eq!(
            succeed(run(&["--affected", "--list"])),
            b"checked\tcheck\tunchanged\nrejected\treject\tunchanged\n"
        );
        assert!(
            suite
                .join("build")
                .join(LINUX)
                .join(".test-baseline")
                .is_file()
        );
        assert!(
            !suite
                .join("build/aarch64-apple-darwin/.test-baseline")
                .exists()
        );
        assert!(!run(&["--target", LINUX]).status.success());
        fs::write(suite.join("tests/checked/package.lock"), "stale\n").unwrap();
        assert!(!run(&["--case", "checked"]).status.success());
    }
}

#[test]
fn self_hosted_linux_tcp_provider_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const TCP_BYTES: usize = 304;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("tcp");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_tcp(&package);
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "lock",
            "--offline",
            "--target",
            LINUX,
        ]),
    ));
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "build",
            "--locked",
            "--replay-only",
            "--target",
            LINUX,
        ]),
    ));
    let executable = package.join("build").join(LINUX).join("linux-tcp");
    let image = fixture.0.join("bootstrap-tcp");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let start = self_hosted.len() - TCP_BYTES;
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - TCP_BYTES..]
    );
    let calls = branch_link_destinations(&self_hosted, start);
    let entries = [0, 14, 17, 20, 27, 30, 33, 39, 45, 50, 55, 58].map(|words| start + 4 * words);
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
}

#[test]
fn self_hosted_linux_entropy_provider_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const ENTROPY_BYTES: usize = 60;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("entropy");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_entropy(&package);
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "lock",
            "--offline",
            "--target",
            LINUX,
        ]),
    ));
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "build",
            "--locked",
            "--replay-only",
            "--target",
            LINUX,
        ]),
    ));
    let executable = package.join("build").join(LINUX).join("linux-entropy");
    let image = fixture.0.join("bootstrap-entropy");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let start = self_hosted.len() - ENTROPY_BYTES;
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - ENTROPY_BYTES..]
    );
    let calls = branch_link_destinations(&self_hosted, start);
    assert!(calls.contains(&start));
    assert!(calls.iter().all(|&entry| entry <= start));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn self_hosted_linux_pipe_provider_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("pipe");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_pipe(&package);
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "lock",
            "--offline",
            "--target",
            LINUX,
        ]),
    ));
    for action in ["check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler).current_dir(&package).args([
                action,
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
            ]),
        ));
    }
    let executable = package.join("build").join(LINUX).join("linux-pipe");
    let image = fixture.0.join("bootstrap-pipe");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let bytes = linux_packages::PIPE_THUNK_BYTES;
    let start = self_hosted.len() - bytes;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - bytes..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let entries = [start, start + linux_packages::PIPE_OPEN_THUNK_BYTES];
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn self_hosted_linux_process_workers_match_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("workers");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_process_workers(&package);
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "lock",
            "--offline",
            "--target",
            LINUX,
        ]),
    ));
    for action in ["check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler).current_dir(&package).args([
                action,
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
            ]),
        ));
    }
    let executable = package
        .join("build")
        .join(LINUX)
        .join("linux-process-workers");
    let image = fixture.0.join("bootstrap-workers");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let bytes = linux_packages::WORKER_THUNK_BYTES;
    let start = self_hosted.len() - bytes;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - bytes..]);
    let calls = branch_link_destinations(&self_hosted, start);
    let entries = linux_packages::WORKER_THUNK_OFFSETS.map(|offset| start + offset);
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn self_hosted_linux_rooted_files_match_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("rooted");
    fs::create_dir(&package).unwrap();
    linux_packages::stage_rooted_files(&package);
    succeed(bounded_output(
        Command::new(&compiler).current_dir(&package).args([
            "lock",
            "--offline",
            "--target",
            LINUX,
        ]),
    ));
    for action in ["check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler).current_dir(&package).args([
                action,
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
            ]),
        ));
    }
    let executable = package.join("build").join(LINUX).join("linux-rooted-files");
    let image = fixture.0.join("bootstrap-rooted");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args([
                "build",
                "--locked",
                "--replay-only",
                "--target",
                LINUX,
                "-o",
            ])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let self_hosted = fs::read(&executable).unwrap();
    let bytes = linux_packages::ROOTED_THUNK_BYTES;
    let start = self_hosted.len() - bytes;
    assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - bytes..]);
    let calls = branch_link_destinations_from(&self_hosted, 212..start);
    let entries = linux_packages::ROOTED_THUNK_OFFSETS.map(|offset| start + offset);
    assert!(entries.iter().all(|entry| calls.contains(entry)));
    assert!(
        calls
            .iter()
            .all(|entry| *entry < start || entries.contains(entry))
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_rooted_files(&executable, &fixture.0);
}

#[test]
fn self_hosted_poll_batch_matches_bootstrap_on_both_targets() {
    const DARWIN: &str = "aarch64-apple-darwin";
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for target in [DARWIN, LINUX] {
        let package = fixture.0.join(target);
        fs::create_dir(&package).unwrap();
        linux_packages::stage_poll_batch(&package, target == LINUX);
        succeed(bounded_output(
            Command::new(&compiler).current_dir(&package).args([
                "lock",
                "--offline",
                "--target",
                target,
            ]),
        ));
        let bootstrap_image = package.join("bootstrap");
        let self_hosted_image = package.join("stage-one");
        for (engine, output) in [
            (compiler.as_path(), &self_hosted_image),
            (bootstrap, &bootstrap_image),
        ] {
            succeed(bounded_output(
                Command::new(engine).current_dir(&package).args([
                    "check",
                    "--locked",
                    "--replay-only",
                    "--target",
                    target,
                ]),
            ));
            succeed(bounded_output(
                Command::new(engine)
                    .current_dir(&package)
                    .args([
                        "build",
                        "--locked",
                        "--replay-only",
                        "--target",
                        target,
                        "-o",
                    ])
                    .arg(output),
            ));
        }

        if target == DARWIN {
            for executable in [&bootstrap_image, &self_hosted_image] {
                succeed(bounded_output(&mut Command::new(executable)));
                check_darwin_poll_batch_projection(executable);
            }
            let verify = |candidate: &Path| {
                bounded_output(
                    Command::new(bootstrap)
                        .current_dir(&package)
                        .args(["verify", "--host", "--image"])
                        .arg(candidate),
                )
            };
            let report = String::from_utf8(succeed(verify(&self_hosted_image))).unwrap();
            assert!(
                report.contains(
                    "capacity, alignment and timeout projection for bounded Darwin poll batches"
                ),
                "{report}"
            );
            let (mut changed, start) = darwin_poll_batch_bytes(&self_hosted_image);
            let timeout_guard = start + 9 * 4;
            changed[timeout_guard..timeout_guard + 4]
                .copy_from_slice(&0xd503_201f_u32.to_le_bytes());
            let candidate = package.join("mutated-darwin-poll");
            fs::write(&candidate, changed).unwrap();
            assert!(!verify(&candidate).status.success());
        } else {
            let bootstrap = fs::read(bootstrap_image).unwrap();
            let self_hosted = fs::read(self_hosted_image).unwrap();
            let bytes = linux_packages::POLL_BATCH_THUNK_BYTES;
            let start = self_hosted.len() - bytes;
            assert_eq!(self_hosted[start..], bootstrap[bootstrap.len() - bytes..]);
            let calls = branch_link_destinations(&self_hosted, start);
            assert!(calls.contains(&start));
            assert!(calls.iter().all(|&entry| entry <= start));
        }
    }
}

fn darwin_poll_batch_bytes(executable: &Path) -> (Vec<u8>, usize) {
    let image = fs::read(executable).unwrap();
    let prefix: Vec<_> = [0xf100_203f_u32, 0x5400_0183, 0xf102_003f, 0x5400_0148]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let start = image
        .windows(prefix.len())
        .position(|window| window == prefix)
        .unwrap();
    (image, start)
}

fn check_darwin_poll_batch_projection(executable: &Path) {
    use truss::digest::sha256;

    let (image, start) = darwin_poll_batch_bytes(executable);
    let mut table = image[start..start + 64].to_vec();
    let call = 44..48;
    assert_eq!(
        u32::from_le_bytes(table[call.clone()].try_into().unwrap()) >> 26,
        0b100101
    );
    table[call].copy_from_slice(&0x9400_0000_u32.to_le_bytes());
    assert_eq!(
        sha256(&table).to_string(),
        "24d30c1a8aa8b0d86bb5533abb0ed2304d1c2834177e3b7d3d6fc97c9662e962"
    );
}

#[test]
fn self_hosted_tcp_reactor_loopback_on_both_targets() {
    const DARWIN: &str = "aarch64-apple-darwin";
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for target in [DARWIN, LINUX] {
        let package = fixture.0.join(target);
        fs::create_dir(&package).unwrap();
        linux_packages::stage_tcp_reactor(&package, target == LINUX);
        succeed(bounded_output(
            Command::new(&compiler).current_dir(&package).args([
                "lock",
                "--offline",
                "--target",
                target,
            ]),
        ));
        let c0 = package.join("bootstrap");
        let c2 = package.join("self-hosted");
        for (engine, output) in [(compiler.as_path(), &c2), (bootstrap, &c0)] {
            succeed(bounded_output(
                Command::new(engine).current_dir(&package).args([
                    "check",
                    "--locked",
                    "--replay-only",
                    "--target",
                    target,
                ]),
            ));
            succeed(bounded_output(
                Command::new(engine)
                    .current_dir(&package)
                    .args([
                        "build",
                        "--locked",
                        "--replay-only",
                        "--target",
                        target,
                        "-o",
                    ])
                    .arg(output),
            ));
        }
        if target == DARWIN {
            for executable in [&c0, &c2] {
                succeed(bounded_output(&mut Command::new(executable)));
            }
            let report = String::from_utf8(succeed(bounded_output(
                Command::new(bootstrap)
                    .current_dir(&package)
                    .args(["verify", "--host", "--image"])
                    .arg(&c2),
            )))
            .unwrap();
            assert!(report.contains("darwin_poll_batch"), "{report}");
        } else {
            let bootstrap_image = fs::read(c0).unwrap();
            let self_hosted = fs::read(c2).unwrap();
            let bytes = linux_packages::POLL_BATCH_THUNK_BYTES;
            let start = self_hosted.len() - bytes;
            assert_eq!(
                self_hosted[start..],
                bootstrap_image[bootstrap_image.len() - bytes..]
            );
            assert!(branch_link_destinations(&self_hosted, start).contains(&start));
        }
    }
}

#[test]
fn both_compilers_check_the_http_reactor_wake_latch() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for (target, expected) in [
        ("aarch64-apple-darwin", "c2 HTTP reactor passed"),
        (
            "aarch64-unknown-linux-gnu",
            "checked bounded poll batch link and thunk",
        ),
    ] {
        let report = String::from_utf8(succeed(bounded_output_for(
            Command::new("/bin/sh")
                .current_dir(&checkout)
                .arg("library/network/http/server/request-plan/tests/reactor/check.sh")
                .arg(target)
                .arg(bootstrap)
                .arg(&compiler),
            std::time::Duration::from_secs(60),
        )))
        .unwrap();
        assert!(report.contains(expected), "{report}");
    }
}

#[test]
fn self_hosted_linux_process_argument_entry_matches_bootstrap() {
    const LINUX: &str = "aarch64-unknown-linux-gnu";
    const CONTEXT: std::ops::Range<usize> = 176..196;
    const THUNK_BYTES: usize = (2 + 3) * 4;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("process-argv");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"process-argv\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        include_bytes!("../fixtures/linux-argv/main.truss"),
    )
    .unwrap();
    for action in ["lock", "check", "build"] {
        succeed(bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .args([action, "--target", LINUX]),
        ));
    }
    let self_hosted = fs::read(package.join("build").join(LINUX).join("process-argv")).unwrap();
    let image = fixture.0.join("bootstrap-argv");
    succeed(bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .args(["build", "--target", LINUX, "--locked", "-o"])
            .arg(&image),
    ));
    let bootstrap = fs::read(image).unwrap();
    let start = self_hosted.len() - THUNK_BYTES;
    assert_eq!(self_hosted[CONTEXT], bootstrap[CONTEXT]);
    assert_eq!(
        self_hosted[start..],
        bootstrap[bootstrap.len() - THUNK_BYTES..]
    );
    let calls = branch_link_destinations_from(&self_hosted, 212..start);
    assert!(calls.contains(&start));
    assert!(calls.contains(&(start + 8)));
    assert!(
        calls
            .iter()
            .all(|&at| at < start || at == start || at == start + 8)
    );
    let copy_guard = [0xeb02_009f, 0x5400_00e2, 0x3864_7865, 0x3824_7825];
    assert!(
        self_hosted[212..start]
            .windows(16)
            .step_by(4)
            .any(|window| {
                window
                    .chunks_exact(4)
                    .zip(copy_guard)
                    .all(|(bytes, expected)| {
                        u32::from_le_bytes(bytes.try_into().unwrap()) == expected
                    })
            })
    );
}

fn branch_link_destinations(image: &[u8], text_end: usize) -> Vec<usize> {
    branch_link_destinations_from(image, 192..text_end)
}

fn branch_link_destinations_from(image: &[u8], text: std::ops::Range<usize>) -> Vec<usize> {
    let start = text.start;
    image[text]
        .chunks_exact(4)
        .enumerate()
        .filter_map(|(index, bytes)| {
            let word = u32::from_le_bytes(bytes.try_into().unwrap());
            if word >> 26 != 0b100101 {
                return None;
            }
            let displacement = (((word << 6) as i32) >> 6) as isize * 4;
            Some(
                (start + index * 4)
                    .checked_add_signed(displacement)
                    .unwrap(),
            )
        })
        .collect()
}

use std::{fs, path::PathBuf, process::Command};

#[path = "support/linux_packages.rs"]
mod linux_packages;

#[path = "support/package_lock.rs"]
mod package_lock;

const TARGET: &str = "aarch64-unknown-linux-gnu";

const EXIT_ASSEMBLY: &str = ".text\n\
    .globl _main\n\
    helper:\n\
    mov w0, #42\n\
    ret\n\
    _main:\n\
    b helper\n";

struct Fixture(PathBuf);

impl Fixture {
    fn new(name: &str) -> Self {
        let root = std::env::temp_dir().join(format!("truss-elf-{}-{name}", std::process::id()));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    fn assemble(&self, assembly: &str) -> std::process::Output {
        let source = self.0.join("exit.s");
        fs::write(&source, assembly).unwrap();
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("assemble")
            .arg(source)
            .args(["--target", TARGET, "-o"])
            .arg(self.0.join("exit"))
            .output()
            .unwrap()
    }

    fn package(&self, source: &str) {
        fs::write(self.0.join("package.truss"), "package \"exit\" {}\n").unwrap();
        fs::write(self.0.join("main.truss"), source).unwrap();
    }

    fn package_command(&self, command: &str, flags: &[&str]) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg(command)
            .arg(&self.0)
            .args(flags)
            .output()
            .unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn linux_assembly_exports_an_import_free_arm64_executable() {
    let fixture = Fixture::new("layout");
    let output = fixture.assemble(EXIT_ASSEMBLY);
    assert!(output.status.success(), "{output:?}");
    let executable = fixture.0.join("exit");
    let image = fs::read(&executable).unwrap();
    let field16 = |at| u16::from_le_bytes(image[at..at + 2].try_into().unwrap());
    let field32 = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let field64 = |at| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());

    assert_eq!(&image[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(field16(16), 2); // ET_EXEC
    assert_eq!(field16(18), 183); // EM_AARCH64
    assert_eq!((field16(52), field16(54), field16(56)), (64, 56, 2));
    assert_eq!(field64(40), 0); // No section headers.
    let load = field64(32) as usize;
    assert_eq!((field32(load), field32(load + 4)), (1, 5)); // PT_LOAD, PF_R | PF_X
    assert_eq!(field64(load + 8), 0);
    assert_eq!(field64(load + 32), image.len() as u64);
    assert_eq!(field64(load + 40), image.len() as u64);
    let base = field64(load + 16);
    assert_eq!(base % field64(load + 48), 0);
    let stack = load + usize::from(field16(54));
    assert_eq!((field32(stack), field32(stack + 4)), (0x6474_e551, 6)); // PT_GNU_STACK, PF_R | PF_W

    let entry = (field64(24) - base) as usize;
    assert_eq!(entry, stack + 56);
    // The kernel entry calls the nonzero _main offset, then exits with its result.
    assert_eq!(field32(entry), 0x9400_0006);
    assert_eq!(field32(entry + 4), 0xd280_0ba8);
    assert_eq!(field32(entry + 8), 0xd400_0001);
    assert_eq!(field32(entry + 12), 0xd420_0000);
    assert_eq!(field32(entry + 16), 0x5280_0540);
    assert_eq!(field32(entry + 20), 0xd65f_03c0);
    assert_eq!(field32(entry + 24), 0x17ff_fffe);
    assert_eq!(image.len(), entry + 28);
    assert!(fixture.assemble(EXIT_ASSEMBLY).status.success());
    assert_eq!(fs::read(&executable).unwrap(), image);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(&executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_assembly_rejects_darwin_imports() {
    let fixture = Fixture::new("rejection");
    let with_import = ".text\n.globl _main\n_main:\nbl _write\nret\n";
    let output = fixture.assemble(with_import);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("Linux assembly does not support host imports")
    );
    assert!(!fixture.0.join("exit").exists());
}

#[test]
fn linux_package_locks_checks_builds_and_replays_independently() {
    let fixture = Fixture::new("package");
    fixture.package(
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
        }"#,
    );
    let linux = ["--target", TARGET];
    let lock = fixture.0.join("package.lock");
    let output =
        fixture.package_command("lock", &["--offline", "--target", "aarch64-apple-darwin"]);
    assert!(output.status.success(), "{output:?}");
    let mac_pins = fs::read(&lock).unwrap();
    assert!(mac_pins.starts_with(b"truss-bootstrap-lock-v2\ntarget aarch64-apple-darwin\n"));

    let output = fixture.package_command("check", &linux);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("package.lock"));
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &linux);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let linux_pins = package_lock::project(&fixture.0, TARGET);
    assert!(
        linux_pins.starts_with(format!("truss-bootstrap-lock-v2\ntarget {TARGET}\n").as_bytes())
    );
    assert_eq!(
        package_lock::project(&fixture.0, "aarch64-apple-darwin"),
        mac_pins
    );

    let linux_build = fixture.0.join("build").join(TARGET);
    let executable = linux_build.join("exit");
    let image = fs::read(&executable).unwrap();
    assert!(image.starts_with(b"\x7fELF"));
    assert!(linux_build.join(".proof-cache").is_file());
    assert!(!fixture.0.join("build/aarch64-apple-darwin").exists());
    let output = fixture.package_command("build", &["--target", TARGET, "--replay-only"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read(&executable).unwrap(), image);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(&executable).status().unwrap().code(), Some(42));

    fs::write(&lock, &mac_pins).unwrap();
    let output = fixture.package_command("check", &linux);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("missing package lock"));
}

#[test]
fn linux_package_links_scoped_threads_and_checks_their_thunks() {
    let fixture = Fixture::new("scoped-thread");
    fixture.package(include_str!("fixtures/linux-task/main.truss"));
    let linux = ["--target", TARGET];
    for command in ["lock", "build"] {
        let output = fixture.package_command(command, &linux);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let image = fs::read(&executable).unwrap();
    let output = fixture.package_command("build", &["--target", TARGET, "--replay-only"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read(&executable).unwrap(), image);

    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let report = verify(&executable);
    assert!(report.status.success(), "{report:?}");
    assert!(
        String::from_utf8_lossy(&report.stdout).contains("checked scoped thread links and thunks")
    );

    let mut changed = image;
    let clone = changed
        .chunks_exact(4)
        .position(|word| word == 0xd280_1b88u32.to_le_bytes())
        .unwrap();
    changed[4 * clone] ^= 0x20;
    let mutated = fixture.0.join("mutated");
    fs::write(&mutated, changed).unwrap();
    let rejected = verify(&mutated);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("ELF scoped threads thunk changed"));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(&executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_typed_storage_checks_mapping_links_and_failure_thunks() {
    let fixture = Fixture::new("package-storage");
    fixture.package(include_str!("fixtures/linux-storage/main.truss"));
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("checked memory mapping links and thunks")
    );

    let mut image = fs::read(&executable).unwrap();
    let mmap = image.len() - (6 + 3) * 4;
    assert_eq!(
        u32::from_le_bytes(image[mmap..mmap + 4].try_into().unwrap()),
        0x5280_0443
    );
    let candidate = fixture.0.join("changed-mmap");
    image[mmap] ^= 1;
    fs::write(&candidate, image).unwrap();
    let output = verify(&candidate);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("ELF memory mapping thunk"));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_standard_byte_io_has_checked_local_syscalls() {
    let fixture = Fixture::new("package-stdio");
    fixture.package(include_str!("fixtures/linux-stdio/main.truss"));
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("standard byte I/O links and thunks"));

    let image = fs::read(&executable).unwrap();
    let candidate = fixture.0.join("changed-stdio");
    let code = 192;
    let call = image[code..]
        .chunks_exact(4)
        .position(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()) >> 26 == 0b100101)
        .unwrap();
    for (offset, diagnostic) in [
        (code + 4 * call, "ELF standard byte I/O call"),
        (image.len() - 4, "ELF file descriptor I/O thunk"),
    ] {
        let mut changed = image.clone();
        changed[offset] ^= 1;
        fs::write(&candidate, changed).unwrap();
        let output = verify(&candidate);
        assert!(!output.status.success(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "{output:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        use std::io::Write;
        use std::process::Stdio;

        let mut child = Command::new(&executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(&[255]).unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(42));
        assert_eq!(output.stdout, [255]);
        assert_eq!(output.stderr, [255]);

        let output = Command::new(executable)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty() && output.stderr.is_empty());
    }
}

#[test]
fn linux_clock_provider_links_and_verifies_audited_thunks() {
    let fixture = Fixture::new("clock-provider");
    linux_packages::stage_clock(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("linux-clock");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let approved = verify(&executable);
    assert!(approved.status.success(), "{approved:?}");
    let report = String::from_utf8(approved.stdout).unwrap();
    assert!(
        report.contains("checked clock read links and thunks"),
        "{report}"
    );
    assert!(report.contains("Linux clock_gettime"), "{report}");

    let image = fs::read(&executable).unwrap();
    let monotonic = image.len() - (22 + 11) * 4;
    let realtime = image.len() - 11 * 4;
    let syscall_number = monotonic + 5 * 4;
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    assert_eq!(word(syscall_number), 0xd280_0e28);
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..monotonic)
        .step_by(4)
        .find(|&at| word(at) == branch(at, monotonic))
        .unwrap();
    let invalid = fixture.0.join("changed-clock");
    for (at, replacement, diagnostic) in [
        (
            syscall_number,
            word(syscall_number) ^ 1,
            "ELF clock read thunk",
        ),
        (call, branch(call, realtime), "ELF clock read call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    let replay =
        fixture.package_command("build", &["--target", TARGET, "--locked", "--replay-only"]);
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(fs::read(&executable).unwrap(), image);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_regions_provider_links_and_replays() {
    let fixture = Fixture::new("regions-provider");
    linux_packages::stage_regions(&fixture.0);
    let locked = fixture.package_command("lock", &["--target", TARGET, "--offline"]);
    assert!(locked.status.success(), "{locked:?}");
    for command in ["check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET, "--locked"]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let directory = fixture.0.join("build").join(TARGET);
    let executable = directory.join("linux-regions");
    assert!(directory.join(".proof-cache").is_file());
    let image = fs::read(&executable).unwrap();
    let replay =
        fixture.package_command("build", &["--target", TARGET, "--locked", "--replay-only"]);
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(fs::read(&executable).unwrap(), image);

    let verified = fixture.package_command(
        "verify",
        &["--target", TARGET, "--image", executable.to_str().unwrap()],
    );
    assert!(verified.status.success(), "{verified:?}");
    assert!(
        String::from_utf8_lossy(&verified.stdout)
            .contains("checked memory mapping links and thunks")
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_descriptor_io_preserves_calls_and_rejects_mutations() {
    const SOURCE: &str = include_str!("fixtures/linux-fd-io/main.truss");
    let fixture = Fixture::new("descriptor-io");
    fixture.package(SOURCE);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains("checked file descriptor I/O links and thunks"),
        "{report}"
    );
    assert!(report.contains("Linux openat"), "{report}");

    let image = fs::read(&executable).unwrap();
    let start = image.len() - (3 + linux_packages::OPEN_THUNK_WORDS + 3 + 3) * 4;
    let open = start + 3 * 4;
    let close = open + linux_packages::OPEN_THUNK_WORDS * 4;
    let read = close + 3 * 4;
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    for (at, syscall) in [(start, 64), (close, 57), (read, 63)] {
        assert_eq!(
            [word(at), word(at + 4), word(at + 8)],
            [0xd280_0008 | (syscall << 5), 0xd400_0001, 0xd65f_03c0]
        );
    }
    assert_eq!(
        truss::digest::sha256(&image[open..close]).to_string(),
        linux_packages::OPEN_THUNK_DIGEST
    );

    let mutated = fixture.0.join("invalid-fd-image");
    let cloexec = (open..close)
        .step_by(4)
        .find(|&at| word(at) == 0x72a0_0109)
        .unwrap();
    let mut changed = image.clone();
    changed[cloexec..cloexec + 4].copy_from_slice(&(word(cloexec) ^ (8 << 5)).to_le_bytes());
    fs::write(&mutated, changed).unwrap();
    let rejected = verify(&mutated);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("ELF file descriptor I/O thunk"),
        "{rejected:?}"
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let path = fixture.0.join("descriptor.bin");
        fs::write(&path, [11, 22, 33, 44, 55]).unwrap();
        let output = Command::new(&executable)
            .current_dir(&fixture.0)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(42));
        assert_eq!(output.stderr, [77]);
        assert!(output.stdout.is_empty());
        assert_eq!(fs::read(&path).unwrap(), [19, 137, 171, 44, 55]);
    }

    fs::write(
        fixture.0.join("main.truss"),
        SOURCE.replace("\"open_checked\"", "\"open\""),
    )
    .unwrap();
    let rejected = fixture.package_command("check", &["--target", TARGET]);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("Linux packages do not support host I/O")
    );
}

#[test]
fn linux_positioned_file_operations_preserve_abi_and_reject_mutations() {
    let fixture = Fixture::new("positioned-io");
    linux_packages::stage_positioned_io(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-positioned-io");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("Linux pread64 and pwrite64"), "{report}");

    let image = fs::read(&executable).unwrap();
    let thunks = image.len() - 4 * 3 * 4;
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    for (index, number) in [67, 68, 82, 46].into_iter().enumerate() {
        let at = thunks + index * 12;
        // The only register changed before the syscall is x8.
        assert_eq!(
            [word(at), word(at + 4), word(at + 8)],
            [0xd280_0008 | (number << 5), 0xd400_0001, 0xd65f_03c0]
        );
    }
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..thunks)
        .step_by(4)
        .find(|&at| word(at) == branch(at, thunks))
        .unwrap();
    let mutated = fixture.0.join("invalid-positioned-image");
    for (at, replacement, diagnostic) in [
        (thunks, word(thunks) ^ 1, "ELF file descriptor I/O thunk"),
        (
            call,
            branch(call, thunks + 12),
            "ELF file descriptor I/O call",
        ),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&mutated, changed).unwrap();
        let rejected = verify(&mutated);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let path = fixture.0.join("positioned.bin");
        fs::write(&path, [11, 22, 33, 44, 55, 66]).unwrap();
        let status = Command::new(executable)
            .current_dir(&fixture.0)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
        assert_eq!(fs::read(&path).unwrap(), [11, 22, 33, 101, 102]);
    }
}

#[test]
fn linux_file_metadata_and_directory_batches_are_checked() {
    let fixture = Fixture::new("file-metadata");
    linux_packages::stage_file_metadata(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-file-metadata");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("Linux fstat writes the ARM64 128-byte stat layout"),
        "{report}"
    );
    assert!(
        report.contains("Linux getdents64 honors the submitted mutable span up to INT_MAX"),
        "{report}"
    );

    let image = fs::read(&executable).unwrap();
    // Independently assemble the syscall adapters as ARM64 instructions.
    let expected: [u32; 17] = [
        0xf81f0fe1, 0xd2800a08, 0xd4000001, 0xf84107e1, 0xb50000a0, 0xb9401029, 0xf940182a,
        0x79000829, 0xf900302a, 0xd65f03c0, 0xd35ffc49, 0xb5000089, 0xd28007a8, 0xd4000001,
        0xd65f03c0, 0x928002a0, 0xd65f03c0,
    ];
    let thunks = image.len() - 4 * expected.len();
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    assert_eq!(
        (thunks..image.len())
            .step_by(4)
            .map(word)
            .collect::<Vec<_>>(),
        expected
    );
    let directory = thunks + 40;
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..thunks)
        .step_by(4)
        .find(|&at| word(at) == branch(at, directory))
        .unwrap();
    let mutated = fixture.0.join("mutated-metadata");
    for (at, replacement, diagnostic) in [
        (
            thunks + 20,
            word(thunks + 20) ^ 0x400,
            "ELF file descriptor I/O thunk",
        ),
        (
            directory,
            word(directory) ^ 0x400,
            "ELF file descriptor I/O thunk",
        ),
        (call, branch(call, thunks), "ELF file descriptor I/O call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&mutated, changed).unwrap();
        let rejected = verify(&mutated);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        linux_packages::prepare_file_metadata(&fixture.0);
        let status = Command::new(executable)
            .current_dir(&fixture.0)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
    }

    // The fixture selects a provider with Linux variants.
    let lock = fixture.0.join("package.lock");
    let linux_pins = fs::read(&lock).unwrap();
    let locked = fixture.package_command("lock", &[]);
    assert!(!locked.status.success(), "{locked:?}");
    assert!(
        String::from_utf8_lossy(&locked.stderr).contains(
            "truss/io/regular-files/system has no package variant for aarch64-apple-darwin"
        ),
        "{locked:?}"
    );
    assert_eq!(fs::read(lock).unwrap(), linux_pins);
}

#[test]
fn linux_file_publication_is_checked() {
    let fixture = Fixture::new("file-publication");
    linux_packages::stage_file_publication(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-file-publication");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked file publication links and thunks"),
        "{report}"
    );
    assert!(report.contains("renameat2 with flags zero"), "{report}");

    // AArch64 instruction words independently assembled with LLVM.
    let publication = [
        // renameat2
        0xaa0103e3, 0xaa0003e1, 0x92800c60, 0xaa0003e2, 0xd2800004, 0xd2802288, 0xd4000001,
        0xd65f03c0, // unlinkat
        0xaa0003e1, 0x92800c60, 0x52800002, 0xd2800468, 0xd4000001, 0xd65f03c0,
        // mkdirat
        0x7107fc3f, 0x540000e8, 0x2a0103e2, 0xaa0003e1, 0x92800c60, 0xd2800448, 0xd4000001,
        0xd65f03c0, 0x928002a0, 0xd65f03c0, // fchmod
        0x7107fc3f, 0x54000088, 0xd2800688, 0xd4000001, 0xd65f03c0, 0x928002a0, 0xd65f03c0,
    ];
    let image = fs::read(&executable).unwrap();
    let rename = image.len() - 4 * publication.len();
    let open_at = rename - 4 * (linux_packages::OPEN_THUNK_WORDS + 3 + 3);
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let words = |start, end| (start..end).step_by(4).map(word).collect::<Vec<_>>();
    let open_end = open_at + 4 * linux_packages::OPEN_THUNK_WORDS;
    assert_eq!(
        truss::digest::sha256(&image[open_at..open_end]).to_string(),
        linux_packages::OPEN_THUNK_DIGEST
    );
    let exclusive = (open_at..open_end)
        .step_by(4)
        .find(|&at| word(at) == 0x5280_1842)
        .unwrap();
    let follow_read = (open_at..open_end)
        .step_by(4)
        .find(|&at| word(at) == 0x5280_0089)
        .unwrap();
    assert_eq!(words(rename, image.len()), publication);

    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..open_at - 12)
        .step_by(4)
        .find(|&at| word(at) == branch(at, rename))
        .unwrap();
    let invalid = fixture.0.join("changed-publication");
    for (at, replacement, diagnostic) in [
        (
            exclusive,
            word(exclusive) ^ 0x1000,
            "ELF file descriptor I/O thunk",
        ),
        (
            follow_read,
            word(follow_read) ^ 0x40,
            "ELF file descriptor I/O thunk",
        ),
        (
            rename + 16,
            word(rename + 16) ^ 0x20,
            "ELF file publication thunk",
        ),
        (call, branch(call, rename + 32), "ELF file publication call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let status = Command::new(executable)
            .current_dir(&fixture.0)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
        linux_packages::check_file_publication(&fixture.0);
    }
}

#[test]
fn linux_process_run_checks_launch_wait_and_linked_code() {
    use truss::digest::sha256;

    let fixture = Fixture::new("process-run");
    linux_packages::stage_process_run(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-process-run");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked process run entry, links, and thunk"),
        "{report}"
    );
    assert!(
        report.contains("closes the private failure pipe on successful execve"),
        "{report}"
    );

    let image = fs::read(&executable).unwrap();
    let run = image.len() - 116 * 4;
    // Pin all of the instructions using the independently LLVM-assembled reference.
    assert_eq!(
        sha256(&image[run..]).to_string(),
        "c6656361c528c5e58121a0861b3708b1f17125b49b31c91ef74f61b6cdfe30b5"
    );
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let find = |encoded| {
        (run..image.len())
            .step_by(4)
            .find(|&at| word(at) == encoded)
            .unwrap()
    };
    let call = (212..run)
        .step_by(4)
        .find(|&at| word(at) == branch(at, run))
        .unwrap();
    let close_on_exec = find(0x52a0_0101); // mov w1, #0x80000
    let wait = find(0xd280_2088); // mov x8, #260 (wait4)
    let invalid = fixture.0.join("changed-process-run");
    for (at, replacement, diagnostic) in [
        (192, word(192) ^ 1, "ELF process argument entry"),
        (
            close_on_exec,
            word(close_on_exec) ^ 0x100,
            "ELF process run thunk",
        ),
        (wait, word(wait) ^ 0x20, "ELF process run thunk"),
        (call, branch(call, run + 4), "ELF process run call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_process_run(&executable, &fixture.0);
}

#[test]
fn linux_compiler_files_check_descriptor_paths_and_locks() {
    use truss::digest::sha256;

    let fixture = Fixture::new("compiler-files");
    linux_packages::stage_compiler_files(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-compiler-files");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("Linux flock supplies blocking advisory locking"),
        "{report}"
    );
    assert!(
        report.contains("checked workspace descriptor path link and thunk"),
        "{report}"
    );

    let image = fs::read(&executable).unwrap();
    let path = image.len() - 60 * 4;
    let open = path - (linux_packages::OPEN_THUNK_WORDS + 3) * 4;
    let close = path - 3 * 4;
    // Both thunks must match the independently LLVM-assembled reference.
    assert_eq!(
        sha256(&image[path..]).to_string(),
        "6135f375100e1f25507d2e5e6919edb372abb392ba9aeeea44595c3909983061"
    );
    assert_eq!(
        sha256(&image[open..close]).to_string(),
        linux_packages::OPEN_THUNK_DIGEST
    );
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let find = |start, end, encoded| {
        (start..end)
            .step_by(4)
            .find(|&at| word(at) == encoded)
            .unwrap()
    };
    let flock = find(open, close, 0xd280_0408); // mov x8, #32
    let readlink = find(path, image.len(), 0xd280_09c8); // mov x8, #78
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..open)
        .step_by(4)
        .find(|&at| word(at) == branch(at, path))
        .unwrap();
    let invalid = fixture.0.join("changed-compiler-files");
    for (at, replacement, diagnostic) in [
        (flock, word(flock) ^ 0x20, "ELF file descriptor I/O thunk"),
        (readlink, word(readlink) ^ 0x20, "ELF descriptor path thunk"),
        (call, branch(call, path + 4), "ELF descriptor path call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let output = verify(&invalid);
        assert!(!output.status.success(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "{output:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_compiler_files(&executable, &fixture.0);
}

#[test]
fn linux_image_identity_is_checked_against_linked_bytes() {
    use truss::digest::sha256;

    let fixture = Fixture::new("image-identity");
    linux_packages::stage_image_identity(&fixture.0);
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-image-identity");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked the final 16-byte SHA-256 image identity"),
        "{report}"
    );

    let image = fs::read(&executable).unwrap();
    let identity = image.len() - 16;
    let thunk = identity - 11 * 4;
    assert_eq!(
        &image[identity..],
        &sha256(&image[..identity]).as_bytes()[..16]
    );
    // Pin the copy thunk against its independently assembled ARM64 instructions.
    let expected = [
        0xf100403f, 0x54000103, 0x10000129, 0xa9402d2a, 0xaa0b0149, 0xb4000089, 0xa9002c0a,
        0xd2800020, 0xd65f03c0, 0xd2800000, 0xd65f03c0,
    ];
    let words = image[thunk..identity]
        .chunks_exact(4)
        .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()))
        .collect::<Vec<_>>();
    assert_eq!(words, expected);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_image_identity(&executable);

    let invalid = fixture.0.join("changed-image-identity");
    let mut bad_identity = image.clone();
    bad_identity[identity] ^= 1;
    fs::write(&invalid, bad_identity).unwrap();
    let rejected = verify(&invalid);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("ELF image identity does not match"),
        "{rejected:?}"
    );
    let mut changed = image.clone();
    changed[thunk + 8] ^= 0x20;
    let honest_digest = sha256(&changed[..identity]);
    changed[identity..].copy_from_slice(&honest_digest.as_bytes()[..16]);
    fs::write(&invalid, changed).unwrap();
    let rejected = verify(&invalid);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("ELF image identity thunk changed"),
        "{rejected:?}"
    );

    let source_path = fixture.0.join("main.truss");
    let source = fs::read_to_string(&source_path).unwrap();
    fs::write(source_path, source.replace("42", "43")).unwrap();
    for command in ["lock", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let rebuilt = fs::read(executable).unwrap();
    assert_ne!(&image[identity..], &rebuilt[rebuilt.len() - 16..]);
}

#[test]
fn linux_files_provider_replays_and_checks_stable_thunks() {
    let fixture = Fixture::new("linux-files");
    linux_packages::stage_files(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    let built =
        fixture.package_command("build", &["--locked", "--replay-only", "--target", TARGET]);
    assert!(built.status.success(), "{built:?}");
    let executable = fixture.0.join("build").join(TARGET).join("linux-files");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked stable-file pread64 failure normalization"),
        "{report}"
    );
    let mut image = fs::read(&executable).unwrap();
    let start = image.len() - 20;
    // The reviewed pread64 adapter preserves a successful count and replaces
    // a negative result with the model's all-ones sentinel.
    let expected = [0xd2800868, 0xd4000001, 0xf100001f, 0xda9fa000, 0xd65f03c0];
    let words = image[start..]
        .chunks_exact(4)
        .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()))
        .collect::<Vec<_>>();
    assert_eq!(words, expected);
    image[start + 12] ^= 1;
    let mutated = fixture.0.join("raw-stable-thunk");
    fs::write(&mutated, image).unwrap();
    let rejected = verify(&mutated);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("ELF file descriptor I/O thunk"),
        "{rejected:?}"
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_files(&executable, &fixture.0);

    linux_packages::stage_raw_stable_pread(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    let unsafe_route = fixture.package_command("check", &["--target", TARGET]);
    assert!(!unsafe_route.status.success(), "{unsafe_route:?}");
    assert!(
        String::from_utf8_lossy(&unsafe_route.stderr)
            .contains("a stable Linux file read requires linux_stable_read_at"),
        "{unsafe_route:?}"
    );
}

#[test]
fn linux_tcp_provider_replays_and_checks_socket_thunks() {
    use truss::digest::sha256;

    let fixture = Fixture::new("linux-tcp");
    linux_packages::stage_tcp(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    let built =
        fixture.package_command("build", &["--locked", "--replay-only", "--target", TARGET]);
    assert!(built.status.success(), "{built:?}");
    let executable = fixture.0.join("build").join(TARGET).join("linux-tcp");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked TCP socket links and thunks"),
        "{report}"
    );
    assert!(
        report.contains("suppresses send SIGPIPE for MSG_NOSIGNAL"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - 304;
    // Pin every adapter against the independent LLVM assembly reference.
    assert_eq!(
        sha256(&image[start..]).to_string(),
        "1b0957384121695cdd973f12d285d67a7ad3bd5537aecf553fbd5bed018273a2"
    );
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let find = |encoded| {
        (start..image.len())
            .step_by(4)
            .find(|&at| word(at) == encoded)
            .unwrap()
    };
    let signal = find(0xd2880003); // mov x3, #0x4000 (MSG_NOSIGNAL)
    let poll = find(0xd2800928); // mov x8, #73 (ppoll)
    let branch = |from, to| 0x9400_0000_u32 | ((to - from) / 4) as u32;
    let call = (192..start)
        .step_by(4)
        .find(|&at| word(at) == branch(at, signal))
        .unwrap();
    let invalid = fixture.0.join("mutated-tcp");
    for (at, replacement, diagnostic) in [
        (signal, 0xd2800003, "ELF TCP thunk"),
        (poll, word(poll) ^ 0x20, "ELF TCP thunk"),
        (call, branch(call, start), "ELF TCP call"),
    ] {
        let mut changed = image.clone();
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
}

#[test]
fn linux_entropy_provider_replays_and_checks_kernel_thunk() {
    use truss::digest::sha256;

    let fixture = Fixture::new("linux-entropy");
    linux_packages::stage_entropy(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    let built =
        fixture.package_command("build", &["--locked", "--replay-only", "--target", TARGET]);
    assert!(built.status.success(), "{built:?}");
    let executable = fixture.0.join("build").join(TARGET).join("linux-entropy");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked bounded kernel entropy link and thunk"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - 60;
    assert_eq!(
        sha256(&image[start..]).to_string(),
        "2b0b9e59e964f76c45a9725d424a79e7269f94af147d9610d30f492a487e6d10"
    );
    let invalid = fixture.0.join("mutated-entropy");
    for (word, replacement) in [
        (4, 0xd280_0082_u32), // Replace flags zero with GRND_INSECURE.
        (9, 0x5280_0000_u32), // Return success without checking the exact count.
    ] {
        let mut changed = image.clone();
        let at = start + 4 * word;
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("ELF entropy thunk"),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn linux_pipe_provider_checks_bounded_pipe_io_and_sigpipe() {
    use truss::digest::sha256;

    const PIPE_WAIT_SYSCALL_WORD: usize = 35;
    const PIPE_THUNK_DIGEST: &str =
        "ed35f1088e49737e29b265a2e4369a5c9591532bacb9909d12ce3ab4332d0d8f";

    let fixture = Fixture::new("linux-pipe");
    linux_packages::stage_pipe(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    for action in ["check", "build"] {
        let result =
            fixture.package_command(action, &["--locked", "--replay-only", "--target", TARGET]);
        assert!(result.status.success(), "{action}: {result:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("linux-pipe");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked nonblocking pipe link and thunks"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - linux_packages::PIPE_THUNK_BYTES;
    assert_eq!(sha256(&image[start..]).to_string(), PIPE_THUNK_DIGEST);

    let invalid = fixture.0.join("mutated-pipe");
    for (word, replacement) in [
        (1, 0xd503_201f_u32),                      // Omit O_CLOEXEC from pipe2.
        (PIPE_WAIT_SYSCALL_WORD, 0xd503_201f_u32), // Skip SIGPIPE consumption.
    ] {
        let mut changed = image.clone();
        let at = start + 4 * word;
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("ELF pipe thunk"),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn linux_process_workers_check_fork_wait_and_termination_thunks() {
    use truss::digest::sha256;

    let fixture = Fixture::new("linux-process-workers");
    linux_packages::stage_process_workers(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    for action in ["check", "build"] {
        let result =
            fixture.package_command(action, &["--locked", "--replay-only", "--target", TARGET]);
        assert!(result.status.success(), "{action}: {result:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-process-workers");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked process worker links and thunks"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - linux_packages::WORKER_THUNK_BYTES;
    assert_eq!(
        sha256(&image[start..]).to_string(),
        "1b85eb286e67ec06c19ff339d7b4a8dfb2c195c6ee6f3c08477fa44396a7ad67"
    );
    let [fork, _, _, _, _, mask, pending, _] = linux_packages::WORKER_THUNK_OFFSETS;
    let invalid = fixture.0.join("mutated-workers");
    for (offset, replacement) in [
        (fork, 0xd280_2220_u32),         // Add CLONE_VM to the fork flags.
        (mask + 12, 0xd280_0020_u32),    // Use Linux SIG_UNBLOCK instead of SIG_BLOCK.
        (pending + 28, 0xd503_201f_u32), // Omit the termination mask filter.
    ] {
        let mut changed = image.clone();
        let at = start + offset;
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("ELF process worker thunk"),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn linux_rooted_files_check_descriptor_relative_thunks() {
    use truss::digest::sha256;

    let fixture = Fixture::new("linux-rooted-files");
    linux_packages::stage_rooted_files(&fixture.0);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    for action in ["check", "build"] {
        let result =
            fixture.package_command(action, &["--locked", "--replay-only", "--target", TARGET]);
        assert!(result.status.success(), "{action}: {result:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("linux-rooted-files");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked descriptor-relative rooted file links and thunks"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - linux_packages::ROOTED_THUNK_BYTES;
    assert_eq!(
        sha256(&image[start..]).to_string(),
        "041cdbcd79efbc07991d161f7c084d9b6114d1cf69de90c6ef03463155c3f33a"
    );
    let [open, rename, unlink] = linux_packages::ROOTED_THUNK_OFFSETS;
    let invalid = fixture.0.join("mutated-rooted");
    for (offset, replacement) in [
        (open + 4, 0x5288_0009_u32), // Remove O_NOFOLLOW from the directory flag shape.
        (rename + 8, 0x5280_0002_u32), // Use descriptor zero for the destination directory.
        (unlink + 8, 0x5280_4002_u32), // Enable AT_REMOVEDIR.
    ] {
        let mut changed = image.clone();
        let at = start + offset;
        changed[at..at + 4].copy_from_slice(&replacement.to_le_bytes());
        fs::write(&invalid, changed).unwrap();
        let rejected = verify(&invalid);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("ELF rooted file thunk"),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux_packages::check_rooted_files(&executable, &fixture.0);
}

#[test]
fn linux_poll_batch_checks_bounded_rows() {
    use truss::digest::sha256;

    let fixture = Fixture::new("linux-poll-batch");
    linux_packages::stage_poll_batch(&fixture.0, true);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    for action in ["check", "build"] {
        let result =
            fixture.package_command(action, &["--locked", "--replay-only", "--target", TARGET]);
        assert!(result.status.success(), "{action}: {result:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("poll-batch");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let checked = verify(&executable);
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked bounded poll batch link and thunk"),
        "{report}"
    );
    let image = fs::read(&executable).unwrap();
    let start = image.len() - linux_packages::POLL_BATCH_THUNK_BYTES;
    assert_eq!(
        sha256(&image[start..]).to_string(),
        "7828f9eaf84058d048fad31936322cbfaf422a883cb9376b6dba60d3cccdded1"
    );
    let candidate = fixture.0.join("mutated-poll-batch");
    for word in [3, 5, 7, 9] {
        let mut changed = image.clone();
        let at = start + 4 * word;
        changed[at..at + 4].copy_from_slice(&0xd503_201f_u32.to_le_bytes());
        fs::write(&candidate, changed).unwrap();
        let rejected = verify(&candidate);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("ELF poll batch thunk"),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn linux_tcp_reactor_replays_and_uses_batch_poll() {
    let fixture = Fixture::new("linux-tcp-reactor");
    linux_packages::stage_tcp_reactor(&fixture.0, true);
    let locked = fixture.package_command("lock", &["--offline", "--target", TARGET]);
    assert!(locked.status.success(), "{locked:?}");
    for action in ["check", "build"] {
        let result =
            fixture.package_command(action, &["--locked", "--replay-only", "--target", TARGET]);
        assert!(result.status.success(), "{action}: {result:?}");
    }
    let executable = fixture
        .0
        .join("build")
        .join(TARGET)
        .join("tcp-reactor-loopback");
    let checked = fixture.package_command(
        "verify",
        &["--target", TARGET, "--image", executable.to_str().unwrap()],
    );
    assert!(checked.status.success(), "{checked:?}");
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("checked bounded poll batch link and thunk"),
        "{report}"
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn linux_process_argument_entry_and_bounded_copy_are_checked() {
    let fixture = Fixture::new("process-argv");
    fixture.package(include_str!("fixtures/linux-argv/main.truss"));
    for command in ["lock", "check", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains("checked process argument entry and links"),
        "{report}"
    );

    let image = fs::read(&executable).unwrap();
    let argc_thunk = image.len() - (2 + 3) * 4;
    let argv_offset = argc_thunk + 3 * 4;
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    assert_eq!(word(176), 0xf940_03e9); // Read argc from the initial stack word.
    assert_eq!(word(176 + 4), 0x9100_23ea); // argv begins one word above it.
    assert_eq!(word(176 + 2 * 4), 0xa9bf_2be9); // Reserve aligned space for the snapshot.
    assert_eq!(word(176 + 4 * 4), 0xd51b_d049); // Install the thread's context pointer.
    assert_eq!(word(argc_thunk), 0xd53b_d040); // argc getter reads that pointer.
    assert_eq!(word(argv_offset), 0x9100_2000); // argv getter selects the second slot.

    let guard = (212..argc_thunk - 12)
        .step_by(4)
        .find(|&at| {
            word(at) == 0xeb02_009f
                && word(at + 4) == 0x5400_00e2
                && word(at + 8) == 0x3864_7865
                && word(at + 12) == 0x3824_7825
        })
        .unwrap();
    let mutated = fixture.0.join("invalid-argv-image");
    for (at, expected) in [
        (176 + 4 * 4, "ELF process argument entry"),
        (argv_offset, "ELF process argument thunk"),
        (guard + 4, "ELF text instruction changed"),
    ] {
        let mut changed = image.clone();
        changed[at] ^= 1;
        fs::write(&mutated, changed).unwrap();
        let rejected = verify(&mutated);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(expected),
            "{rejected:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let output = Command::new(executable)
            .args(["robot", ""])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(42));
        assert_eq!(output.stderr, [65]);
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn linux_verify_checks_the_linked_package_and_rejects_mutations() {
    let fixture = Fixture::new("verify");
    fixture.package("function answer() -> UInt8 { 42 }\nfunction main() -> UInt8 { answer() }");
    for command in ["lock", "build"] {
        let output = fixture.package_command(command, &["--target", TARGET]);
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let executable = fixture.0.join("build").join(TARGET).join("exit");
    let verify = |path: &std::path::Path| {
        fixture.package_command(
            "verify",
            &["--target", TARGET, "--image", path.to_str().unwrap()],
        )
    };
    let output = verify(&executable);
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("verified statically linked ARM64 ELF image"));
    assert!(report.contains(&format!("target {TARGET}")));
    assert!(report.contains("source ") && report.contains("lock ") && report.contains("image "));

    let image = fs::read(&executable).unwrap();
    let candidate = fixture.0.join("mutated");
    let entry = 64 + 2 * 56;
    for (offset, mask, diagnostic) in [
        (18, 1, "ELF64 header"),
        (56, 1, "ELF64 header"),
        (24, 4, "ELF entry point"),
        (68, 2, "ELF load segment"),
        (96, 1, "ELF load segment"),
        (124, 1, "ELF stack segment"),
        (entry, 1, "ELF entry branch"),
        (entry + 4, 1, "ELF exit sequence"),
        (entry + 16, 1, "ELF text instruction"),
    ] {
        let mut mutated = image.clone();
        mutated[offset] ^= mask;
        fs::write(&candidate, mutated).unwrap();
        let output = verify(&candidate);
        assert!(
            !output.status.success(),
            "mutation at {offset:#x}: {output:?}"
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "mutation at {offset:#x}: {output:?}"
        );
    }
    fs::write(&candidate, &image[..image.len() - 1]).unwrap();
    let output = verify(&candidate);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("ELF load segment"));

    let output = fixture.package_command(
        "verify",
        &[
            "--target",
            TARGET,
            "--image",
            executable.to_str().unwrap(),
            "--host",
        ],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("Linux verification requires the complete import-free image")
    );

    fixture.package("function answer() -> UInt8 { 43 }\nfunction main() -> UInt8 { answer() }");
    let output = verify(&executable);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("ELF text instruction"));
}

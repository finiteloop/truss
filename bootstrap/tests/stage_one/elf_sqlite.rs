use super::*;
use std::os::unix::fs::PermissionsExt;
use truss::digest::{Digest, sha256};

#[test]
fn self_hosted_linux_sqlite_candidate_uses_locked_package_and_private_startup() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("sqlite");
    stage_sqlite_version_probe(&package);
    let output = fixture.0.join("candidate");
    let compile = |mode: Option<&str>| {
        bounded_output(
            Command::new(&compiler)
                .arg("linux-sqlite-candidate")
                .arg(&package)
                .arg(&output)
                .args(mode),
        )
    };
    succeed(compile(None));
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o111,
        0
    );
    let image = fs::read(&output).unwrap();
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    assert_eq!(image.len(), 3 * 65536);
    let interpreter = b"/lib/ld-linux-aarch64.so.1\0";
    assert_eq!(&image[512..512 + interpreter.len()], interpreter);
    assert_eq!(
        [
            word(576),
            word(580),
            word(584),
            word(588),
            word(592),
            word(596),
            word(600)
        ],
        [
            0xf940_03e9,
            0x9100_23ea,
            0x9000_010b,
            0xa900_2969,
            0x8b09_0d4c,
            0x9100_218c,
            0xf900_096c
        ],
    );
    let image_base = 0x400000;
    assert_eq!(word(64 + 4 * 56 + 16), image_base + 2 * 65536);
    assert_eq!(word(64 + 4 * 56 + 4), 6); // Startup data is RW.
    assert_eq!(word(64 + 7 * 56 + 16), image_base + 65536); // Only GOT is in RELRO.
    assert_eq!(word(65536 + 24), 51); // DT_RPATH points directly to $ORIGIN.
    assert_eq!(
        &image[65536 + 256..65536 + 315],
        b"\0sqlite3_libversion_number\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0"
    );
    let text_end = word(64 + 2 * 56 + 32) as usize;
    assert_eq!(
        [word(text_end - 12), word(text_end - 8), word(text_end - 4)],
        [0x9000_0090, 0xf941_4210, 0xd61f_0200],
    );
    let lock_path = package.join("package.lock");
    assert_eq!(
        &image[65536 + 704..65536 + 736],
        selected_lock_digest(&package, "aarch64-unknown-linux-gnu").as_bytes()
    );
    assert_eq!(&image[65536 + 672..65536 + 704], &[0; 32]);
    assert_eq!(&image[65536 + 736..65536 + 768], &[0; 32]);
    succeed(compile(Some("--replay-only")));
    assert_eq!(fs::read(&output).unwrap(), image);

    for engine in [compiler.as_path(), Path::new(env!("CARGO_BIN_EXE_truss"))] {
        let denied = fixture.0.join("not-ordinary-elf");
        let result = bounded_output(
            Command::new(engine)
                .args([
                    "build",
                    "--offline",
                    "--locked",
                    "--target",
                    "aarch64-unknown-linux-gnu",
                    "-o",
                ])
                .arg(&denied)
                .arg(&package),
        );
        assert!(!result.status.success());
        assert!(!denied.exists());
    }
    fs::write(lock_path, b"unexpected lock").unwrap();
    assert!(!compile(None).status.success());
    assert_eq!(fs::read(output).unwrap(), image);
}

fn selected_lock_digest(package: &Path, target: &str) -> Digest {
    sha256(&package_lock::project(package, target))
}

fn stage_sqlite_version_probe(package: &Path) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux-sqlite-dynamic");
    let store = package.join("packages/test/linux-sqlite-dynamic");
    let contract = store.join("1.0.0");
    let provider = store.join("host/1.0.0");
    for (from, to, files) in [
        (
            source.clone(),
            package,
            &["main.truss", "package.truss", "package.lock"][..],
        ),
        (
            source.join("contract"),
            contract.as_path(),
            &["package.proof", "package.truss", "sqlite_probe.truss"][..],
        ),
        (
            source.join("host"),
            provider.as_path(),
            &["package.proof", "package.truss", "sqlite_probe_host.truss"][..],
        ),
    ] {
        fs::create_dir_all(to).unwrap();
        for file in files {
            fs::copy(from.join(file), to.join(file)).unwrap();
        }
    }
}

#[test]
fn self_hosted_amd64_native_candidate_emits_unsealed_locked_scope() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("sqlite-amd64");
    stage_sqlite_version_probe(&package);
    let output = fixture.0.join("raw-candidate");
    let compile = |profile: &str, mode: Option<&str>| {
        let mut command = Command::new(&compiler);
        command
            .env("PATH", "/nonexistent")
            .args(["linux-amd64-native-candidate", profile])
            .arg(&package)
            .arg(&output)
            .args(mode);
        bounded_output(&mut command)
    };
    succeed(compile("sqlite-probe", None));
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o111,
        0
    );
    let image = fs::read(&output).unwrap();
    assert_eq!(image.len(), 2 * 65536);
    assert_eq!(&image[18..20], &[62, 0]); // EM_X86_64.
    let pins = 65536 + 0x2a0;
    assert_eq!(&image[pins..pins + 32], &[0; 32]);
    assert_eq!(
        &image[pins + 32..pins + 64],
        selected_lock_digest(&package, "x86_64-unknown-linux-gnu").as_bytes()
    );
    assert_eq!(&image[pins + 64..pins + 96], &[0; 32]);
    assert_ne!(&image[pins + 96..pins + 128], &[0; 32]);
    succeed(compile("sqlite-probe", Some("--replay-only")));
    assert_eq!(fs::read(&output).unwrap(), image);
    assert!(!compile("unapproved-profile", None).status.success());
    fs::write(package.join("package.lock"), b"stale amd64 lock").unwrap();
    assert!(!compile("sqlite-probe", None).status.success());
    assert_eq!(fs::read(&output).unwrap(), image);
}

#[test]
fn self_hosted_linux_sqlite_lifecycle_preserves_import_order_and_owner_rejection() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("bootstrap/tests/fixtures/linux-sqlite-lifecycle");
    let native = checkout.join("library/database/sqlite/native");
    let package = fixture.0.join("sqlite-lifecycle");
    fs::create_dir(&package).unwrap();
    for file in ["package.truss", "package.lock"] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies_for_target(&package, "aarch64-unknown-linux-gnu");
    let main = package.join("main.truss");
    fs::copy(native.join("tests/prepare-lifecycle/main.truss"), &main).unwrap();
    let output = fixture.0.join("lifecycle-candidate");
    let candidate = || {
        bounded_output(
            Command::new(&compiler)
                .arg("linux-sqlite-lifecycle-candidate")
                .arg(&package)
                .arg(&output),
        )
    };
    succeed(candidate());
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o111,
        0
    );
    let image = fs::read(&output).unwrap();
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let double = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    let page = 65536;
    let text_end = word(64 + 2 * 56 + 32) as usize;
    assert!(text_end < page);
    assert_eq!(&image[page + 0x100..page + 0x100 + 102],
        b"\0sqlite3_open_v2\0sqlite3_prepare_v2\0sqlite3_finalize\0sqlite3_close_v2\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0");
    let first_thunk = text_end - 48;
    for (index, name) in [1, 17, 36, 53].into_iter().enumerate() {
        let at = first_thunk + 12 * index;
        let adrp = word(at);
        assert_eq!(adrp & 0x9f00_001f, 0x9000_0010);
        let pages = (((adrp >> 5) & 0x7_ffff) * 4 + ((adrp >> 29) & 3)) as usize;
        assert_eq!((at / 4096 + pages) * 4096, page);
        assert_eq!(word(at + 4), 0xf941_ca10 + (index as u32) * 1024);
        assert_eq!(word(at + 8), 0xd61f_0200);
        assert_eq!(word(page + 0x200 + 24 * (index + 1)), name);
        assert_eq!(
            double(page + 0x320 + 24 * index),
            0x410390 + 8 * index as u64
        );
        assert_eq!(
            double(page + 0x328 + 24 * index),
            ((index as u64 + 1) << 32) | 1025
        );
    }
    assert_eq!(&image[page + 0x3c0..page + 0x3e0], &[0; 32]);
    assert_eq!(
        &image[page + 0x3e0..page + 0x400],
        selected_lock_digest(&package, "aarch64-unknown-linux-gnu").as_bytes()
    );

    for engine in [bootstrap, compiler.as_path()] {
        let denied = fixture.0.join("static-sqlite");
        let result = bounded_output(
            Command::new(engine)
                .args([
                    "build",
                    "--offline",
                    "--locked",
                    "--target",
                    "aarch64-unknown-linux-gnu",
                    "-o",
                ])
                .arg(&denied)
                .arg(&package),
        );
        assert!(!result.status.success());
        assert!(!denied.exists());
    }
    fs::copy(native.join("tests/close-before-finalize/main.truss"), main).unwrap();
    succeed(bounded_output(
        Command::new(&compiler)
            .args(["lock", "--offline", "--target", "aarch64-unknown-linux-gnu"])
            .arg(&package),
    ));
    let rejected = candidate();
    assert!(!rejected.status.success());
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(diagnostic.contains("type"), "{diagnostic}");
    assert_eq!(fs::read(output).unwrap(), image);
}

#[test]
fn self_hosted_linux_sqlite_query_links_only_typed_profile_and_locked_source() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("bootstrap/tests/fixtures/linux-sqlite-query");
    let package = fixture.0.join("sqlite-query");
    fs::create_dir_all(&package).unwrap();
    for file in ["main.truss", "package.truss", "package.lock"] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies_for_target(&package, "aarch64-unknown-linux-gnu");
    let output = fixture.0.join("query-candidate");
    let run_candidate = |profile| {
        bounded_output(
            Command::new(&compiler)
                .arg(profile)
                .arg(&package)
                .arg(&output),
        )
    };
    succeed(run_candidate("linux-sqlite-query-candidate"));
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o111,
        0
    );
    let image = fs::read(&output).unwrap();
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let double = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    let page = 65536;
    assert_eq!(double(page + 16 * 8 + 8), 17 * 24); // DT_RELASZ
    let segment_end = word(64 + 2 * 56 + 32) as usize;
    assert!(segment_end < page);
    let first_thunk = segment_end - 17 * 12;
    let mut seen = [false; 17];
    for at in (620..first_thunk).step_by(4) {
        let branch = word(at);
        if branch & 0xfe00_0000 == 0x9400_0000 {
            let destination = at + (branch & 0x01ff_ffff) as usize * 4;
            if (first_thunk..segment_end).contains(&destination)
                && (destination - first_thunk) % 12 == 0
            {
                seen[(destination - first_thunk) / 12] = true;
            }
        }
    }
    assert!(seen.into_iter().all(|called| called));
    for index in 0..17 {
        let at = first_thunk + 12 * index;
        assert_eq!(word(at + 4), 0xf944_0210 + index as u32 * 1024);
        assert_eq!(word(at + 8), 0xd61f_0200);
        let relocation = page + 0x660 + 24 * index;
        assert_eq!(double(relocation), 0x410800 + 8 * index as u64);
        assert_eq!(double(relocation + 8), ((index as u64 + 1) << 32) | 1025);
    }
    assert_eq!(
        &image[page + 0x100 + 312..page + 0x100 + 325],
        b"sqlite3_open\0"
    );
    assert_eq!(
        &image[page + 0x8c0..page + 0x8e0],
        selected_lock_digest(&package, "aarch64-unknown-linux-gnu").as_bytes()
    );
    assert_eq!(&image[page + 0x8a0..page + 0x8c0], &[0; 32]);
    assert!(
        !run_candidate("linux-sqlite-lifecycle-candidate")
            .status
            .success()
    );
    assert_eq!(fs::read(output).unwrap(), image);
}

#[test]
fn self_hosted_linux_sqlite_shared_and_tool_bind_only_scoped_host_calls() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let library = checkout.join("library");
    let shared = fixture.0.join("sqlite-shared");
    let tool = fixture.0.join("sqlite-tool");
    for package in [&shared, &tool] {
        fs::create_dir(package).unwrap();
    }
    let shared_source = checkout.join("bootstrap/tests/fixtures/linux-sqlite-shared");
    let tool_source = checkout.join("programs/sqlite-tool");
    for file in ["package.truss", "package.lock"] {
        fs::copy(shared_source.join(file), shared.join(file)).unwrap();
        fs::copy(tool_source.join(file), tool.join(file)).unwrap();
    }
    compiler_package::copy_dependencies_for_target(&shared, "aarch64-unknown-linux-gnu");
    compiler_package::copy_dependencies_for_target(&tool, "aarch64-unknown-linux-gnu");
    fs::copy(shared_source.join("main.truss"), shared.join("main.truss")).unwrap();
    fs::copy(
        library.join("database/sql/tests/driver/expect.truss"),
        shared.join("expect.truss"),
    )
    .unwrap();
    for file in ["main.truss", "store.truss"] {
        fs::copy(tool_source.join(file), tool.join(file)).unwrap();
    }
    let candidate = |profile, package: &Path, output: &Path| {
        bounded_output(
            Command::new(&compiler)
                .arg(profile)
                .arg(package)
                .arg(output),
        )
    };
    let shared_output = fixture.0.join("shared-candidate");
    succeed(candidate(
        "linux-sqlite-shared-candidate",
        &shared,
        &shared_output,
    ));
    let shared_image = fs::read(shared_output).unwrap();
    let decode =
        |image: &[u8], at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let data = 2 * 65536;
    assert_eq!(shared_image.len(), 4 * 65536);
    assert_eq!(decode(&shared_image, 64 + 3 * 56 + 8), data as u32);
    assert_eq!(decode(&shared_image, data + 16 * 8 + 8), 18 * 24);
    assert_eq!(
        &shared_image[data + 256 + 325..data + 256 + 348],
        b"sqlite3_get_autocommit\0"
    );
    let shared_end = decode(&shared_image, 64 + 2 * 56 + 32) as usize;
    assert_eq!(decode(&shared_image, shared_end - 32), 0xd280_1bc8); // mmap syscall.
    assert_eq!(decode(&shared_image, shared_end - 12), 0xd280_1ae8); // munmap syscall.

    // A shared caller may reach only the open and close operations. The
    // checked link profile still carries the same pinned import table.
    fs::write(
        shared.join("main.truss"),
        r#"function main() -> UInt8 imports D = Sql effects { host_io } {
    match D.open(&"sqlite-small.db\0") {
        Success(owner) => { D.close(owner); 0 },
        Error(_) => 1,
    }
}
"#,
    )
    .unwrap();
    succeed(bounded_output(
        Command::new(&compiler)
            .args(["lock", "--offline", "--target", "aarch64-unknown-linux-gnu"])
            .arg(&shared),
    ));
    let small_output = fixture.0.join("shared-small-candidate");
    succeed(candidate(
        "linux-sqlite-shared-candidate",
        &shared,
        &small_output,
    ));
    let small_image = fs::read(&small_output).unwrap();
    assert_eq!(small_image.len(), shared_image.len());
    assert_eq!(decode(&small_image, data + 16 * 8 + 8), 18 * 24);
    assert!((decode(&small_image, 64 + 2 * 56 + 32) as usize) < shared_end);

    let tool_output = fixture.0.join("tool-candidate");
    succeed(candidate(
        "linux-sqlite-tool-candidate",
        &tool,
        &tool_output,
    ));
    assert_eq!(
        fs::metadata(&tool_output).unwrap().permissions().mode() & 0o111,
        0
    );
    let tool_image = fs::read(&tool_output).unwrap();
    let end = decode(&tool_image, 64 + 2 * 56 + 32) as usize;
    assert_eq!(
        [
            decode(&tool_image, end - 12),
            decode(&tool_image, end - 8),
            decode(&tool_image, end - 4)
        ],
        [0xd280_0808, 0xd400_0001, 0xd65f_03c0]
    );
    let path = tool.join("main.truss");
    let source = fs::read_to_string(&path).unwrap().replace(
        "    let result = run_entry_command()",
        "    F.remove(&\"forbidden\\0\");\n    let result = run_entry_command()",
    );
    fs::write(&path, source).unwrap();
    succeed(bounded_output(
        Command::new(&compiler)
            .args(["lock", "--offline", "--target", "aarch64-unknown-linux-gnu"])
            .arg(&tool),
    ));
    let rejected = candidate("linux-sqlite-tool-candidate", &tool, &tool_output);
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("rejected a reachable host operation")
    );
    assert_eq!(fs::read(tool_output).unwrap(), tool_image);
}

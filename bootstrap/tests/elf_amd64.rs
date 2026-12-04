use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

#[path = "support/package_lock.rs"]
mod package_lock;

const TARGET: &str = "x86_64-unknown-linux-gnu";
const LOCK: &str = "package.lock";
const TEXT: usize = 194;

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let sequence = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "truss-amd64-{}-{nonce}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn package(&self, name: &str) -> PathBuf {
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
        let fixtures = checkout.join("tests/fixtures");
        let source = match name {
            "regions" | "file-publication" | "positioned-io" | "files" | "argv" | "process-run"
            | "image-identity" => fixtures.join(format!("linux-{name}")),
            _ => fixtures.join("linux-amd64").join(name),
        };
        let path = self.0.join(name);
        fs::create_dir(&path).unwrap();
        for file in ["main.truss", "package.truss", LOCK] {
            fs::copy(source.join(file), path.join(file)).unwrap();
        }
        if matches!(
            name,
            "bytes"
                | "regions"
                | "regular"
                | "file-publication"
                | "files"
                | "process-run"
                | "owned-aggregates"
        ) {
            fetch_fixture(&path);
        }
        if matches!(name, "indirect" | "mutable-loan" | "positioned-io") {
            success(
                Command::new("cp")
                    .arg("-R")
                    .arg(source.join("packages"))
                    .arg(&path),
            );
        }
        path
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn truss(command: &str, package: &Path) -> Command {
    let mut run = Command::new(env!("CARGO_BIN_EXE_truss"));
    run.arg(command).arg("--target").arg(TARGET).arg(package);
    run
}

fn fetch_fixture(package: &Path) {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    success(
        truss("fetch", package)
            .env("TRUSS_LIBRARY_ROOT", checkout)
            .args(["--offline", "--locked"]),
    );
}

fn success(command: &mut Command) -> Output {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn calls(image: &[u8]) -> impl Iterator<Item = (usize, usize)> {
    (TEXT..image.len() - 4).filter_map(|site| {
        if image[site] != 0xe8 {
            return None;
        }
        let displacement = i32::from_le_bytes(image[site + 1..site + 5].try_into().unwrap());
        let target = (site + 5).checked_add_signed(displacement as isize)?;
        Some((site, target))
    })
}

#[test]
fn amd64_source_locks_checks_builds_replays_and_rejects_link_changes() {
    let fixture = Fixture::new();
    for name in ["exit", "stdio"] {
        let package = fixture.package(name);
        let lock = fs::read(package.join(LOCK)).unwrap();
        success(truss("lock", &package).arg("--offline"));
        assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
        success(truss("check", &package).args(["--offline", "--locked"]));
        success(truss("build", &package).args(["--offline", "--locked"]));
        success(truss("check", &package).args(["--offline", "--locked", "--replay-only"]));
        success(truss("build", &package).args(["--offline", "--locked", "--replay-only"]));
        let path = package
            .join("build")
            .join(TARGET)
            .join(format!("amd64-{name}"));
        let image = fs::read(&path).unwrap();
        let report = success(truss("verify", &package).arg("--image").arg(&path));
        assert!(
            String::from_utf8_lossy(&report.stdout).contains("verified complete amd64 ELF image")
        );
        assert_eq!(&image[16..20], &[2, 0, 62, 0]);
        assert_eq!(image[56], 2);
        assert_eq!(image[68], 5); // RX loader segment.
        assert_eq!(image[124], 6); // RW, nonexecutable stack.
        assert!(
            !package
                .join("package.x86_64-unknown-linux-gnu.lock")
                .exists()
        );
        if name == "exit" {
            let arm64 = "aarch64-unknown-linux-gnu";
            for command in ["lock", "build"] {
                success(
                    Command::new(env!("CARGO_BIN_EXE_truss"))
                        .arg(command)
                        .args(["--offline", "--target", arm64])
                        .arg(&package),
                );
            }
            assert_eq!(package_lock::project(&package, TARGET), lock);
            let arm64_image =
                fs::read(package.join("build").join(arm64).join("amd64-exit")).unwrap();
            assert_eq!(&arm64_image[18..20], &[183, 0]);
            assert_eq!(fs::read(&path).unwrap(), image);
        }

        let mut mutations = vec![18, 68, 124, 179, 186, 194];
        if name == "stdio" {
            let read_thunk = image.len() - 17 - 24;
            let first_io_call = (194..read_thunk)
                .find(|&at| {
                    let delta = i32::from_le_bytes(image[at + 1..at + 5].try_into().unwrap());
                    matches!(image[at], 0xe8)
                        && at as i64 + 5 + i64::from(delta) == read_thunk as i64
                })
                .unwrap();
            mutations.extend([first_io_call + 1, read_thunk + 2, image.len() - 1]);
        }
        let changed = package.join("mutated.elf");
        for offset in mutations {
            let mut copy = image.clone();
            copy[offset] ^= 1;
            fs::write(&changed, copy).unwrap();
            let result = truss("verify", &package)
                .arg("--image")
                .arg(&changed)
                .output()
                .unwrap();
            assert!(!result.status.success(), "accepted mutation at {offset:#x}");
        }

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            if name == "exit" {
                assert_eq!(Command::new(&path).status().unwrap().code(), Some(42));
            } else {
                for (input, expected, diagnostic) in [
                    (&b"A\0BC99"[..], &b"A\0BC"[..], &b"!"[..]),
                    (&b"xy"[..], &b"xy"[..], &b"!"[..]),
                    (&b""[..], &b""[..], &b""[..]),
                ] {
                    let input_path = package.join("stdin");
                    fs::write(&input_path, input).unwrap();
                    let response = Command::new(&path)
                        .stdin(fs::File::open(input_path).unwrap())
                        .output()
                        .unwrap();
                    assert_eq!(response.status.code(), Some(42));
                    assert_eq!(response.stdout, expected);
                    assert_eq!(response.stderr, diagnostic);
                }
            }
        }
    }
}

#[test]
fn amd64_unsupported_source_does_not_replace_an_existing_image() {
    let fixture = Fixture::new();
    let package = fixture.package("exit");
    success(truss("build", &package).args(["--offline", "--locked"]));
    let path = package.join("build").join(TARGET).join("amd64-exit");
    let image = fs::read(&path).unwrap();
    fs::write(
        package.join("main.truss"),
        "function helper(input: Storage<ByteRegion>) -> Storage<ByteRegion> { input }\n\
         function main() -> UInt8 { 42 }\n",
    )
    .unwrap();
    success(truss("lock", &package).arg("--offline"));
    for command in ["check", "build"] {
        let result = truss(command, &package)
            .args(["--offline", "--locked"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert!(
            diagnostic.contains("amd64 call ABI for helper"),
            "{diagnostic}"
        );
    }
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_borrowed_slice_results_replay_and_run() {
    let fixture = Fixture::new();
    let package = fixture.package("borrowed-result");
    success(truss("build", &package).args(["--offline", "--locked"]));
    let image = package
        .join("build")
        .join(TARGET)
        .join("amd64-borrowed-result");
    let original = fs::read(&image).unwrap();
    success(truss("build", &package).args(["--offline", "--locked", "--replay-only"]));
    assert_eq!(fs::read(&image).unwrap(), original);
    success(truss("verify", &package).arg("--image").arg(&image));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
}

#[test]
fn amd64_locked_bytes_provider_replays_and_rejects_local_call_redirection() {
    let fixture = Fixture::new();
    let package = fixture.package("bytes");
    for dependency in ["memory/bytes/1.0.0", "memory/bytes/inline/1.0.0"] {
        assert!(
            package
                .join("packages/truss")
                .join(dependency)
                .join("package.proof")
                .is_file()
        );
    }
    let lock = fs::read(package.join(LOCK)).unwrap();
    success(truss("lock", &package).arg("--offline"));
    assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
    for command in ["check", "build"] {
        success(truss(command, &package).args(["--offline", "--locked"]));
        success(truss(command, &package).args(["--offline", "--locked", "--replay-only"]));
    }
    let path = package.join("build").join(TARGET).join("amd64-bytes");
    success(truss("verify", &package).arg("--image").arg(&path));

    const PROLOGUE: [u8; 4] = [0x55, 0x48, 0x89, 0xe5];
    let image = fs::read(&path).unwrap();
    let calls: Vec<_> = calls(&image)
        .filter(|&(_, target)| {
            target >= TEXT && image.get(target..target.saturating_add(4)) == Some(&PROLOGUE)
        })
        .collect();
    let (site, expected) = calls[0];
    let new_target = calls
        .iter()
        .find(|(_, target)| *target != expected)
        .unwrap()
        .1;
    let mut redirected = image.clone();
    let delta = i32::try_from(new_target as i64 - (site + 5) as i64).unwrap();
    redirected[site + 1..site + 5].copy_from_slice(&delta.to_le_bytes());
    let changed = package.join("redirected.elf");
    fs::write(&changed, redirected).unwrap();
    let failure = truss("verify", &package)
        .arg("--image")
        .arg(&changed)
        .output()
        .unwrap();
    assert!(!failure.status.success());
    assert!(String::from_utf8_lossy(&failure.stderr).contains("changed amd64 call destination"));

    let provider = package.join("packages/truss/memory/bytes/inline/1.0.0/package.proof");
    let mut changed_proof = fs::read(&provider).unwrap();
    changed_proof.push(b'\n');
    fs::write(provider, changed_proof).unwrap();
    let failure = truss("build", &package)
        .args(["--offline", "--locked", "--replay-only"])
        .output()
        .unwrap();
    assert!(!failure.status.success());
    assert_eq!(fs::read(&path).unwrap(), image);

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    for (input, expected, diagnostic) in [
        (&b"A\0BC99"[..], &b"A\0BC"[..], &b"!"[..]),
        (&b"xy"[..], &b"xy"[..], &b""[..]),
        (&b""[..], &b""[..], &b""[..]),
    ] {
        let input_path = package.join("stdin");
        fs::write(&input_path, input).unwrap();
        let response = Command::new(&path)
            .stdin(fs::File::open(input_path).unwrap())
            .output()
            .unwrap();
        assert_eq!(response.status.code(), Some(42));
        assert_eq!(response.stdout, expected);
        assert_eq!(response.stderr, diagnostic);
    }
}

#[test]
fn amd64_indirect_records_verify_destination_storage_and_replay() {
    let fixture = Fixture::new();
    let package = fixture.package("indirect");
    let path = locked_fixture_image(&package, "amd64-indirect");
    let image = fs::read(&path).unwrap();

    // Four explicit words plus the hidden pointer round up to a 48-byte
    // outgoing area. Its first word names the disjoint scratch after it.
    const SETUP: &[u8] = &[
        0x48, 0x8d, 0x84, 0x24, 48, 0, 0, 0, // lea rax, [rsp + 48]
        0x48, 0x89, 0x84, 0x24, 0, 0, 0, 0, // mov [rsp], rax
    ];
    let (site, callee) = calls(&image)
        .find(|&(call, target)| {
            image.get(call - SETUP.len()..call) == Some(SETUP)
                && image.get(target..target.saturating_add(4)) == Some(&[0x55, 0x48, 0x89, 0xe5])
        })
        .expect("an indirect call with four explicit argument words");
    assert_eq!(
        &image[site + 5..site + 12],
        &[0x48, 0x81, 0xc4, 48, 0, 0, 0]
    );
    assert_eq!(
        &image[callee + 11..callee + 18],
        &[0x48, 0x8b, 0x85, 24, 0, 0, 0]
    );

    let mut overlap = image.clone();
    overlap[site - SETUP.len() + 4] = 8;
    reject_image(&package, overlap, "changed amd64 program text");
    let mut first_argument = image.clone();
    first_argument[callee + 14] = 16;
    reject_image(&package, first_argument, "changed amd64 program text");

    const OUTPUT: &[u8] = &[
        0x4c, 0x8b, 0x95, 16, 0, 0, 0, // mov r10, [rbp + 16]
        0x48, 0x8b, 0x84, 0x24, 0, 0, 0, 0, // mov rax, [rsp]
        0x49, 0x89, 0x82, 0, 0, 0, 0, // mov [r10], rax
    ];
    let output = callee
        + image[callee..]
            .windows(OUTPUT.len())
            .position(|bytes| bytes == OUTPUT)
            .expect("an exact callee result copy");
    let mut bad_result_store = image.clone();
    bad_result_store[output + OUTPUT.len() - 4] = 8;
    reject_image(&package, bad_result_store, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let mut code = fs::read_to_string(&source).unwrap();
    code.push_str(
        "\nfunction excessive_arguments(a: Nine, b: Nine, c: Nine, d: Nine, e: Nine, \
         f: Nine, g: Nine, h: Nine, i: Nine) -> UnsignedWord { i.i }\n",
    );
    fs::write(source, code).unwrap();
    let rejected = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("a function may declare up to eight parameters")
    );
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_mutable_wide_record_loan_replays_and_checks_bounded_projection() {
    let fixture = Fixture::new();
    let package = fixture.package("mutable-loan");
    let path = locked_fixture_image(&package, "amd64-mutable-loan");
    let image = fs::read(&path).unwrap();

    // A borrowed record's field view reads the owner address from the loan
    // slot. It passes the checked extent as the second word of the slice.
    const ADDRESS: &[u8] = &[0x4c, 0x8b, 0x95]; // mov r10, [rbp + disp32]
    const VIEW: &[u8] = &[
        0x4c, 0x89, 0xd0, // mov rax, r10
        0xba, 104, 0, 0, 0, // mov edx, 104
        0x48, 0x89, 0x84, 0x24, 0, 0, 0, 0, // mov [rsp], rax
        0x48, 0x89, 0x94, 0x24, 8, 0, 0, 0, // mov [rsp + 8], rdx
    ];
    let projection = image
        .windows(7 + VIEW.len())
        .position(|bytes| bytes.starts_with(ADDRESS) && &bytes[7..] == VIEW)
        .expect("a borrowed field projected as a mutable 104-byte slice");
    let mut pointer_slot = image.clone();
    pointer_slot[projection + 1] = 0x8d; // Address the loan slot itself.
    reject_image(&package, pointer_slot, "changed amd64 program text");
    let mut extent = image.clone();
    extent[projection + 11] = 96;
    reject_image(&package, extent, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let code = fs::read_to_string(&source).unwrap();
    let bad_loan = code.replace(
        "C.amend(&mutable state, &[77, 99])",
        "C.amend(&state, &[77, 99])",
    );
    assert_ne!(code, bad_loan);
    fs::write(source, bad_loan).unwrap();
    let rejected = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(diagnostic.contains("expected RecordRef") && diagnostic.contains("mutable: true"));
    assert!(diagnostic.contains("got RecordRef") && diagnostic.contains("mutable: false"));
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_typed_sequences_scale_offsets_and_keep_element_counts() {
    let fixture = Fixture::new();
    let package = fixture.package("typed-sequence");
    let path = locked_fixture_image(&package, "amd64-typed-sequence");
    let image = fs::read(&path).unwrap();

    // The index must use element scale and the load must preserve the width.
    for (opcode, field) in [
        (&[0x0f, 0xb7, 0x04, 0x41][..], 3), // movzx eax, word [rcx + rax * 2]
        (&[0x8b, 0x04, 0x81][..], 2),       // mov eax, dword [rcx + rax * 4]
        (&[0x48, 0x8b, 0x04, 0xc1][..], 3), // mov rax, qword [rcx + rax * 8]
        (&[0x48, 0x6b, 0xc0, 24][..], 3),   // imul rax, rax, 24-byte record stride
    ] {
        let at = image[TEXT..]
            .windows(opcode.len())
            .position(|bytes| bytes == opcode)
            .expect("a scaled load for the element width")
            + TEXT;
        let mut altered = image.clone();
        altered[at + field] ^= 0x40; // change the scale or stride
        reject_image(&package, altered, "changed amd64 program text");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_unsigned_bitwise_replays_and_checks_guard_and_width() {
    let fixture = Fixture::new();
    let package = fixture.package("bitwise");
    let path = locked_fixture_image(&package, "amd64-bitwise");
    let image = fs::read(&path).unwrap();

    const WIDTH: &[u8] = &[0x48, 0x83, 0xf8, 32, 0x0f, 0x83]; // cmp rax, 32; jae
    const SHIFT: &[u8] = &[0x48, 0x91, 0x48, 0xd3]; // xchg rax, rcx; shift rax, cl
    let site = |operation| {
        image
            .windows(15)
            .position(|bytes| {
                bytes.starts_with(WIDTH) && &bytes[10..14] == SHIFT && bytes[14] == operation
            })
            .expect("a checked UInt32 shift of the selected kind")
    };
    let right = site(0xe8); // shr rax, cl
    let left = site(0xe0); // shl rax, cl
    let distance = i32::from_le_bytes(image[right + 6..right + 10].try_into().unwrap());
    let trap = (right + 10).checked_add_signed(distance as isize).unwrap();
    assert_eq!(&image[trap..trap + 2], &[0x0f, 0x0b]);
    assert_eq!(&image[left + 15..left + 17], &[0x89, 0xc0]); // clear high 32 bits

    let mut count = image.clone();
    count[right + 5] = 0x87; // Permit shift by exactly the width.
    reject_image(&package, count, "changed amd64 program text");
    let mut signed = image.clone();
    signed[right + 14] = 0xf8; // Arithmetic right shift.
    reject_image(&package, signed, "changed amd64 program text");
    let mut truncation = image.clone();
    truncation[left + 15..left + 17].fill(0x90);
    reject_image(&package, truncation, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let code = fs::read_to_string(&source).unwrap();
    let wide = code.replace("shift_right(value, count)", "shift_right(value, 32)");
    assert_ne!(code, wide);
    fs::write(source, wide).unwrap();
    let invalid = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!invalid.status.success());
    assert!(
        String::from_utf8_lossy(&invalid.stderr)
            .contains("cannot prove shift count is less than the width")
    );
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_signed_integers_replay_and_verify_signed_division_and_comparison() {
    let fixture = Fixture::new();
    let package = fixture.package("signed-integer");
    let path = locked_fixture_image(&package, "amd64-signed-integer");
    let image = fs::read(&path).unwrap();
    for (opcode, index, replacement) in [
        (&[0x48, 0x99, 0x48, 0xf7, 0xf9][..], 4, 0xf1), // signed idiv -> unsigned div
        (&[0x48, 0x39, 0xc1, 0x0f, 0x9c, 0xc0][..], 4, 0x92), // signed setl -> unsigned setb
        (&[0x48, 0x0f, 0xbf, 0xc0, 0x48, 0xd3, 0xf8][..], 6, 0xe8), // sar -> shr
    ] {
        let at = image[TEXT..]
            .windows(opcode.len())
            .position(|bytes| bytes == opcode)
            .expect("a signed operation")
            + TEXT;
        let mut altered = image.clone();
        altered[at + index] = replacement;
        reject_image(&package, altered, "changed amd64 program text");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_compact_records_replay_value_calls_and_field_writes() {
    let fixture = Fixture::new();
    let package = fixture.package("compact-records");
    let path = locked_fixture_image(&package, "amd64-compact-records");
    let image = fs::read(&path).unwrap();

    // The six- and seven-word argument records, two surrounding scalars and
    // result pointer occupy sixteen words in the caller's outgoing area.
    const SETUP: &[u8] = &[
        0x48, 0x8d, 0x84, 0x24, 128, 0, 0, 0, // lea rax, [rsp + 128]
        0x48, 0x89, 0x84, 0x24, 0, 0, 0, 0, // mov [rsp], rax
    ];
    let (site, callee) = calls(&image)
        .find(|&(call, target)| {
            image.get(call - SETUP.len()..call) == Some(SETUP)
                && image.get(target..target.saturating_add(4)) == Some(&[0x55, 0x48, 0x89, 0xe5])
        })
        .expect("indirect call with fifteen explicit argument words");
    assert_eq!(
        &image[callee + 11..callee + 18],
        &[0x48, 0x8b, 0x85, 24, 0, 0, 0]
    );
    let mut overlap = image.clone();
    overlap[site - SETUP.len() + 4] = 120;
    reject_image(&package, overlap, "changed amd64 program text");

    // An exclusive field write has no hidden result pointer. Resolve the
    // address from the local pointer slot, then store the first scalar lane.
    const LOAN: &[u8] = &[0x4c, 0x8b, 0x95]; // mov r10, [rbp + disp32]
    const WRITE: &[u8] = &[
        0x4d, 0x8d, 0x92, 8, 0, 0, 0, // lea r10, [r10 + 8] (link.exports)
        0x49, 0x89, 0x82, 0, 0, 0, 0, // mov [r10], rax
    ];
    let field = image
        .windows(7 + WRITE.len())
        .position(|bytes| bytes.starts_with(LOAN) && &bytes[7..] == WRITE)
        .expect("scalar field write through an exclusive loan");
    let mut shifted = image.clone();
    shifted[field + 10] = 16;
    reject_image(&package, shifted, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let code = fs::read_to_string(&source).unwrap();
    let invalid = format!(
        "{code}\nfunction cannot_write(link: &MachoLinkEdit) -> () effects {{ read(link) }} {{ link.exports = 8; }}\n"
    );
    fs::write(source, invalid).unwrap();
    let rejected = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("cannot_write: assignment or exclusive borrow requires a mutable record")
    );
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_owned_aggregates_replay_exact_active_payload_and_release() {
    let fixture = Fixture::new();
    let package = fixture.package("owned-aggregates");
    let path = locked_fixture_image(&package, "amd64-owned-aggregates");
    let image = fs::read(&path).unwrap();

    // The available installation binds seven words from its eight-word
    // tagged scrutinee. Word zero belongs only to the checked tag branch.
    const SELECT: &[u8] = &[0x4c, 0x39, 0xd0, 0x0f, 0x85]; // cmp rax, r10; jne
    let selected = image
        .windows(9 + 7 * 15)
        .position(|bytes| {
            bytes.starts_with(SELECT)
                && bytes[9..].chunks_exact(15).enumerate().all(|(lane, copy)| {
                    copy[..8] == [0x48, 0x8b, 0x84, 0x24, 8 * (lane as u8 + 1), 0, 0, 0]
                        && copy[8..11] == [0x48, 0x89, 0x85]
                })
        })
        .expect("a checked tag and all seven active payload words");
    let arm = selected + 9 + 7 * 15;
    assert_eq!(&image[arm..arm + 7], &[0x48, 0x81, 0xc4, 64, 0, 0, 0]);
    let distance = i32::from_le_bytes(image[selected + 5..selected + 9].try_into().unwrap());
    assert!(
        (selected + 9)
            .checked_add_signed(distance as isize)
            .unwrap()
            > arm
    );

    let mut wrong_tag = image.clone();
    wrong_tag[selected + 4] = 0x84;
    reject_image(&package, wrong_tag, "changed amd64 program text");
    let mut wrong_payload = image.clone();
    wrong_payload[selected + 9 + 6 * 15 + 4] = 48;
    reject_image(&package, wrong_payload, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let code = fs::read_to_string(&source).unwrap();
    for (valid, invalid, diagnostic) in [
        (
            "    Memory.release(image)",
            "    Memory.release(image)\n    Memory.release(built.image)",
            "owned field may have already moved",
        ),
        (
            "Available(installed) => Available(installed)",
            "Available(_) => Rejected(19)",
            "match variant Available cannot discard an owned resource",
        ),
    ] {
        let changed = code.replace(valid, invalid);
        assert_ne!(code, changed);
        fs::write(&source, changed).unwrap();
        let rejected = truss("build", &package)
            .args(["--offline", "--locked"])
            .output()
            .unwrap();
        assert!(!rejected.status.success());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains(diagnostic));
        assert_eq!(fs::read(&path).unwrap(), image);
    }
}

#[test]
fn amd64_integer_storage_replays_capacity_guards_and_owned_payloads() {
    let fixture = Fixture::new();
    let package = fixture.package("owned-storage");
    let path = locked_fixture_image(&package, "amd64-owned-storage");
    let image = fs::read(&path).unwrap();
    for opcode in [
        &[0x48, 0x6b, 0xf8, 8][..], // imul rdi, rax, 8 (mapping extent)
        &[0x48, 0x6b, 0xf1, 8][..], // imul rsi, rcx, 8 (release extent)
    ] {
        let at = image[TEXT..]
            .windows(opcode.len())
            .position(|bytes| bytes == opcode)
            .expect("an exact word storage host extent")
            + TEXT;
        let mut changed = image.clone();
        changed[at + opcode.len() - 1] = 1;
        reject_image(&package, changed, "changed amd64 program text");
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_exclusive_directory_links_interrupt_retry_and_failure_cleanup() {
    let fixture = Fixture::new();
    let package = fixture.package("exclusive-directory");
    let path = locked_fixture_image(&package, "amd64-exclusive-directory");
    let image = fs::read(&path).unwrap();
    let thunk = image.len() - 120;
    assert!(calls(&image).any(|(_, target)| target == thunk));
    for changed_at in [77, 90] {
        let mut altered = image.clone();
        assert_ne!(altered[thunk + changed_at], 0);
        altered[thunk + changed_at] = 0;
        reject_image(
            &package,
            altered,
            "changed amd64 OpenLockedDirectory syscall thunk",
        );
    }
}

#[test]
fn amd64_flat_record_storage_replays_bounded_lanes_and_transfer_stride() {
    let fixture = Fixture::new();
    let package = fixture.package("record-storage");
    let path = locked_fixture_image(&package, "amd64-record-storage");
    let image = fs::read(&path).unwrap();

    const INIT: &[u8] = &[0x4d, 0x39, 0xcb, 0x0f, 0x83]; // cmp r11, r9; jae
    const TRANSFER: &[u8] = &[
        0x4c, 0x6b, 0xd9, 24, // imul r11, rcx, 24 (one three-word record)
        0x4c, 0x01, 0xdf, // add rdi, r11 (destination offset)
    ];
    const COPY_LANES: &[u8] = &[
        0x48, 0x6b, 0xca, 3, // imul rcx, rdx, 3 (live record count to words)
        0xfc, 0xf3, 0x48, 0xa5, // cld; rep movsq
    ];
    const RELEASE: &[u8] = &[
        0x48, 0x89, 0xc7, // mov rdi, rax (mapping base)
        0x48, 0x6b, 0xf1, 24,   // imul rsi, rcx, 24 (capacity to bytes)
        0xe8, // call Unmap
    ];
    let initialize = image
        .windows(INIT.len())
        .position(|bytes| bytes == INIT)
        .unwrap();
    let transfer = image
        .windows(TRANSFER.len())
        .position(|bytes| bytes == TRANSFER)
        .unwrap();
    assert!(
        image[transfer..transfer + 40]
            .windows(COPY_LANES.len())
            .any(|bytes| bytes == COPY_LANES)
    );
    let release = image
        .windows(RELEASE.len())
        .position(|bytes| bytes == RELEASE)
        .unwrap();

    for (offset, replacement) in [
        (initialize + 4, 0x87),
        (transfer + 3, 16),
        (release + 6, 16),
    ] {
        let mut changed = image.clone();
        changed[offset] = replacement;
        reject_image(&package, changed, "changed amd64 program text");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    const WIDE_INDEX: &[u8] = &[
        0x48, 0x6b, 0xc0, 64, // imul rax, rax, 64 (one eight-word record)
        0x4c, 0x8d, 0x14, 0x01, // lea r10, [rcx + rax]
    ];
    let wide = image
        .windows(WIDE_INDEX.len())
        .position(|bytes| bytes == WIDE_INDEX)
        .unwrap();
    let guard = wide - 9;
    assert_eq!(&image[guard..guard + 5], &[0x48, 0x39, 0xd0, 0x0f, 0x83]);
    for (offset, replacement) in [(guard + 4, 0x87), (wide + 3, 56)] {
        let mut changed = image.clone();
        changed[offset] = replacement;
        reject_image(&package, changed, "changed amd64 program text");
    }
}

#[test]
fn amd64_inline_record_arrays_replay_checked_typed_fields() {
    let fixture = Fixture::new();
    let package = fixture.package("inline-record-array");
    let path = locked_fixture_image(&package, "amd64-inline-record-array");
    let image = fs::read(&path).unwrap();
    const STORE: &[u8] = &[0x66, 0x89, 0x84, 0x24, 10, 0, 0, 0]; // Store element 1 of Compact.values.
    let at = image[TEXT..]
        .windows(STORE.len())
        .position(|bytes| bytes == STORE)
        .expect("a packed signed 16-bit array element")
        + TEXT;
    let mut changed = image;
    changed[at + 4] = 16; // Redirect the element into the adjacent record field.
    reject_image(&package, changed, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_large_frames_probe_every_page_and_keep_borrowed_temporaries() {
    let fixture = Fixture::new();
    let package = fixture.package("large-frame");
    let path = locked_fixture_image(&package, "amd64-large-frame");
    let image = fs::read(&path).unwrap();
    const PROBE: &[u8] = &[
        0x48, 0x81, 0xec, 0, 0x10, 0, 0, // sub rsp, 4096
        0x48, 0xc7, 0x04, 0x24, 0, 0, 0, 0, // mov qword [rsp], 0
        0x41, 0xff, 0xcb, 0x75, 0xec, // dec r11d; jnz probe
    ];
    let at = image[TEXT..]
        .windows(PROBE.len())
        .position(|bytes| bytes == PROBE)
        .expect("a stack probe loop")
        + TEXT;
    let largest = image[TEXT..]
        .windows(PROBE.len() + 6)
        .filter(|bytes| bytes.starts_with(&[0x41, 0xbb]) && &bytes[6..] == PROBE)
        .map(|bytes| u32::from_le_bytes(bytes[2..6].try_into().unwrap()))
        .max()
        .unwrap();
    assert!(largest >= 837);
    let mut changed = image;
    changed[at + 4] = 0x20; // skip every other page
    reject_image(&package, changed, "changed amd64 program text");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_checked_integer_replays_outcome_tags_and_keeps_operand_traps() {
    let fixture = Fixture::new();
    let package = fixture.package("checked-integer");
    let path = locked_fixture_image(&package, "amd64-checked-integer");
    let image = fs::read(&path).unwrap();

    const FIT_U8: &[u8] = &[
        0x49, 0xba, 255, 0, 0, 0, 0, 0, 0, 0, // mov r10, 255
        0x4c, 0x39, 0xd0, // cmp rax, r10
        0x0f, 0x87, // ja
    ];
    const OVERFLOW: &[u8] = &[0xba, 0, 0, 0, 0, 0xb8, 1, 0, 0, 0];
    const ZERO: &[u8] = &[0xba, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0];
    const RANGE: &[u8] = &[0xba, 2, 0, 0, 0, 0xb8, 1, 0, 0, 0];
    let branch_target = |disp| {
        let delta = i32::from_le_bytes(image[disp..disp + 4].try_into().unwrap());
        (disp + 4).checked_add_signed(delta as isize).unwrap()
    };
    let mut fits = image
        .windows(FIT_U8.len())
        .enumerate()
        .filter(|&(_, bytes)| bytes == FIT_U8)
        .map(|(at, _)| at + FIT_U8.len());
    // guarded_add first performs a trapping cast on its operand, then a
    // recoverable width check on the result. Their targets must stay distinct.
    let cast = fits.next().expect("the operand cast guard");
    let checked = fits.next().expect("the arithmetic width guard");
    let trap = branch_target(cast);
    let overflow = branch_target(checked);
    assert_eq!(&image[trap..trap + 2], &[0x0f, 0x0b]);
    assert_eq!(&image[overflow..overflow + OVERFLOW.len()], OVERFLOW);

    let mut caught_operand = image.clone();
    let displacement = i32::try_from(overflow as i64 - (cast + 4) as i64).unwrap();
    caught_operand[cast..cast + 4].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, caught_operand, "changed amd64 program text");
    for (error, wrong) in [(OVERFLOW, 1), (ZERO, 0), (RANGE, 0)] {
        let at = image
            .windows(error.len())
            .position(|bytes| bytes == error)
            .unwrap();
        let mut changed = image.clone();
        changed[at + 1] = wrong;
        reject_image(&package, changed, "changed amd64 program text");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_wide_arguments_replay_eight_full_records_and_disjoint_result() {
    let fixture = Fixture::new();
    let package = fixture.package("wide-arguments");
    let path = locked_fixture_image(&package, "amd64-wide-arguments");
    let image = fs::read(&path).unwrap();

    // The 120 explicit words and result pointer round to a 976-byte outgoing
    // area. Its final argument ends before the reserved result begins.
    const SETUP: &[u8] = &[
        0x48, 0x8d, 0x84, 0x24, 0xd0, 3, 0, 0, // lea rax, [rsp + 976]
        0x48, 0x89, 0x84, 0x24, 0, 0, 0, 0, // mov [rsp], rax
    ];
    const LAST_COPY: &[u8] = &[
        0x48, 0x8b, 0x84, 0x24, 112, 0, 0, 0, // mov rax, [rsp + 112]
        0x48, 0x89, 0x84, 0x24, 0x40, 4, 0, 0, // mov [rsp + 1088], rax
        0x48, 0x81, 0xc4, 128, 0, 0, 0, // drop the temporary, keep outgoing words
    ];
    let (site, callee) = calls(&image)
        .find(|&(call, target)| {
            image.get(call - SETUP.len()..call) == Some(SETUP)
                && image.get(target..target.saturating_add(4)) == Some(&[0x55, 0x48, 0x89, 0xe5])
        })
        .expect("a call at the maximum explicit argument width");
    let copy = site - SETUP.len() - LAST_COPY.len();
    assert_eq!(&image[copy..copy + LAST_COPY.len()], LAST_COPY);
    let highest_incoming = callee + 11 + 119 * 14;
    assert_eq!(
        &image[highest_incoming..highest_incoming + 7],
        &[0x48, 0x8b, 0x85, 0xd0, 3, 0, 0],
    );

    for (offset, value) in [
        (site - SETUP.len() + 4, 0xc0), // result overlaps the last explicit word
        (copy + 12, 0x38),              // copy the final word over its preceding neighbor
        (highest_incoming + 3, 0xc8),   // callee loads the preceding word
    ] {
        let mut changed = image.clone();
        changed[offset] = value;
        reject_image(&package, changed, "changed amd64 program text");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_linux_regions_replay_and_verify_mapping_calls() {
    let fixture = Fixture::new();
    let package = fixture.package("regions");
    let lock = fs::read(package.join(LOCK)).unwrap();
    success(truss("lock", &package).arg("--offline"));
    assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
    for command in ["check", "build"] {
        success(truss(command, &package).args(["--offline", "--locked"]));
    }
    for command in ["check", "build"] {
        success(truss(command, &package).args(["--offline", "--locked", "--replay-only"]));
    }
    let path = package.join("build").join(TARGET).join("linux-regions");
    success(truss("verify", &package).arg("--image").arg(&path));
    let image = fs::read(&path).unwrap();

    let unmap = image.len() - 22;
    let map = unmap - 55;
    assert_eq!(&image[map + 31..map + 38], &[0xb8, 9, 0, 0, 0, 0x0f, 0x05]);
    assert_eq!(
        &image[unmap + 5..unmap + 12],
        &[0xb8, 11, 0, 0, 0, 0x0f, 0x05]
    );
    let (map_call, _) = calls(&image).find(|&(_, target)| target == map).unwrap();
    assert!(calls(&image).any(|(_, target)| target == unmap));
    let mut redirected = image.clone();
    let delta = i32::try_from(unmap as i64 - (map_call + 5) as i64).unwrap();
    redirected[map_call + 1..map_call + 5].copy_from_slice(&delta.to_le_bytes());
    let mut executable_map = image.clone();
    executable_map[map + 11] |= 4; // Add PROT_EXEC to the approved read/write mapping.
    let mut changed_unmap = image.clone();
    changed_unmap[unmap + 16] ^= 1; // Change the release-error branch target.
    let changed = package.join("mutated.elf");
    for (bytes, expected) in [
        (redirected, "changed amd64 call destination"),
        (executable_map, "changed amd64 Map syscall thunk"),
        (changed_unmap, "changed amd64 Unmap syscall thunk"),
    ] {
        fs::write(&changed, bytes).unwrap();
        let result = truss("verify", &package)
            .arg("--image")
            .arg(&changed)
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success());
        assert!(diagnostic.contains(expected), "{diagnostic}");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let source = package.join("main.truss");
    let valid = fs::read_to_string(&source).unwrap();
    let invalid = valid.replace(
        "Memory.release(grown)",
        "Memory.release(grown)\n    Memory.release(grown)",
    );
    assert_ne!(invalid, valid);
    fs::write(source, invalid).unwrap();
    let result = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("may be uninitialized"),
        "{result:?}"
    );
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_locked_regular_files_replay_and_verify_read_only_abi() {
    let fixture = Fixture::new();
    let package = fixture.package("regular");
    let lock = fs::read(package.join(LOCK)).unwrap();
    success(truss("lock", &package).arg("--offline"));
    assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
    for command in ["check", "build"] {
        success(truss(command, &package).args(["--offline", "--locked"]));
    }
    for command in ["check", "build"] {
        success(truss(command, &package).args(["--offline", "--locked", "--replay-only"]));
    }
    let path = package.join("build").join(TARGET).join("amd64-regular");
    success(truss("verify", &package).arg("--image").arg(&path));
    let image = fs::read(&path).unwrap();
    let open = image.len() - 138;
    let metadata = open + 55;
    let read_at = metadata + 65;
    let close = read_at + 8;
    for target in [open, metadata, read_at, close] {
        assert!(calls(&image).any(|(_, destination)| target == destination));
    }
    let changed = package.join("mutated.elf");
    for (offset, diagnostic) in [
        (open + 32, "changed amd64 OpenRead syscall thunk"),
        (metadata + 25, "changed amd64 RegularLength syscall thunk"),
        (read_at + 1, "changed amd64 ReadAt syscall thunk"),
        (close + 1, "changed amd64 Close syscall thunk"),
    ] {
        let mut mutation = image.clone();
        mutation[offset] ^= 1;
        fs::write(&changed, mutation).unwrap();
        let result = truss("verify", &package)
            .arg("--image")
            .arg(&changed)
            .output()
            .unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success());
        assert!(error.contains(diagnostic), "{error}");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        fs::write(package.join("data.bin"), [11_u8, 22, 33, 44, 55, 66]).unwrap();
        fs::write(package.join("empty"), []).unwrap();
        fs::create_dir(package.join("dir")).unwrap();
        std::os::unix::fs::symlink("data.bin", package.join("link")).unwrap();
        let result = Command::new(&path).current_dir(&package).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }

    let unsupported = fixture.package("exit");
    fs::write(
        unsupported.join("main.truss"),
        r#"
external function open(path: &Slice<UInt8>, access: UInt32, mode: UInt16) -> UInt32
    effects { host_io, read(path) } = "open_checked";
function main() -> UInt8 effects { host_io } {
    let path: [UInt8; 2] = ['x', 0]
    if open(&path, 1, 0) == 0 { 42 } else { 1 }
}
"#,
    )
    .unwrap();
    success(truss("lock", &unsupported).arg("--offline"));
    let denied = truss("build", &unsupported)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&denied.stderr);
    assert!(!denied.status.success());
    assert!(
        diagnostic.contains("open_checked requires literal flags from the checked file profiles"),
        "{diagnostic}"
    );
    assert!(
        !unsupported
            .join("build")
            .join(TARGET)
            .join("amd64-exit")
            .exists()
    );
}

fn locked_fixture_image(package: &Path, name: &str) -> PathBuf {
    let lock = fs::read(package.join(LOCK)).unwrap();
    success(truss("lock", package).arg("--offline"));
    assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
    for command in ["check", "build"] {
        success(truss(command, package).args(["--offline", "--locked"]));
    }
    for command in ["check", "build"] {
        success(truss(command, package).args(["--offline", "--locked", "--replay-only"]));
    }
    let path = package.join("build").join(TARGET).join(name);
    success(truss("verify", package).arg("--image").arg(&path));
    path
}

fn reject_image(package: &Path, modified: Vec<u8>, expected: &str) {
    let file = package.join("modification.elf");
    fs::write(&file, modified).unwrap();
    let result = truss("verify", package)
        .arg("--image")
        .arg(&file)
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(diagnostic.contains(expected), "{diagnostic}");
}

#[test]
fn amd64_file_publication_provider_replays_and_checks_exclusive_rename() {
    let fixture = Fixture::new();
    let package = fixture.package("file-publication");
    let path = locked_fixture_image(&package, "linux-file-publication");
    let image = fs::read(&path).unwrap();
    const EXCLUSIVE: &[u8] = &[0xbe, 0xc2, 0x08, 0x0a, 0x00]; // mov esi, O_RDWR | O_CREAT | O_EXCL | ...
    let flags = image
        .windows(EXCLUSIVE.len())
        .position(|bytes| bytes == EXCLUSIVE)
        .unwrap();
    let open = image.len() - 304;
    let unlink = image.len() - 49;
    let rename = unlink - 77;
    let (rename_call, _) = calls(&image).find(|&(_, to)| to == rename).unwrap();
    for target in [open, rename, unlink] {
        assert!(calls(&image).any(|(_, to)| to == target));
    }
    let mut overwrite = image.clone();
    overwrite[flags + 1] &= !0x80; // Remove O_EXCL at the writer's approved argument site.
    reject_image(&package, overwrite, "changed amd64 program text");
    let mut different_syscall = image.clone();
    different_syscall[unlink + 34] ^= 1;
    reject_image(
        &package,
        different_syscall,
        "changed amd64 UnlinkPath syscall thunk",
    );
    let displacement = (unlink as i64 - (rename_call + 5) as i64) as i32;
    let mut redirected = image.clone();
    redirected[rename_call + 1..rename_call + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::os::unix::fs::PermissionsExt;
        let result = Command::new(&path).current_dir(&package).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
        let directory = package.join("publication");
        for (name, exact, mode) in [
            ("result", b"y", 0o755),
            ("data", b"d", 0o644),
            (".truss-tmp-00", b"z", 0o600),
            (".truss-tmp-01", b"p", 0o600),
        ] {
            let file = directory.join(name);
            assert_eq!(fs::read(&file).unwrap(), exact);
            assert_eq!(
                fs::metadata(&file).unwrap().permissions().mode() & 0o777,
                mode
            );
        }
        assert!(!directory.join(".truss-tmp-02").exists());
        assert!(!directory.join("_truss-tmp-00").exists());
    }
}

#[test]
fn amd64_positioned_io_replays_and_checks_write_sync_resize_calls() {
    let fixture = Fixture::new();
    let package = fixture.package("positioned-io");
    let path = locked_fixture_image(&package, "linux-positioned-io");
    let image = fs::read(&path).unwrap();
    let write_at = image.len() - 28;
    let sync = write_at + 8;
    let resize = sync + 10;
    for (site, number) in [(write_at, 18), (sync, 74), (resize, 77)] {
        assert_eq!(&image[site..site + 7], &[0xb8, number, 0, 0, 0, 0x0f, 0x05]);
        assert!(calls(&image).any(|(_, to)| to == site));
    }
    let mut different_syscall = image.clone();
    different_syscall[write_at + 1] = 17;
    reject_image(
        &package,
        different_syscall,
        "changed amd64 WriteAt syscall thunk",
    );
    let (site, _) = calls(&image).find(|&(_, to)| to == sync).unwrap();
    let mut redirected = image.clone();
    let displacement = (resize as i64 - (site + 5) as i64) as i32;
    redirected[site + 1..site + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let file = package.join("positioned.bin");
        fs::write(&file, [11, 22, 33, 44, 55, 66]).unwrap();
        let result = Command::new(&path).current_dir(&package).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
        assert_eq!(fs::read(file).unwrap(), [11, 22, 33, 101, 102]);
    }
}

#[test]
fn amd64_files_owner_lifecycle_replays_and_checks_directory_calls() {
    let fixture = Fixture::new();
    let package = fixture.package("files");
    let path = locked_fixture_image(&package, "linux-files");
    let image = fs::read(&path).unwrap();
    let open = image.len() - 202;
    let directory = open + 157;
    let stable_read = directory + 25;
    for target in [open, directory, stable_read] {
        assert!(calls(&image).any(|(_, to)| to == target));
    }
    let exclusive = [0x41, 0xb8, 0xc2, 0x08, 0x0a, 0x00]; // mov r8d, O_RDWR | O_CREAT | O_EXCL | ...
    let flags = image[open..directory]
        .windows(exclusive.len())
        .position(|bytes| bytes == exclusive)
        .unwrap();
    for (at, bit, expected) in [
        (
            open + flags + 2,
            0x80,
            "changed amd64 OpenProfile syscall thunk",
        ),
        (
            directory + 10,
            1,
            "changed amd64 DirectoryBatch syscall thunk",
        ),
        (
            stable_read + 11,
            1,
            "changed amd64 StableReadAt syscall thunk",
        ),
    ] {
        let mut changed = image.clone();
        changed[at] ^= bit;
        reject_image(&package, changed, expected);
    }
    let (site, _) = calls(&image).find(|&(_, to)| to == directory).unwrap();
    let displacement = (stable_read as i64 - (site + 5) as i64) as i32;
    let mut redirected = image.clone();
    redirected[site + 1..site + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::os::unix::fs::PermissionsExt;
        let result = Command::new(&path).current_dir(&package).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
        let directory = package.join("files-fixture");
        let file = directory.join("result");
        assert_eq!(fs::read(&file).unwrap(), b"sou");
        assert_eq!(
            fs::metadata(file).unwrap().permissions().mode() & 0o777,
            0o755
        );
        assert!(!directory.join("stage-000000").exists());
        assert!(!directory.join("stage-000001").exists());
    }

    let source = package.join("main.truss");
    let valid = fs::read_to_string(&source).unwrap();
    let invalid = valid.replace(
        "let closed = F.close(file)",
        "let closed = F.close(file)\n    let after_close = F.open_error(&file)",
    );
    assert_ne!(valid, invalid);
    fs::write(source, invalid).unwrap();
    let failure = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&failure.stderr);
    assert!(!failure.status.success());
    assert!(error.contains("may be uninitialized"), "{error}");
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_process_argv_replays_and_checks_initial_stack_and_copy_bounds() {
    let fixture = Fixture::new();
    let package = fixture.package("argv");
    let path = locked_fixture_image(&package, "linux-argv");
    let image = fs::read(&path).unwrap();
    let count = image.len() - 46;
    let copy = count + 5;
    assert_eq!(&image[176..182], &[0x31, 0xed, 0x49, 0x89, 0xe4, 0xe8]);
    assert_eq!(&image[count..copy], &[0x49, 0x8b, 0x04, 0x24, 0xc3]);
    assert_eq!(
        &image[copy + 13..copy + 18],
        &[0x48, 0x39, 0xd0, 0x73, 0x0f]
    );
    assert!(calls(&image).any(|(_, to)| to == count));
    let (site, _) = calls(&image).find(|&(_, to)| to == copy).unwrap();

    for (at, diagnostic) in [
        (180, "unexpected amd64 entry setup"),
        (count + 2, "changed amd64 ArgumentCount syscall thunk"),
        (copy + 16, "changed amd64 CopyArgument syscall thunk"),
    ] {
        let mut changed = image.clone();
        changed[at] ^= 1;
        reject_image(&package, changed, diagnostic);
    }
    let mut redirected = image.clone();
    let displacement = (count as i64 - (site + 5) as i64) as i32;
    redirected[site + 1..site + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&path).args(["robot", ""]).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert!(result.stdout.is_empty());
        assert_eq!(result.stderr, b"A");
        let result = Command::new(&path).arg("robot").output().unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
}

#[test]
fn amd64_process_run_replays_and_checks_exact_child_and_failure_pipe() {
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let package = fixture.package("process-run");
    let path = locked_fixture_image(&package, "linux-process-run");
    let image = fs::read(&path).unwrap();
    let run = image.len() - 455;
    assert_eq!(
        sha256(&image[run..]).to_string(),
        "ac269a82a649a3d4f378b1e652a9cd521cb9adc39cbdf2ac5784c0ce2807d478",
    );
    let (site, _) = calls(&image).find(|&(_, to)| to == run).unwrap();
    assert_eq!(&image[176..181], &[0x31, 0xed, 0x49, 0x89, 0xe4]);
    assert_eq!(&image[run + 0x92..run + 0x97], &[0xbe, 0, 0, 8, 0]); // O_CLOEXEC
    assert_eq!(&image[run + 0x121..run + 0x124], &[0x4c, 0x39, 0xc8]); // cmp rax, r9
    assert_eq!(
        &image[run + 0x18d..run + 0x192],
        &[0x49, 0x8d, 0x54, 0xd4, 0x10]
    ); // envp
    for (offset, bit) in [(0x95, 8), (0x122, 8), (0x191, 8)] {
        let mut changed = image.clone();
        changed[run + offset] ^= bit;
        reject_image(&package, changed, "changed amd64 RunProcess syscall thunk");
    }
    let mut changed = image.clone();
    changed[180] ^= 1;
    reject_image(&package, changed, "unexpected amd64 entry setup");
    let mut changed = image.clone();
    let displacement = ((run + 0x175) as i64 - (site + 5) as i64) as i32;
    changed[site + 1..site + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, changed, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let stdin = package.join("input");
        fs::write(&stdin, b"input\n").unwrap();
        let result = Command::new(&path)
            .current_dir(&package)
            .env("TRUSS_LINUX_RUN_TOKEN", "inherited")
            .stdin(fs::File::open(stdin).unwrap())
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert_eq!(result.stdout, b"out");
        assert_eq!(result.stderr, b"err");
    }
}

#[test]
fn amd64_image_identity_binds_the_executable_and_checks_the_destination_extent() {
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let package = fixture.package("image-identity");
    let path = locked_fixture_image(&package, "linux-image-identity");
    let image = fs::read(&path).unwrap();
    let identity = image.len() - 16;
    assert_eq!(
        &image[identity..],
        &sha256(&image[..identity]).as_bytes()[..16]
    );
    let thunk = identity - 40;
    assert_eq!(image[thunk + 5], 16); // cmp rsi, 16
    assert!(calls(&image).any(|(_, target)| target == thunk));

    let mut changed = image.clone();
    changed[identity] ^= 1;
    reject_image(&package, changed, "changed amd64 image identity");

    let mut changed = image.clone();
    changed[thunk + 5] = 15;
    let digest = sha256(&changed[..identity]);
    changed[identity..].copy_from_slice(&digest.as_bytes()[..16]);
    reject_image(
        &package,
        changed,
        "changed amd64 ImageIdentity syscall thunk",
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(path).output().unwrap();
        assert_eq!(result.status.code(), Some(42));
        assert_eq!(result.stdout, image[identity..]);
    }
}

#[test]
fn amd64_descriptor_paths_replay_and_check_the_bounded_procfs_thunk() {
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let package = fixture.package("descriptor-path");
    let path = locked_fixture_image(&package, "amd64-descriptor-path");
    let report = success(truss("verify", &package).arg("--image").arg(&path));
    assert!(String::from_utf8_lossy(&report.stdout).contains("premise Linux procfs"));
    let image = fs::read(&path).unwrap();
    let thunk = image.len() - 181;
    assert_eq!(
        sha256(&image[thunk..]).to_string(),
        "8d08c573db0065c244951e9cf2dd61931a4b55c59b169661bd0326f373eacef5",
    );
    let (site, _) = calls(&image).find(|&(_, target)| target == thunk).unwrap();
    for offset in [0x64, 0x68, 0x9e, 0xa3] {
        let mut changed = image.clone();
        changed[thunk + offset] ^= 1;
        reject_image(
            &package,
            changed,
            "changed amd64 StoreDescriptorPath syscall thunk",
        );
    }
    let mut redirected = image;
    let displacement = ((thunk + 0x6c) as i64 - (site + 5) as i64) as i32;
    redirected[site + 1..site + 5].copy_from_slice(&displacement.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    success(
        Command::new("sh")
            .arg(
                Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("tests/fixtures/linux-amd64/descriptor-path/run.sh"),
            )
            .arg(&path),
    );
}

#[test]
fn amd64_service_daemon_replays_and_checks_host_routes() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("programs/service-daemon");
    let fixture = Fixture::new();
    let package = fixture.0.join("service-daemon");
    fs::create_dir_all(package.join("exec")).unwrap();
    for file in [
        "main.truss",
        "replacement.truss",
        "worker.truss",
        "exec/worker.truss",
    ] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    for file in ["package.truss", LOCK] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    fetch_fixture(&package);
    let executable = locked_fixture_image(&package, "service-daemon");
    let image = fs::read(executable).unwrap();
    let windows: &[(&str, &[u8])] = &[
        (
            "SignalMask",
            b"\x48\x83\xec\x10\x81\xe7\x02\x40\x00\x00\x48\x89",
        ),
        (
            "PollBatch",
            b"\x48\x83\xfe\x08\x72\x4d\x48\x81\xfe\x80\x00\x00",
        ),
        (
            "PipeWrite",
            b"\x48\x83\xec\x40\x48\x89\x7c\x24\x20\x48\x89\x74",
        ),
        (
            "ProcessWait",
            b"\x85\xff\x7e\x2f\x48\x83\xec\x08\xc7\x04\x24\x00",
        ),
        (
            "RootedRename",
            b"\x48\x85\xd2\x74\x30\x4d\x85\xc0\x74\x2b\x80\x7c",
        ),
        (
            "SubprocessReplace",
            b"\x48\x83\xfe\x02\x0f\x82\xcb\x01\x00\x00\x48\x81",
        ),
        (
            "SubprocessSpawnStdio",
            b"\x4d\x89\xd3\x49\xc1\xeb\x20\x41\x83\xfa\x03\x0f",
        ),
    ];
    for (name, window) in windows {
        let mut locations = image
            .windows(window.len())
            .enumerate()
            .filter_map(|(at, bytes)| (bytes == *window).then_some(at));
        let target = locations
            .next()
            .unwrap_or_else(|| panic!("missing {name} thunk"));
        assert!(locations.next().is_none(), "ambiguous {name} thunk");
        let mut changed = image.clone();
        changed[target] ^= 1;
        reject_image(
            &package,
            changed,
            &format!("changed amd64 {name} syscall thunk"),
        );
        let (site, _) = calls(&image).find(|&(_, at)| at == target).unwrap();
        let redirect = i32::try_from(target - site - 4).unwrap().to_le_bytes();
        let mut changed = image.clone();
        changed[site + 1..site + 5].copy_from_slice(&redirect);
        reject_image(&package, changed, "changed amd64 call destination");
    }

    let source = checkout.join("library/system/subprocess/tests/reject-linux-host");
    let raw = fixture.0.join("raw-spawn");
    fs::create_dir(&raw).unwrap();
    for file in ["main.truss", "package.truss"] {
        fs::copy(source.join(file), raw.join(file)).unwrap();
    }
    success(truss("lock", &raw).arg("--offline"));
    let denied = truss("build", &raw)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!denied.status.success());
    assert!(
        String::from_utf8_lossy(&denied.stderr).contains(
            "external function linux_subprocess_spawn_stdio is only available in a provider"
        ),
        "{denied:?}"
    );
}

#[test]
fn amd64_entropy_replays_checked_count_and_kernel_flags() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = Fixture::new();
    let source = checkout.join("tests/fixtures/linux-entropy");
    for file in ["package.truss", LOCK] {
        fs::copy(source.join(file), fixture.0.join(file)).unwrap();
    }
    fs::copy(
        checkout.join("../library/crypto/random/tests/entropy/main.truss"),
        fixture.0.join("main.truss"),
    )
    .unwrap();
    fetch_fixture(&fixture.0);
    let executable = locked_fixture_image(&fixture.0, "linux-entropy");
    let image = fs::read(&executable).unwrap();
    let thunk = image.len() - 37;
    for offset in [2, 15, 25] {
        let mut mutated = image.clone();
        mutated[thunk + offset] ^= 1;
        reject_image(&fixture.0, mutated, "changed amd64 Entropy syscall thunk");
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn amd64_readonly_storage_field_uses_initialized_count() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("library/text/utf8-string/tests/owned-text");
    let fixture = Fixture::new();
    for file in ["main.truss", "package.truss", LOCK] {
        fs::copy(source.join(file), fixture.0.join(file)).unwrap();
    }
    fetch_fixture(&fixture.0);
    let executable = locked_fixture_image(&fixture.0, "utf8-string-owned-text-test");
    let image = fs::read(&executable).unwrap();
    const READ_STORAGE: &[u8] = &[
        0x49, 0x8b, 0x82, 0, 0, 0, 0, // mov rax, [r10] (base)
        0x49, 0x8b, 0x92, 8, 0, 0, 0, // mov rdx, [r10 + 8] (initialized count)
    ];
    let view = image
        .windows(READ_STORAGE.len())
        .position(|bytes| bytes == READ_STORAGE)
        .unwrap();
    let mut altered = image;
    altered[view + 10] = 16; // Read the capacity instead of the initialized count.
    reject_image(&fixture.0, altered, "changed amd64 program text");
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn amd64_native_socket_providers_replay_checked_routes() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture = Fixture::new();
    let profiles: &[(&str, &str, &str, &[u8], usize, &str, i32)] = &[
        (
            "bootstrap/tests/fixtures/linux-tcp",
            "bootstrap/tests/fixtures/linux-tcp/main.truss",
            "linux-tcp",
            b"\x41\xba\x00\x40\x00\x00\x45\x31\xc0\x45\x31\xc9\xb8\x2c",
            3, // MSG_NOSIGNAL
            "SocketSend",
            42,
        ),
        (
            "library/network/udp/tests/linux-loopback",
            "library/network/udp/tests/loopback/main.truss",
            "udp-loopback",
            b"\xf7\x44\x24\x30\x20\x00\x00\x00\x74\x0e\x0d\x00\x00\x01\x00",
            4, // MSG_TRUNC
            "UdpReceive",
            0,
        ),
        (
            "library/network/unix-socket/tests/linux-loopback",
            "library/network/unix-socket/tests/loopback/main.truss",
            "unix-socket-loopback",
            b"\xbf\x01\x00\x00\x00\xbe\x01\x08\x08\x00\x31\xd2\xb8\x29",
            1, // AF_UNIX
            "UnixSocket",
            0,
        ),
        (
            "library/network/unix-socket/tests/linux-reactor",
            "library/network/unix-socket/tests/reactor/main.truss",
            "unix-socket-reactor",
            b"\x48\x81\xfa\x6a\x00\x00\x00\x0f\x85",
            3, // checked 106-byte sockaddr projection
            "",
            0,
        ),
    ];
    for &(manifest, source, name, window, byte, binding, exit) in profiles {
        let package = fixture.0.join(name);
        fs::create_dir(&package).unwrap();
        for file in ["package.truss", LOCK] {
            fs::copy(checkout.join(manifest).join(file), package.join(file)).unwrap();
        }
        fs::copy(checkout.join(source), package.join("main.truss")).unwrap();
        fetch_fixture(&package);
        let executable = locked_fixture_image(&package, name);
        let mut image = fs::read(&executable).unwrap();
        let at = image
            .windows(window.len())
            .position(|bytes| bytes == window)
            .unwrap();
        image[at + byte] ^= 1;
        let diagnostic = if binding.is_empty() {
            "changed amd64 program text".into()
        } else {
            format!("changed amd64 {binding} syscall thunk")
        };
        reject_image(&package, image, &diagnostic);

        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            assert_eq!(
                Command::new(executable)
                    .current_dir(&package)
                    .status()
                    .unwrap()
                    .code(),
                Some(exit)
            );
        }
    }

    let denied = fixture.0.join("raw-socket");
    fs::create_dir(&denied).unwrap();
    fs::write(denied.join("package.truss"), "package \"raw-socket\" {}\n").unwrap();
    fs::write(denied.join("main.truss"),
        "external function open(domain: UInt32) -> UInt32 effects { host_io } = \"linux_udp_socket\";\n\
         function main() -> UInt8 effects { host_io } { if open(2) == 0 { 0 } else { 1 } }\n"
    ).unwrap();
    success(truss("lock", &denied).arg("--offline"));
    let outcome = truss("build", &denied)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!outcome.status.success());
    assert!(
        String::from_utf8_lossy(&outcome.stderr)
            .contains("external function linux_udp_socket is only available in a provider"),
        "{outcome:?}"
    );
}

#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

#[path = "support/process.rs"]
mod process_support;

#[path = "support/linux_packages.rs"]
mod linux_packages;

#[path = "support/package_lock.rs"]
mod package_lock;

#[path = "stage_one/generic_graph_model.rs"]
mod generic_graph_model;

#[path = "stage_one/parser_protocol.rs"]
mod parser_protocol;

#[path = "stage_one/generic_graph_scaling.rs"]
mod generic_graph_scaling;

#[path = "stage_one/branch_facts.rs"]
mod branch_facts;
#[path = "stage_one/compositional_proofs.rs"]
mod compositional_proofs;
#[path = "stage_one/computed_bytes.rs"]
mod computed_bytes;
#[path = "stage_one/constant_quotient.rs"]
mod constant_quotient;
#[path = "stage_one/content_versions.rs"]
mod content_versions;
#[path = "stage_one/package_distribution.rs"]
mod package_distribution;
#[path = "stage_one/package_proof.rs"]
mod package_proof;
#[path = "stage_one/package_work.rs"]
mod package_work;
#[path = "stage_one/proof_diagnostics.rs"]
mod proof_diagnostics;
#[path = "stage_one/quantified_ownership.rs"]
mod quantified_ownership;
#[path = "stage_one/readonly_results.rs"]
mod readonly_results;
#[path = "stage_one/sha_erased_link.rs"]
mod sha_erased_link;
#[path = "stage_one/workspace.rs"]
mod workspace;
use process_support::{assert_rejected, bounded_output, bounded_output_for};

#[path = "stage_one/proof_policy.rs"]
mod proof_policy;

#[path = "stage_one/obligation_soundness.rs"]
mod obligation_soundness;

#[path = "stage_one/scalable_declarations.rs"]
mod scalable_declarations;

#[path = "stage_one/scalable_backend.rs"]
mod scalable_backend;
#[path = "stage_one/scalable_blocks.rs"]
mod scalable_blocks;
#[path = "stage_one/scalable_calls.rs"]
mod scalable_calls;
#[path = "stage_one/scalable_expressions.rs"]
mod scalable_expressions;
#[path = "stage_one/scalable_flow.rs"]
mod scalable_flow;
#[path = "stage_one/scalable_layouts.rs"]
mod scalable_layouts;
#[path = "stage_one/scalable_lookup.rs"]
mod scalable_lookup;
#[path = "stage_one/scalable_metadata.rs"]
mod scalable_metadata;
#[path = "stage_one/scalable_receipts.rs"]
mod scalable_receipts;
#[path = "stage_one/scalable_syntax.rs"]
mod scalable_syntax;
#[path = "stage_one/scalable_templates.rs"]
mod scalable_templates;
#[path = "stage_one/scalable_types.rs"]
mod scalable_types;

#[path = "stage_one/arena.rs"]
mod arena;
#[path = "stage_one/associated_literals.rs"]
mod associated_literals;
#[path = "stage_one/bitwise.rs"]
mod bitwise;
#[path = "stage_one/branch_retry.rs"]
mod branch_retry;
#[path = "stage_one/buffered_bytes.rs"]
mod buffered_bytes;
#[path = "stage_one/byte_order.rs"]
mod byte_order;
#[path = "stage_one/byte_ranges.rs"]
mod byte_ranges;
#[path = "stage_one/byte_region.rs"]
mod byte_region;
#[path = "stage_one/call_accounting.rs"]
mod call_accounting;
#[path = "stage_one/channels.rs"]
mod channels;
#[path = "support/compiler_package.rs"]
mod compiler_package;
#[path = "stage_one/core_derivation.rs"]
mod core_derivation;
#[path = "stage_one/edition_conformance.rs"]
mod edition_conformance;
#[path = "stage_one/elf_dynamic.rs"]
mod elf_dynamic;
#[path = "stage_one/elf_native.rs"]
mod elf_native;
#[path = "stage_one/elf_sqlite.rs"]
mod elf_sqlite;
#[path = "stage_one/elf_tls.rs"]
mod elf_tls;
#[path = "stage_one/entropy_native.rs"]
mod entropy_native;
#[path = "stage_one/environment_native.rs"]
mod environment_native;
#[path = "stage_one/file_positions.rs"]
mod file_positions;
#[path = "stage_one/format.rs"]
mod format;
#[path = "stage_one/generated_conformance.rs"]
mod generated_conformance;
#[path = "stage_one/generic_contracts.rs"]
mod generic_contracts;
#[path = "stage_one/generic_types.rs"]
mod generic_types;
#[path = "stage_one/http_head.rs"]
mod http_head;
#[path = "stage_one/library_io.rs"]
mod library_io;
#[path = "stage_one/local_record_loops.rs"]
mod local_record_loops;
#[path = "stage_one/map.rs"]
mod map;
#[path = "stage_one/move_only.rs"]
mod move_only;
#[path = "stage_one/mutex.rs"]
mod mutex;
#[path = "stage_one/owned_buffer.rs"]
mod owned_buffer;
#[path = "stage_one/owning_record_borrows.rs"]
mod owning_record_borrows;
#[path = "stage_one/package_scaling.rs"]
mod package_scaling;
#[path = "stage_one/package_stream.rs"]
mod package_stream;
#[path = "stage_one/package_tests.rs"]
mod package_tests;
#[path = "stage_one/parallel.rs"]
mod parallel;
#[path = "stage_one/pipe_native.rs"]
mod pipe_native;
#[path = "stage_one/pipeline.rs"]
mod pipeline;
#[path = "stage_one/private_functions.rs"]
mod private_functions;
#[path = "stage_one/proof_models.rs"]
mod proof_models;
#[path = "stage_one/provider_linking.rs"]
mod provider_linking;
#[path = "stage_one/quantified_affine.rs"]
mod quantified_affine;
#[path = "stage_one/radix_fits.rs"]
mod radix_fits;
#[path = "stage_one/radix_fold.rs"]
mod radix_fold;
#[path = "stage_one/relative_prefix.rs"]
mod relative_prefix;
#[path = "stage_one/resource_scopes.rs"]
mod resource_scopes;
#[path = "stage_one/result_sequences.rs"]
mod result_sequences;
#[path = "stage_one/retired_import.rs"]
mod retired_import;
#[path = "stage_one/returned_storage_prefix.rs"]
mod returned_storage_prefix;
#[path = "stage_one/returned_views.rs"]
mod returned_views;
#[path = "stage_one/sequence_frame.rs"]
mod sequence_frame;
#[path = "stage_one/sequence_prefix.rs"]
mod sequence_prefix;
#[path = "stage_one/signal_native.rs"]
mod signal_native;
#[path = "stage_one/signed_numbers.rs"]
mod signed_numbers;
#[path = "stage_one/slice_proofs.rs"]
mod slice_proofs;
#[path = "stage_one/sort.rs"]
mod sort;
#[path = "stage_one/split_borrows.rs"]
mod split_borrows;
#[path = "stage_one/sqlite_native.rs"]
mod sqlite_native;
#[path = "stage_one/stable_file.rs"]
mod stable_file;
#[path = "stage_one/stdout_preservation.rs"]
mod stdout_preservation;
#[path = "stage_one/storage_identity.rs"]
mod storage_identity;
#[path = "stage_one/storage_sequences.rs"]
mod storage_sequences;
#[path = "stage_one/store_order.rs"]
mod store_order;
#[path = "stage_one/stream_native.rs"]
mod stream_native;
#[path = "stage_one/subprocess_native.rs"]
mod subprocess_native;
#[path = "stage_one/tasks.rs"]
mod tasks;
#[path = "stage_one/tcp_connect.rs"]
mod tcp_connect;
#[path = "stage_one/tcp_ipv6.rs"]
mod tcp_ipv6;
#[path = "stage_one/transport_workers.rs"]
mod transport_workers;
#[path = "stage_one/typed_core.rs"]
mod typed_core;
#[path = "stage_one/typed_storage.rs"]
mod typed_storage;
#[path = "stage_one/typed_subviews.rs"]
mod typed_subviews;
#[path = "stage_one/unit_enums.rs"]
mod unit_enums;
#[path = "stage_one/utf8.rs"]
mod utf8;
#[path = "stage_one/vec_provider_swap.rs"]
mod vec_provider_swap;
#[path = "stage_one/vector.rs"]
mod vector;
#[path = "stage_one/word_map.rs"]
mod word_map;
#[path = "stage_one/word_probe_lifecycle.rs"]
mod word_probe_lifecycle;
#[path = "stage_one/worker_host.rs"]
mod worker_host;

use std::{
    ffi::OsStr,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        loop {
            let serial = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
            let directory = std::env::temp_dir()
                .join(format!("truss-stage-one-{}-{serial}", std::process::id()));
            match fs::create_dir(&directory) {
                Ok(()) => return Self(directory),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create test directory: {error}"),
            }
        }
    }

    fn bootstrap(&self, package: &Path, destination: &Path) {
        succeed(bounded_output(
            Command::new(env!("CARGO_BIN_EXE_truss"))
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .arg("lock"),
        ));
        succeed(bounded_output_for(
            Command::new(env!("CARGO_BIN_EXE_truss"))
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(["build", "--output"])
                .arg(destination),
            std::time::Duration::from_secs(45),
        ));
    }

    fn stage_one(&self) -> PathBuf {
        static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
        // Every unchanged fixture starts from the same approved compiler
        // inputs. Copy the signed image so each test owns its executable.
        let image = IMAGE.get_or_init(|| {
            let fixture = Self::new();
            fs::read(fixture.build_stage_one_with_sources()).unwrap()
        });
        self.save_executable(image, "stage-one")
    }

    fn build_stage_one_with_sources(&self) -> PathBuf {
        let package = self.0.join("compiler");
        compiler_package::copy_to(&package);
        let executable = self.0.join("stage-one");
        self.bootstrap(&package, &executable);
        executable
    }

    fn compile(&self, compiler: &Path, source: &[u8]) -> Output {
        let input = self.0.join("input.truss");
        fs::write(&input, source).unwrap();
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .stdin(File::open(input).unwrap()),
        )
    }

    fn link(&self, assembly: &[u8], name: &str) -> PathBuf {
        let source = self.0.join(format!("{name}.s"));
        let executable = self.0.join(name);
        fs::write(&source, assembly).unwrap();
        succeed(bounded_output(
            Command::new(env!("CARGO_BIN_EXE_truss"))
                .env("PATH", "/nonexistent")
                .arg("assemble")
                .arg(source)
                .arg("-o")
                .arg(&executable),
        ));
        executable
    }

    fn save_executable(&self, image: &[u8], name: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;

        assert!(image.starts_with(&0xfeed_facfu32.to_le_bytes()));
        let executable = self.0.join(name);
        fs::write(&executable, image).unwrap();
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o755)).unwrap();
        executable
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn succeed(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "exit {}
stdout:
{}
stderr:
{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

// Check edited provider bodies as a root so the published dependency receipt
// cannot stop the check before it reaches the source under test.
fn fresh_provider(fixture: &Fixture, library_path: &str) -> PathBuf {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library")
        .join(library_path);
    let root = fixture.0.join("fresh-providers").join(library_path);
    fs::create_dir_all(&root).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file()
            && entry.path().extension().is_some_and(|ext| ext == "truss")
        {
            fs::copy(entry.path(), root.join(entry.file_name())).unwrap();
        }
    }
    compiler_package::copy_dependencies(&root);
    succeed(provider_cli(&root, "lock", &["--offline".as_ref()]));
    root
}

fn fresh_provider_consumer(
    fixture: &Fixture,
    library_path: &str,
    role: &str,
    manifest: &str,
    client: &str,
) -> (PathBuf, PathBuf) {
    let (contract_path, _) = library_path.rsplit_once('/').unwrap();
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let root = fixture.0.join("fresh-consumer");
    let published = format!("truss/{contract_path}");
    let local = format!("fixtures/{contract_path}");
    let implemented = format!("    requires {role} from \"{published}\" version \"1.0.0\"\n");
    for (index, path) in [contract_path, library_path].into_iter().enumerate() {
        let destination = root.join("packages/fixtures").join(path).join("1.0.0");
        fs::create_dir_all(&destination).unwrap();
        for entry in fs::read_dir(repository.join(path)).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_file()
                && entry.path().extension().is_some_and(|ext| ext == "truss")
            {
                let source = fs::read_to_string(entry.path()).unwrap();
                let copy = if entry.file_name() == "package.truss" {
                    // This local provider is checked from source. Its other
                    // requirements and their published bindings still apply.
                    if index == 1 {
                        assert_eq!(source.matches(&implemented).count(), 1);
                    }
                    source.replace(&implemented, "").replace(&published, &local)
                } else {
                    source
                };
                fs::write(destination.join(entry.file_name()), copy).unwrap();
            }
        }
    }
    fs::write(
        root.join("package.truss"),
        manifest.replace(&published, &local),
    )
    .unwrap();
    fs::write(root.join("main.truss"), client).unwrap();
    compiler_package::copy_dependencies(&root);
    succeed(provider_cli(&root, "lock", &["--offline".as_ref()]));
    let provider = root
        .join("packages/fixtures")
        .join(library_path)
        .join("1.0.0");
    (root, provider)
}

fn check_provider_source(compiler: &Path, root: &Path) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(root)
            .args(["check", "--offline", "--locked", "--diagnostic-format=json"]),
    )
}

#[test]
fn both_compilers_replay_package_bound_resource_fields() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let check =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/imported-owner/check.sh");
    let output = succeed(bounded_output(
        Command::new("/bin/sh")
            .arg(check)
            .arg(env!("CARGO_BIN_EXE_truss"))
            .arg(stage_one),
    ));
    let output = String::from_utf8(output).unwrap();
    assert!(output.contains("c0 verified imported ownership"));
    assert!(output.contains("c2 verified imported ownership"));
}

#[test]
fn both_compilers_replay_bound_sql_owner_lifetimes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let check =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/imported-owner/sql/check.sh");
    let output = succeed(bounded_output(
        Command::new("/bin/sh")
            .arg(check)
            .arg(env!("CARGO_BIN_EXE_truss"))
            .arg(stage_one),
    ));
    let output = String::from_utf8(output).unwrap();
    assert!(output.contains("c0 verified the bound SQL lifetime"));
    assert!(output.contains("c2 verified the bound SQL lifetime"));
}

#[track_caller]
fn assert_proof_rejected(output: &Output, expected: &str, replay_only: bool) {
    if replay_only {
        // A changed obligation can lack an applicable certificate before its semantic failure is reported.
        assert_rejected(
            output,
            &[expected, "no replayable certificate for affine obligation"],
        );
    } else {
        assert_rejected(output, &[expected]);
    }
}

fn provider_cli(directory: &Path, command: &str, args: &[&OsStr]) -> Output {
    bounded_output(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .env_clear()
            .env("PATH", "/nonexistent")
            .current_dir(directory)
            .arg(command)
            .args(args),
    )
}

fn check_provider_release(
    approved: &Path,
    release: &Path,
    provider_pin: &str,
    caller: &Path,
    caller_pin: &str,
    image: &Path,
) -> Output {
    provider_cli(
        approved,
        "check-provider",
        &[
            "--artifact".as_ref(),
            release.as_os_str(),
            "--pin".as_ref(),
            provider_pin.as_ref(),
            "--caller-evidence".as_ref(),
            caller.as_os_str(),
            "--caller-pin".as_ref(),
            caller_pin.as_ref(),
            "--image".as_ref(),
            image.as_os_str(),
        ],
    )
}

fn machine_text_range(image: &[u8]) -> std::ops::Range<usize> {
    let word = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap()) as usize;
    let wide = |at| u64::from_le_bytes(image[at..at + 8].try_into().unwrap()) as usize;
    let mut command = 32;
    for _ in 0..word(16) {
        if word(command) == 0x19 && &image[command + 8..command + 14] == b"__TEXT" {
            let section = command + 72;
            assert_eq!(&image[section..section + 6], b"__text");
            let start = word(section + 48);
            return start..start + wide(section + 40);
        }
        command += word(command + 4);
    }
    panic!("missing machine text in a Truss-produced executable");
}

fn queue_range_certificate_key() -> [u8; 32] {
    // The upper-bound obligation rules out head + length >= 512. Include
    // the declared widths and the guards for both casts and the sum.
    let premises: [(i128, [i128; 2]); 9] = [
        (-512, [1, 1]),
        (0, [1, 0]),
        (0, [1, 1]),
        (0, [0, 1]),
        (255, [-1, 0]),
        (255, [0, -1]),
        (65535, [-1, 0]),
        (65535, [-1, -1]),
        (65535, [0, -1]),
    ];
    let mut encoded = b"truss-affine-inequality-obligation-v1\0".to_vec();
    encoded.extend_from_slice(&(premises.len() as u32).to_le_bytes());
    for (constant, coefficients) in premises.into_iter().chain([(-1, [0, 0])]) {
        encoded.extend_from_slice(&constant.to_le_bytes());
        let terms = coefficients.iter().filter(|&&value| value != 0).count() as u16;
        encoded.extend_from_slice(&terms.to_le_bytes());
        for (symbol, coefficient) in coefficients.into_iter().enumerate() {
            if coefficient != 0 {
                encoded.extend_from_slice(&(symbol as u64).to_le_bytes());
                encoded.extend_from_slice(&coefficient.to_le_bytes());
            }
        }
    }
    *truss::digest::sha256(&encoded).as_bytes()
}

fn without_affine_certificate(cache: &[u8], key: &[u8; 32]) -> Vec<u8> {
    assert!(cache.starts_with(b"TRAFP\x01\0\0"));
    let count = u32::from_le_bytes(cache[8..12].try_into().unwrap());
    let mut result = cache[..12].to_vec();
    let mut at = 12;
    let mut removed = 0;
    for _ in 0..count {
        let bytes = u32::from_le_bytes(cache[at + 32..at + 36].try_into().unwrap()) as usize;
        let end = at + 36 + bytes;
        if cache[at..at + 32] == key[..] {
            removed += 1;
        } else {
            result.extend_from_slice(&cache[at..end]);
        }
        at = end;
    }
    assert_eq!(at, cache.len());
    assert_eq!(
        removed, 1,
        "expected one retained certificate for the range"
    );
    result[8..12].copy_from_slice(&(count - removed).to_le_bytes());
    result
}

#[test]
fn verified_queue_tail_uses_a_mask_in_the_linked_executable() {
    let fixture = Fixture::new();
    let truss = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("queue-tail");
    let approved = fixture.0.join("approved-queue-tail");
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/queue-tail-build");
    for relative in [
        "package.truss",
        "package.lock",
        "main.truss",
        "packages/queue/tail/1.0.0/package.truss",
        "packages/queue/tail/1.0.0/module.truss",
        "packages/queue/ring-tail/1.0.0/package.truss",
        "packages/queue/ring-tail/1.0.0/module.truss",
    ] {
        for directory in [&package, &approved] {
            let destination = directory.join(relative);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(sources.join(relative), destination).unwrap();
        }
    }

    let baseline = fixture.0.join("rust-queue-tail");
    fixture.bootstrap(&package, &baseline);
    assert_eq!(
        fs::read(package.join("package.lock")).unwrap(),
        fs::read(approved.join("package.lock")).unwrap(),
    );
    succeed(Command::new(&baseline).output().unwrap());
    succeed(
        Command::new(&truss)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg("build")
            .output()
            .unwrap(),
    );
    let optimized = package.join("build/aarch64-apple-darwin/queue-tail");
    let verify = |image: &Path| {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .env("PATH", "/nonexistent")
            .current_dir(&approved)
            .args(["verify", "--image"])
            .arg(image)
            .output()
            .unwrap()
    };
    let report = succeed(verify(&optimized));
    assert!(String::from_utf8_lossy(&report).contains("verified main's call to index"));
    succeed(Command::new(&optimized).output().unwrap());

    let image = fs::read(&optimized).unwrap();
    let code = &image[machine_text_range(&image)];
    let mask = 0x9240_1d20_u32.to_le_bytes(); // AND X0, X9, #255
    assert!(
        code.as_chunks::<4>().0.contains(&mask),
        "optimized queue tail contains the decoded mask"
    );
    assert!(
        !code
            .as_chunks::<4>()
            .0
            .iter()
            .any(|word| { u32::from_le_bytes(*word) & 0xffe0_fc00 == 0x9ac0_0800 })
    );

    let replayed = fixture.0.join("replayed-queue-tail");
    succeed(
        Command::new(&truss)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(["build", "--replay-only", "--output"])
            .arg(&replayed)
            .output()
            .unwrap(),
    );
    assert!(image == fs::read(&replayed).unwrap());

    let cache = package.join("build/aarch64-apple-darwin/.proof-cache");
    let retained = fs::read(&cache).unwrap();
    let missing = without_affine_certificate(&retained, &queue_range_certificate_key());
    fs::write(&cache, &missing).unwrap();
    let without_range = fixture.0.join("queue-tail-without-range-certificate");
    let rejected = Command::new(&truss)
        .env("PATH", "/nonexistent")
        .current_dir(&package)
        .args([
            "build",
            "--replay-only",
            "--diagnostic-format=json",
            "--output",
        ])
        .arg(&without_range)
        .output()
        .unwrap();
    assert_rejected(&rejected, &["proof.stale-evidence"]);
    assert!(!without_range.exists());
    assert_eq!(fs::read(&cache).unwrap(), missing);
    fs::write(&cache, retained).unwrap();

    let compiler_package = fixture.0.join("compiler");
    let encoder = compiler_package.join("modulo_native.truss");
    let source = fs::read_to_string(&encoder).unwrap();
    let immediate = "a64_immediate(A64_AND_LOW, destination, dividend, width - 1)";
    assert_eq!(source.matches(immediate).count(), 1);
    fs::write(
        &encoder,
        source.replace(
            immediate,
            "a64_immediate(A64_AND_LOW, destination, dividend, width)",
        ),
    )
    .unwrap();
    let wrong_compiler = fixture.0.join("compiler-with-wrong-mask");
    fixture.bootstrap(&compiler_package, &wrong_compiler);
    let tampered = fixture.0.join("wrong-tail-mask");
    succeed(
        Command::new(&wrong_compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(["build", "--output"])
            .arg(&tampered)
            .output()
            .unwrap(),
    );
    let changed = fs::read(&tampered).unwrap();
    let wrong_mask = 0x9240_2120_u32.to_le_bytes(); // AND X0, X9, #511
    assert!(
        changed[machine_text_range(&changed)]
            .as_chunks::<4>()
            .0
            .contains(&wrong_mask)
    );
    let rejection = verify(&tampered);
    assert!(!rejection.status.success(), "{rejection:?}");
    assert!(
        String::from_utf8_lossy(&rejection.stderr).contains("native return"),
        "{rejection:?}"
    );
}

#[test]
fn offline_provider_release_replays_the_same_caller_proof_after_swap() {
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let approved = fixture.0.join("approved");
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&approved).unwrap();
    fs::create_dir(&mirror).unwrap();
    let caller = mirror.join("caller.proof");
    let source = r#"
function wrapped_index(head: UInt8, length: UInt8) -> UInt8
    imports Tail = QueueTail
    requires head >= 250 and length >= 6
    ensures to_natural(result) == to_natural(head) + to_natural(length) - 256
{
    Tail.index(head, length)
}

function main() -> UInt8
    ensures to_natural(result) == 0
{
    wrapped_index(250, 6)
}
"#;
    let probe = r#"
function identity_probe(value: UInt8) -> UInt8 ensures result == value terminates { value }

function main() -> UInt8 imports Tail = QueueTail {
    identity_probe(identity_probe(Tail.index(41, 3)))
}
"#;
    fs::write(approved.join("main.truss"), source).unwrap();
    let contract = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/queue-tail-build/packages/queue/tail/1.0.0/module.truss"),
    )
    .unwrap();
    let mut artifacts = Vec::new();
    for (provider, imports, body) in [
        (
            "alice/masked-tail",
            "",
            "UInt8((UInt16(head) + UInt16(length)) modulo 256)",
        ),
        (
            "bob/branch-tail",
            "imports Helper = Auxiliary",
            "let total = UInt16(Helper.identity(head)) + UInt16(length)\n\
             if total >= 256 { UInt8(total - 256) } else { UInt8(total) }",
        ),
    ] {
        let number = artifacts.len();
        let producer = fixture.0.join(format!("producer-{number}"));
        for (package, module) in [
            ("queue/tail", contract.clone()),
            (
                provider,
                format!(
                    "implementation RingTail of QueueTail {{\n\
                     function index(head: UInt8, length: UInt8) -> UInt8 {imports} {{ {body} }}\n}}\n"
                ),
            ),
        ] {
            let directory = producer.join("packages").join(package).join("1.0.0");
            fs::create_dir_all(&directory).unwrap();
            fs::write(
                directory.join("package.truss"),
                format!("package \"{package}\" {{}}\n"),
            )
            .unwrap();
            fs::write(directory.join("module.truss"), module).unwrap();
        }
        if number == 1 {
            // This extra binding shifts the caller's typed function index and
            // switches the package lock format to a transitive snapshot.
            for (package, module) in [
                (
                    "bob/auxiliary",
                    "contract Auxiliary { function identity(x: UInt8) -> UInt8 ensures result == x terminates }",
                ),
                (
                    "bob/identity",
                    "implementation Identity of Auxiliary { function identity(x: UInt8) -> UInt8 { x } }",
                ),
            ] {
                let directory = producer.join("packages").join(package).join("1.0.0");
                fs::create_dir_all(&directory).unwrap();
                fs::write(
                    directory.join("package.truss"),
                    format!("package \"{package}\" {{}}\n"),
                )
                .unwrap();
                fs::write(directory.join("module.truss"), module).unwrap();
            }
            fs::write(
                producer.join("packages/bob/branch-tail/1.0.0/package.truss"),
                r#"package "bob/branch-tail" {
                    requires Auxiliary from "bob/auxiliary" version "1.0.0"
                    bind Auxiliary to provider "bob/identity" version "1.0.0"
                }"#,
            )
            .unwrap();
        }
        let manifest = format!(
            "package \"queue-release\" {{\n\
             requires QueueTail from \"queue/tail\" version \"1.0.0\"\n\
             bind QueueTail to provider \"{provider}\" version \"1.0.0\"\n}}\n"
        );
        let build = |source: &str, manifest: &str, name: &str| {
            fs::write(producer.join("main.truss"), source).unwrap();
            fs::write(producer.join("package.truss"), manifest).unwrap();
            succeed(provider_cli(&producer, "lock", &[]));
            let lock = fs::read(producer.join("package.lock")).unwrap();
            let image = mirror.join(format!("{name}-{number}"));
            succeed(
                Command::new(&compiler)
                    .env_clear()
                    .env("PATH", "/nonexistent")
                    .current_dir(&producer)
                    .args(["build", "-o"])
                    .arg(&image)
                    .output()
                    .unwrap(),
            );
            (image, lock)
        };
        let (probe_image, probe_lock) = build(
            probe,
            &manifest.replace("queue-release", "queue-probe"),
            "probe",
        );
        let probe_report = String::from_utf8(succeed(provider_cli(
            &producer,
            "verify",
            &["--image".as_ref(), probe_image.as_os_str()],
        )))
        .unwrap();
        let release = mirror.join(format!("provider-{number}.truss-release"));
        succeed(provider_cli(
            &producer,
            "publish-provider",
            &[
                "--image".as_ref(),
                probe_image.as_os_str(),
                "-o".as_ref(),
                release.as_os_str(),
            ],
        ));
        let (image, lock) = build(source, &manifest, "queue");
        assert_ne!(probe_lock, lock);
        if number == 0 {
            succeed(provider_cli(
                &producer,
                "prove-caller",
                &["-o".as_ref(), caller.as_os_str()],
            ));
        }
        fs::remove_dir_all(&producer).unwrap();
        artifacts.push((manifest, lock, image, release, probe_report));
    }

    let caller_bytes = fs::read(&caller).unwrap();
    let caller_pin = sha256(&caller_bytes).to_string();
    let cache_count = |cache: &[u8]| u32::from_le_bytes(cache[8..12].try_into().unwrap());
    let caller_cache_offset = 8 + "aarch64-apple-darwin".len() + 2 * 32 + 4;
    assert!(cache_count(&caller_bytes[caller_cache_offset..]) > 0);
    let check = |release: &Path, provider_pin: &str, caller_pin: &str, image: &Path| {
        check_provider_release(&approved, release, provider_pin, &caller, caller_pin, image)
    };
    for (number, (manifest, lock, image, release, probe_report)) in artifacts.iter().enumerate() {
        fs::write(approved.join("package.truss"), manifest).unwrap();
        fs::write(approved.join("package.lock"), lock).unwrap();
        let release_pin = sha256(&fs::read(release).unwrap()).to_string();
        let report =
            String::from_utf8(succeed(check(release, &release_pin, &caller_pin, image))).unwrap();
        assert!(report.contains("replayed provider and caller evidence"));
        assert!(report.contains(&format!("caller-sha256 {caller_pin}")));
        assert_eq!(fs::read(&caller).unwrap(), caller_bytes);
        assert!(!approved.join("packages").exists());
        assert!(!approved.join("build").exists());
        if number == 1 {
            assert_ne!(
                checked_function_range(probe_report, "index").start,
                checked_function_range(&report, "index").start
            );
        }
        succeed(Command::new(image).output().unwrap());
    }

    let (_, _, wrong_image, wrong_release, _) = &artifacts[0];
    let (_, _, image, release, _) = &artifacts[1];
    let release_bytes = fs::read(release).unwrap();
    let release_pin = sha256(&release_bytes).to_string();
    let wrong_release_pin = sha256(&fs::read(wrong_release).unwrap()).to_string();
    let reject = |output: Output, message: &str| {
        assert!(
            !output.status.success(),
            "provider check accepted evidence expected to fail with {message:?}"
        );
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(stderr.contains(message), "{stderr}");
    };
    reject(
        check(wrong_release, &wrong_release_pin, &caller_pin, image),
        "release is missing package",
    );
    reject(
        check(release, &release_pin, &caller_pin, wrong_image),
        "lock identity differs",
    );
    reject(
        check(&mirror.join("missing"), &release_pin, &caller_pin, image),
        "missing pinned input",
    );

    let cache_offset = release_bytes
        .windows(8)
        .position(|w| w == b"TRAFP\x01\0\0")
        .unwrap();
    assert!(cache_count(&release_bytes[cache_offset..]) > 0);
    let length_offset = cache_offset - 4;
    let word =
        |offset| u32::from_le_bytes(release_bytes[offset..offset + 4].try_into().unwrap()) as usize;
    let length = word(length_offset);
    let linked_report =
        String::from_utf8(succeed(check(release, &release_pin, &caller_pin, image))).unwrap();
    let linked_image = fs::read(image).unwrap();
    let linked_text = &linked_image[machine_text_range(&linked_image)];
    let mut legacy = release_bytes[..cache_offset + length].to_vec();
    assert!(legacy.starts_with(b"TRUSPR\x03\0aarch64-apple-darwin\x01"));
    legacy.remove(8 + "aarch64-apple-darwin".len()); // version 1 has no call ABI revision
    legacy[6] = 1;
    legacy.extend(2_u32.to_le_bytes());
    for (id, operation) in [(0_u32, "index"), (1, "identity")] {
        let body = &linked_text[checked_function_range(&linked_report, operation)];
        legacy.extend(id.to_le_bytes());
        legacy.extend((body.len() as u32).to_le_bytes());
        legacy.extend(body);
    }
    let legacy_release = mirror.join("legacy-release");
    fs::write(&legacy_release, &legacy).unwrap();
    succeed(check(
        &legacy_release,
        &sha256(&legacy).to_string(),
        &caller_pin,
        image,
    ));

    let mut body_offset = cache_offset + length + 4;
    for _ in 0..6 {
        body_offset += 4 + word(body_offset);
    }
    body_offset += 4 + word(body_offset) + 1; // argument width field and result width
    let body_length = word(body_offset);
    let body_offset = body_offset + 4;

    let mut changed = release_bytes.clone();
    changed[body_offset] ^= 1;
    let changed_release = mirror.join("changed-release");
    fs::write(&changed_release, &changed).unwrap();
    reject(
        check(&changed_release, &release_pin, &caller_pin, image),
        "differs from its approved SHA-256 pin",
    );
    reject(
        check(
            &changed_release,
            &sha256(&changed).to_string(),
            &caller_pin,
            image,
        ),
        "linked provider bodies differ",
    );

    let mut redirected = release_bytes.clone();
    let destination = b"bob/identity";
    let relocations = body_offset + body_length;
    assert!(word(relocations) > 0);
    let offset = relocations
        + redirected[relocations..]
            .windows(destination.len())
            .position(|w| w == destination)
            .unwrap();
    assert_eq!(redirected[offset - 5], 1);
    assert_eq!(word(body_offset + word(offset - 9)), 0x9400_0000);
    redirected[offset + destination.len() - 1] = b'x';
    fs::write(&changed_release, &redirected).unwrap();
    reject(
        check(
            &changed_release,
            &sha256(&redirected).to_string(),
            &caller_pin,
            image,
        ),
        "linked provider bodies differ",
    );

    let mut retagged = release_bytes.clone();
    let provider_source = b"let total = UInt16(Helper.identity(head)) + UInt16(length)";
    let offset = retagged
        .windows(provider_source.len())
        .position(|w| w == provider_source)
        .unwrap();
    retagged[offset + provider_source.len() - 2] = b'x';
    fs::write(&changed_release, &retagged).unwrap();
    reject(
        check(
            &changed_release,
            &sha256(&retagged).to_string(),
            &caller_pin,
            image,
        ),
        "dependency or manifest pin mismatch",
    );

    // Keep a well-formed proof cache header and re-pin the resulting artifact.
    // The consumer must still refuse to regenerate the absent certificates.
    let mut stripped = release_bytes;
    stripped.splice(cache_offset + 12..cache_offset + length, []);
    stripped[length_offset..cache_offset].copy_from_slice(&12_u32.to_le_bytes());
    stripped[cache_offset + 8..cache_offset + 12].fill(0);
    fs::write(&changed_release, &stripped).unwrap();
    reject(
        check(
            &changed_release,
            &sha256(&stripped).to_string(),
            &caller_pin,
            image,
        ),
        "provider evidence replay failed",
    );

    let offset = caller_cache_offset;
    let length = u32::from_le_bytes(caller_bytes[offset - 4..offset].try_into().unwrap()) as usize;
    let mut stripped_caller = caller_bytes.clone();
    stripped_caller.splice(offset + 12..offset + length, []);
    stripped_caller[offset - 4..offset].copy_from_slice(&12_u32.to_le_bytes());
    stripped_caller[offset + 8..offset + 12].fill(0);
    fs::write(&caller, &stripped_caller).unwrap();
    reject(
        check(
            release,
            &release_pin,
            &sha256(&stripped_caller).to_string(),
            image,
        ),
        "caller evidence replay failed",
    );
}

#[test]
fn provider_release_reuses_relocated_opaque_bodies_in_a_different_caller() {
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&mirror).unwrap();
    let caller_evidence = mirror.join("caller.proof");
    let publisher_source = r#"
function main() -> UInt8 imports Q = ByteQueue {
    let mutable queue = Q.empty()
    let capacity = Q.capacity()
    let limit = Q.limit()
    let pushed = Q.push(&mutable queue, 73)
    let value = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    if capacity == limit and value == 73 { 0 } else { 1 }
}
"#;
    let caller_source = r#"
function main() -> UInt8 imports Q = ByteQueue {
    let mutable queue = Q.empty()
    let capacity = Q.capacity()
    proof { assert capacity == 4 }
    let first = Q.push(&mutable queue, 17)
    let second = Q.push(&mutable queue, 29)
    let a = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    let b = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    if a == 17 and b == 29 { 0 } else { 1 }
}
"#;
    let contract = include_str!("fixtures/queue-contract.truss").replace(
        "    function compare(",
        "    function limit() -> UnsignedWord ensures result == 4 terminates\n    function compare(",
    );
    let ring = include_str!("fixtures/ring-provider.truss").replace(
        "    function compare(",
        "    function limit() -> UnsignedWord { 4 }\n    function compare(",
    );
    let padded = ring
        .replace("implementation Ring", "implementation Padded")
        .replace(
            "head: UnsignedWord, length: UnsignedWord, slots: [UInt8; 4]",
            "slots: [UInt8; 4], padding: [UInt8; 8], length: UnsignedWord, head: UnsignedWord",
        )
        .replace("slots: [0; 4] }", "slots: [0; 4], padding: [0; 8] }");
    let mut first_caller_pin = None;
    for (provider, implementation) in [("alice/ring", ring.as_str()), ("bob/padded", &padded)] {
        let prepare = |directory: &Path, name: &str, source: &str| {
            for (package, module) in [
                ("net/byte-queue", contract.as_str()),
                (provider, implementation),
            ] {
                let dependency = directory.join("packages").join(package).join("1.0.0");
                fs::create_dir_all(&dependency).unwrap();
                fs::write(
                    dependency.join("package.truss"),
                    format!("package \"{package}\" {{}}\n"),
                )
                .unwrap();
                fs::write(dependency.join("module.truss"), module).unwrap();
            }
            fs::write(directory.join("main.truss"), source).unwrap();
            fs::write(
                directory.join("package.truss"),
                format!(
                    "package \"{name}\" {{\n\
                    requires ByteQueue from \"net/byte-queue\" version \"1.0.0\"\n\
                    bind ByteQueue to provider \"{provider}\" version \"1.0.0\"\n}}\n"
                ),
            )
            .unwrap();
            succeed(provider_cli(directory, "lock", &[]));
            let image = mirror.join(name);
            succeed(
                Command::new(&compiler)
                    .env_clear()
                    .env("PATH", "/nonexistent")
                    .current_dir(directory)
                    .args(["build", "-o"])
                    .arg(&image)
                    .output()
                    .unwrap(),
            );
            image
        };
        let publisher = fixture.0.join("publisher");
        let caller = fixture.0.join("caller-author");
        let approved = fixture.0.join("approved");
        let publisher_image = prepare(&publisher, "publisher-probe", publisher_source);
        let caller_image = prepare(&caller, "queue-application", caller_source);
        succeed(Command::new(&publisher_image).output().unwrap());
        succeed(Command::new(&caller_image).output().unwrap());
        let publisher_report = String::from_utf8(succeed(provider_cli(
            &publisher,
            "verify",
            &["--image".as_ref(), publisher_image.as_os_str()],
        )))
        .unwrap();
        let release = mirror.join("opaque-queue.release");
        succeed(provider_cli(
            &publisher,
            "publish-provider",
            &[
                "--image".as_ref(),
                publisher_image.as_os_str(),
                "-o".as_ref(),
                release.as_os_str(),
            ],
        ));
        if first_caller_pin.is_none() {
            succeed(provider_cli(
                &caller,
                "prove-caller",
                &["-o".as_ref(), caller_evidence.as_os_str()],
            ));
        }
        let proof = fs::read(&caller_evidence).unwrap();
        let certificates = proof
            .windows(8)
            .position(|window| window == b"TRAFP\x01\0\0")
            .unwrap()
            + 8;
        assert_ne!(&proof[certificates..certificates + 4], &[0; 4]);
        let caller_pin = sha256(&proof).to_string();
        assert_eq!(
            &caller_pin,
            first_caller_pin.get_or_insert_with(|| caller_pin.clone())
        );
        fs::create_dir(&approved).unwrap();
        for file in ["main.truss", "package.truss", "package.lock"] {
            fs::copy(caller.join(file), approved.join(file)).unwrap();
        }
        assert_ne!(
            fs::read(publisher.join("package.lock")).unwrap(),
            fs::read(approved.join("package.lock")).unwrap()
        );
        fs::remove_dir_all(publisher).unwrap();
        fs::remove_dir_all(caller).unwrap();

        let release_pin = sha256(&fs::read(&release).unwrap()).to_string();
        let checked = String::from_utf8(succeed(check_provider_release(
            &approved,
            &release,
            &release_pin,
            &caller_evidence,
            &caller_pin,
            &caller_image,
        )))
        .unwrap();
        assert!(checked.contains(&format!("caller-sha256 {caller_pin}")));
        assert_eq!(fs::read(&caller_evidence).unwrap(), proof);
        assert!(
            ["push", "pop"].into_iter().all(|operation| {
                checked_function_range(&publisher_report, operation).start
                    != checked_function_range(&checked, operation).start
            }),
            "expected the reached provider functions to have moved in the consumer image"
        );
        assert!(publisher_report.contains("function limit at "));
        assert!(!checked.contains("function limit at "));
        fs::remove_dir_all(approved).unwrap();
    }
}

fn checked_function_range(report: &str, function: &str) -> std::ops::Range<usize> {
    let prefix = format!("function {function} at __text+");
    let (start, end) = report
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .unwrap_or_else(|| panic!("missing {function} in {report}"))
        .split_once("..")
        .unwrap();
    let offset = |hex: &str| usize::from_str_radix(hex.strip_prefix("0x").unwrap(), 16).unwrap();
    offset(start)..offset(end)
}

#[test]
fn native_remainder_masks_unsigned_power_of_two_literals() {
    let fixture = Fixture::new();
    let truss = fixture.stage_one();
    let source = r#"
function wide_dividend(value: UInt16) -> UInt16 terminates {
    value modulo 256
}

function high_power(value: UInt64) -> UInt64 terminates {
    value modulo 9223372036854775808
}

function signed_dividend(value: Int64) -> Int64 terminates {
    value modulo 256
}

function odd_divisor(head: UInt8, length: UInt8) -> UInt8 terminates {
    UInt8((UInt16(head) + UInt16(length)) modulo 255)
}

function different_divisors(value: UInt8, smaller: Bool) -> UInt8 terminates {
    let divisor: UInt16 = if smaller { 128 } else { 256 }
    UInt8(UInt16(value) modulo divisor)
}

function main() -> UInt8 {
    if wide_dividend(255) == 255 and wide_dividend(256) == 0 and wide_dividend(700) == 188
        and wide_dividend(65535) == 255
        and high_power(9223372036854775808) == 0 and high_power(18446744073709551615) == 9223372036854775807
        and signed_dividend(-700) == 68 and odd_divisor(250, 10) == 5
        and different_divisors(200, true) == 72 and different_divisors(200, false) == 200
    { 0 } else { 1 }
}
"#;
    let image = succeed(fixture.compile(&truss, source.as_bytes()));
    let code = &image[machine_text_range(&image)];
    let mut masks = Vec::new();
    let mut unsigned_divisions = 0;
    let mut signed_divisions = 0;
    for &word in code.as_chunks::<4>().0 {
        let instruction = u32::from_le_bytes(word);
        if instruction & 0xffff_0000 == 0x9240_0000 {
            masks.push(((instruction >> 10) & 63) + 1);
        }
        match instruction & 0xffe0_fc00 {
            0x9ac0_0800 => unsigned_divisions += 1,
            0x9ac0_0c00 => signed_divisions += 1,
            _ => {}
        }
    }
    masks.sort_unstable();
    assert_eq!(masks, [8, 63]);
    assert_eq!(unsigned_divisions, 2);
    assert_eq!(signed_divisions, 1);
    let executable = fixture.save_executable(&image, "generic-remainder");
    succeed(Command::new(executable).output().unwrap());
}

const PROGRAM: &str = r#"
function next(value: UnsignedWord) -> UnsignedWord {
    value + 1
}

function main() -> UInt8 effects { write_stdout } {
    let mutable index: UnsignedWord = 0
    let mutable sum: UnsignedWord = 0
    while index < 5 {
        sum = sum + next(index)
        index = index + 1
    }
    if sum == 15 {
        write_byte(UInt8(sum + 50))
        return 0
    }
    1
}
"#;

#[test]
fn stage_one_compiles_standalone_source_to_working_native_code() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();

    let image = succeed(fixture.compile(&compiler, PROGRAM.as_bytes()));
    assert_eq!(
        image,
        succeed(fixture.compile(&compiler, PROGRAM.as_bytes())),
        "identical source should produce identical executables"
    );
    let native = fixture.save_executable(&image, "native");

    let package = fixture.0.join("reference");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"reference\" {}").unwrap();
    fs::write(package.join("main.truss"), PROGRAM).unwrap();
    let reference = fixture.0.join("reference-native");
    fixture.bootstrap(&package, &reference);

    let actual = succeed(Command::new(native).output().unwrap());
    assert_eq!(actual, b"A");
    assert_eq!(actual, succeed(Command::new(reference).output().unwrap()));
}

#[test]
fn stage_one_rejects_lexical_type_and_effect_errors_before_emission() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    for (source, expected) in [
        ("function main() -> UInt8 { @ }", 3),
        ("function main() -> UInt8 { true }", 4),
        ("function main() -> UInt8 { write_byte(65); 0 }", 4),
        (
            "function main() -> UInt8 { helper() } function helper(value: UInt8) -> UInt8 { value }",
            4,
        ),
    ] {
        let output = fixture.compile(&compiler, source.as_bytes());
        assert_eq!(output.status.code(), Some(expected), "{source}");
        assert!(
            output.stdout.is_empty(),
            "rejected source emitted an executable: {source}"
        );
    }
}

#[test]
fn stage_one_preserves_file_boundaries_in_packages() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("boundary");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"boundary\" {}").unwrap();
    fs::write(
        package.join("first.truss"),
        "// final comment without a newline",
    )
    .unwrap();
    fs::write(
        package.join("second.truss"),
        "function main() -> UInt8 { 0 }",
    )
    .unwrap();
    let command = |action: &str| {
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    succeed(command("lock"));
    succeed(command("check"));

    fs::write(
        package.join("second.truss"),
        "\nfunction main() -> UInt8 { absent() }",
    )
    .unwrap();
    let failure = command("check");
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    let diagnostic = String::from_utf8_lossy(&failure.stderr);
    assert!(diagnostic.contains("second.truss:2:"), "{diagnostic}");

    fs::write(
        package.join("second.truss"),
        "\nfunction main() -> UInt8 {\n    proof {\n        assert 0 > 1\n    }\n    0\n}",
    )
    .unwrap();
    let failure = command("check");
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    let diagnostic = String::from_utf8_lossy(&failure.stderr);
    assert!(diagnostic.contains("second.truss:4:"), "{diagnostic}");
    assert!(diagnostic.contains("prove this assertion"), "{diagnostic}");

    fs::write(package.join("first.truss"), "function main() -> UInt8 {").unwrap();
    fs::write(package.join("second.truss"), "0 }").unwrap();
    let failure = command("check");
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    assert!(failure.stdout.is_empty());
}

#[test]
fn both_compilers_resolve_associated_types_from_scoped_packages() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("app");
    let interface = package.join("packages/lib/status/1.0.0");
    let provider = package.join("packages/impl/status/1.0.0");
    fs::create_dir_all(&interface).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "app" {
    requires Status from "lib/status" version "1.0.0"
    bind Status to provider "impl/status" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(interface.join("package.truss"), "package \"lib/status\" {}").unwrap();
    fs::write(provider.join("package.truss"), "package \"impl/status\" {}").unwrap();
    fs::write(
        interface.join("module.truss"),
        r#"
const DEFAULT: UInt8 = 42
record Message { body: UInt8 }
contract Status {
    enum Notice { Ready, Busy }
    function status() -> Notice
    function message() -> Message
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        r#"implementation Native of Status {
    function status() -> Notice { Ready }
    function message() -> Message { Message { body: DEFAULT } }
}"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function check_notice(value: S.Notice) -> Bool imports S = Status {
    match value { Ready => true, Busy => false }
}
function check_message(value: S.Message) -> Bool imports S = Status {
    value.body == 42
}
function main() -> UInt8 imports S = Status {
    if check_notice(S.status()) and check_message(S.message()) { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    let command = |executable: &Path, action: &str| {
        Command::new(executable)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    succeed(command(&compiler, "lock"));
    for executable in [&compiler, Path::new(env!("CARGO_BIN_EXE_truss"))] {
        succeed(command(executable, "check"));
        succeed(command(executable, "run"));
    }
}

#[test]
fn stage_one_compiles_audited_external_byte_io() {
    use std::os::unix::process::ExitStatusExt;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
external function receive(descriptor: UInt32, data: &mutable Slice<UInt8>) -> UnsignedWord
    effects { write(data), host_io } = "read";
external function send(descriptor: UInt32, data: &Slice<UInt8>) -> UnsignedWord
    effects { host_io, read(data) } = "write";
external function unused_close(descriptor: UInt32) -> UInt32
    effects { host_io } = "close";

function main() -> UInt8 effects { host_io } {
    let mutable buffer: [UInt8; 4] = ['!'; 4]
    let count = receive(0, &mutable buffer[1..3])
    if count != 2 { return 1 }
    if send(1, &buffer) != 4 { return 2 }
    if send(1, (&buffer[1..1 + count])) != count { return 3 }
    0
}
"#;
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let mut premises = b"TRUSSE\0\x01".to_vec();
    premises.extend_from_slice(&1u32.to_le_bytes());
    premises.extend_from_slice(&1u32.to_le_bytes());
    let names = [
        b"darwin.libSystem.write.shared-byte-span.v1".as_slice(),
        b"darwin.libSystem.read.exclusive-byte-span.v1".as_slice(),
    ];
    let payload_bytes = 4 + names.iter().map(|name| 4 + name.len()).sum::<usize>();
    premises.extend_from_slice(&(payload_bytes as u32).to_le_bytes());
    premises.extend_from_slice(&2u32.to_le_bytes());
    for name in names {
        premises.extend_from_slice(&(name.len() as u32).to_le_bytes());
        premises.extend_from_slice(name);
    }
    assert!(image.windows(premises.len()).any(|bytes| bytes == premises));
    let application = fixture.save_executable(&image, "external-byte-io");
    assert_eq!(succeed(fixture.compile(&application, b"AZ")), b"!AZ!AZ");
    assert_eq!(fixture.compile(&application, b"A").status.code(), Some(1));

    for bounds in ["4..3", "1..5"] {
        let out_of_bounds = source.replace("1..3", bounds);
        let image = succeed(fixture.compile(&compiler, out_of_bounds.as_bytes()));
        let app = fixture.save_executable(&image, &format!("external-invalid-{bounds}"));
        let failure = fixture.compile(&app, b"AZ");
        assert_eq!(failure.status.signal(), Some(5));
        assert!(failure.stdout.is_empty());
    }

    let missing_effect = source.replace(
        "function main() -> UInt8 effects { host_io }",
        "function main() -> UInt8",
    );
    let failure = fixture.compile(&compiler, missing_effect.as_bytes());
    assert_eq!(failure.status.code(), Some(4));
    assert!(String::from_utf8_lossy(&failure.stderr).contains("undeclared effect"));
    assert!(failure.stdout.is_empty());

    for binding in [
        source.replace("= \"read\"", "= \"open\""),
        source.replace("write(data), host_io", "read(data), host_io"),
        source.replace("descriptor: UInt32", "descriptor: UInt8"),
    ] {
        let failure = fixture.compile(&compiler, binding.as_bytes());
        assert_eq!(failure.status.code(), Some(4));
        assert!(String::from_utf8_lossy(&failure.stderr).contains("unaudited host binding"));
        assert!(failure.stdout.is_empty());
    }
}

#[test]
fn stage_one_checks_the_extent_of_external_c_strings() {
    use std::os::unix::process::ExitStatusExt;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
external function open_path(path: &Slice<UInt8>, flags: UInt32, mode: UInt16) -> UInt32
    effects { host_io, read(path) } = "open"
external function close_fd(descriptor: UInt32) -> UInt32 effects { host_io } = "close"

function main() -> UInt8 effects { host_io } {
    let descriptor = open_path(&"/dev/null\0", 0, 0)
    if descriptor == 4294967295 { return 1 }
    if close_fd(descriptor) != 0 { return 2 }
    0
}
"#;
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let executable = fixture.save_executable(&image, "external-c-string");
    assert!(succeed(Command::new(executable).output().unwrap()).is_empty());

    for (index, invalid) in ["", "/dev/null"].into_iter().enumerate() {
        let no_terminator = source.replace("/dev/null\\0", invalid);
        let image = succeed(fixture.compile(&compiler, no_terminator.as_bytes()));
        let executable =
            fixture.save_executable(&image, &format!("external-invalid-c-string-{index}"));
        let output = Command::new(executable).output().unwrap();
        assert_eq!(output.status.signal(), Some(5));
    }
}

#[test]
fn truss_backend_emits_native_wide_arrays_and_pair_arguments() {
    let fixture = Fixture::new();
    let package = fixture.0.join("backend");
    compiler_package::copy_to(&package);
    let entry = package.join("main.truss");
    let compiler_main = fs::read_to_string(&entry).unwrap();
    let (declarations, compiler_body) = compiler_main.split_once("function main(").unwrap();

    let records: [[u64; 4]; 26] = [
        [1, 5, 3, 3], // helper takes pointer, length, index
        [4, 0, 0, 0],
        [4, 1, 0, 0],
        [4, 2, 0, 0],
        [17, 64, 0, 0],
        [2, 1, 0, 0],
        [1, 4, 4, 0], // entry's first two locals hold the array descriptor
        [3, 0x1234_5678_9abc_def0, 0, 0],
        [16, 2, 2, 64], // repeat the value into two backing words
        [5, 1, 0, 0],
        [5, 0, 0, 0],
        [4, 0, 0, 0],
        [4, 1, 0, 0],
        [3, 1, 0, 0],
        [10, 5, 3, 1],
        [3, 0x1234_5678_9abc_def0, 0, 0],
        [30, 0, 0, 0],
        [9, 1, 0, 0], // reject a corrupted full-width value
        [3, 90, 0, 0],
        [12, 0, 0, 0],
        [3, 0, 0, 0],
        [2, 1, 0, 0],
        [7, 1, 0, 0],
        [3, 1, 0, 0],
        [2, 1, 0, 0],
        [13, 0, 0, 0],
    ];
    let words: Vec<_> = records.iter().flatten().map(u64::to_string).collect();
    fs::write(
        entry,
        format!(
            "{declarations}function compiler_entry({compiler_body}\n\
             function main() -> UInt8 effects {{ write_stdout }} {{\n\
             let words: [UnsignedWord; {length}] = [{words}]\n\
             if emit_program(&words, {length}, 4) {{ 0 }} else {{ 1 }}\n}}\n",
            length = words.len(),
            words = words.join(", "),
        ),
    )
    .unwrap();

    let generator = fixture.0.join("generator");
    fixture.bootstrap(&package, &generator);
    let assembly = succeed(Command::new(generator).output().unwrap());
    let program = fixture.link(&assembly, "wide-array");
    assert_eq!(succeed(Command::new(program).output().unwrap()), b"Z");
}

const FRAME_PROVIDER_SOURCE: &str = "packages/net/big-endian-frame-length/1.0.0/big_endian.truss";

fn copy_frame_package(frame: &Path) {
    let reference = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/frame-check");
    for file in [
        "package.truss",
        "package.lock",
        "main.truss",
        "packages/net/frame-length/1.0.0/package.truss",
        "packages/net/frame-length/1.0.0/frame_length.truss",
        "packages/net/big-endian-frame-length/1.0.0/package.truss",
        FRAME_PROVIDER_SOURCE,
    ] {
        let destination = frame.join(file);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::copy(reference.join(file), destination).unwrap();
    }
}

#[test]
fn package_cli_resolves_locked_local_inputs_offline() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let frame = fixture.0.join("frame");
    copy_frame_package(&frame);
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&frame)
                    .args(args),
            )
        };

        succeed(run(&["check", "--offline", "--locked"]));
        succeed(run(&["batch", "check", "."]));
    }
}

#[test]
fn package_cli_rebuilds_the_compiler_and_runs_an_application() {
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let compiler = fixture.0.join("compiler");
    let rust_lock = fs::read(compiler.join("package.lock")).unwrap();
    let compiler_source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../compiler");
    assert_eq!(
        rust_lock,
        package_lock::project(&compiler_source, "aarch64-apple-darwin")
    );
    let run = |tool: &Path, action: &str, package: &Path, args: &[&str]| {
        Command::new(tool)
            .env("PATH", "/nonexistent")
            .arg(action)
            .arg(package)
            .args(args)
            .output()
            .unwrap()
    };
    succeed(run(&stage_one, "lock", &compiler, &[]));
    assert_eq!(fs::read(compiler.join("package.lock")).unwrap(), rust_lock);
    let stage_two = fixture.0.join("package-stage-two");
    let stage_three = compiler.join("build/aarch64-apple-darwin/truss-compiler");
    succeed(run(
        &stage_one,
        "build",
        &compiler,
        &["-o", stage_two.to_str().unwrap()],
    ));
    succeed(run(&stage_two, "build", &compiler, &[]));
    assert!(fs::read(&stage_two).unwrap() == fs::read(&stage_three).unwrap());
    succeed(run(&stage_two, "check", &compiler, &["--replay-only"]));
    let image = succeed(fixture.compile(&stage_three, PROGRAM.as_bytes()));
    let standalone = fixture.save_executable(&image, "stage-three-standalone");
    assert_eq!(succeed(Command::new(standalone).output().unwrap()), b"A");

    let application = fixture.0.join("application");
    fs::create_dir(&application).unwrap();
    fs::write(application.join("package.truss"), "package \"sample\" {}").unwrap();
    fs::write(
        application.join("main.truss"),
        r#"
external function count() -> UnsignedWord effects { host_io } = "process_argc"
external function copy(index: UnsignedWord, output: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(output) } = "process_copy_arg"
function main() -> UInt8 effects { host_io, read_stdin, write_stdout } {
    let mutable argument: [UInt8; 16] = [0; 16]
    if count() != 3 or copy(1, &mutable argument) != 10
        or argument[3] != ' ' or copy(2, &mutable argument) != 1
    { return 1 }
    write_byte(UInt8(read_byte()))
    37
}
"#,
    )
    .unwrap();
    succeed(run(&stage_three, "lock", &application, &[]));
    succeed(run(&stage_three, "check", &application, &[]));
    let input = fixture.0.join("program-input");
    fs::write(&input, b"A").unwrap();
    let output = Command::new(&stage_three)
        .env("PATH", "/nonexistent")
        .arg("run")
        .arg(&application)
        .args(["--", "two words", ""])
        .stdin(File::open(input).unwrap())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(37), "{output:?}");
    assert_eq!(output.stdout, b"A");
    assert_eq!(
        fs::read_dir(application.join("build/aarch64-apple-darwin"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn self_hosted_compiler_checks_the_frame_contract_against_its_locked_provider() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let frame = fixture.0.join("frame");
    copy_frame_package(&frame);
    let provider = frame.join(FRAME_PROVIDER_SOURCE);
    fixture.bootstrap(&frame, &fixture.0.join("frame-reference"));
    let expected = fs::read(frame.join("package.lock")).unwrap();
    let run = |action: &str| {
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&frame)
            .arg(action)
            .output()
            .unwrap()
    };
    succeed(run("lock"));
    assert_eq!(fs::read(frame.join("package.lock")).unwrap(), expected);
    succeed(run("check"));
    succeed(run("run"));

    let original = fs::read_to_string(&provider).unwrap();
    for (from, to) in [
        ("<= 65535", "<= 65534"),
        ("bytes.len < 2", "bytes.len < 1"),
        ("Success(high * 256 + low)", "Success(0)"),
    ] {
        fs::write(&provider, original.replace(from, to)).unwrap();
        let stale = run("check");
        assert!(!stale.status.success(), "{stale:?}");
        assert!(String::from_utf8_lossy(&stale.stderr).contains("stale package.lock"));
        succeed(run("lock"));
        let rejected = run("check");
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("source verification"));
        fs::write(&provider, &original).unwrap();
        succeed(run("lock"));
    }
}

#[test]
fn independent_verifier_composes_checked_calls_with_computed_arguments() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("composition");
    let approved = fixture.0.join("approved-composition");
    let image = fixture.0.join("composition-native");
    fs::create_dir(&package).unwrap();
    fs::create_dir(&approved).unwrap();
    fs::write(package.join("package.truss"), "package \"composition\" {}").unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    value + 1
}

function adjust(value: UInt8) -> UInt8
    requires value < 254
    ensures result == value + 2
    terminates
{
    increment(value + 1)
}

function main() -> UInt8 {
    if adjust(40) == 42 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    let stage_one = |action| {
        let mut command = Command::new(&compiler);
        command
            .env("PATH", "/nonexistent")
            .arg(action)
            .arg(&package);
        command
    };
    succeed(stage_one("lock").output().unwrap());
    succeed(stage_one("build").arg("-o").arg(&image).output().unwrap());
    succeed(Command::new(&image).output().unwrap());
    for file in ["package.truss", "main.truss", "package.lock"] {
        fs::copy(package.join(file), approved.join(file)).unwrap();
    }
    fs::remove_dir_all(package).unwrap();
    let report = succeed(
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .env("PATH", "/nonexistent")
            .arg("verify")
            .arg(&approved)
            .arg("--image")
            .arg(&image)
            .output()
            .unwrap(),
    );
    let report = String::from_utf8(report).unwrap();
    for name in ["main", "adjust", "increment"] {
        assert!(
            report.contains(&format!("function {name} at __text+")),
            "{report}"
        );
    }
}

#[test]
fn independent_verifier_checks_a_self_hosted_package_against_pinned_inputs() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("scalar");
    let approved = fixture.0.join("approved");
    let image = fixture.0.join("scalar-native");
    let manifest = |provider: &str| {
        format!(
            "package \"scalar\" {{ requires Scalar from \"example/scalar\" version \"1\" \
             bind Scalar to provider \"{provider}\" version \"1\" }}"
        )
    };
    let main = "function main() -> UInt8 imports S = Scalar { S.increment(41) }";
    for directory in [&package, &approved] {
        fs::create_dir(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            manifest("example/saturating"),
        )
        .unwrap();
        fs::write(directory.join("main.truss"), main).unwrap();
        for (release, module) in [
            (
                "example/scalar",
                "contract Scalar { function increment(value: UInt8) -> UInt8 \
                 ensures (value < 255 and result == value + 1) or (value == 255 and result == 255) \
                 terminates }",
            ),
            (
                "example/saturating",
                "implementation Saturating of Scalar { function increment(value: UInt8) -> UInt8 \
                 { if value == 255 { value } else { value + 1 } } }",
            ),
            (
                "example/alternate",
                "implementation Alternate of Scalar { function increment(value: UInt8) -> UInt8 \
                 { if value < 255 { value + 1 } else { 255 } } }",
            ),
        ] {
            let dependency = directory.join("packages").join(release).join("1");
            fs::create_dir_all(&dependency).unwrap();
            fs::write(
                dependency.join("package.truss"),
                format!("package \"{release}\" {{}}"),
            )
            .unwrap();
            fs::write(dependency.join("module.truss"), module).unwrap();
        }
    }
    let lock = |directory: &Path| {
        succeed(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .arg("lock")
                .arg(directory)
                .output()
                .unwrap(),
        )
    };
    lock(&package);
    fs::copy(package.join("package.lock"), approved.join("package.lock")).unwrap();
    succeed(
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .arg("build")
            .arg(&package)
            .arg("-o")
            .arg(&image)
            .output()
            .unwrap(),
    );
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
    fs::remove_dir_all(&package).unwrap();
    let verify = || {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .env("PATH", "/nonexistent")
            .arg("verify")
            .arg(&approved)
            .arg("--image")
            .arg(&image)
            .output()
            .unwrap()
    };
    let report = succeed(verify());
    let report = String::from_utf8(report).unwrap();
    assert!(report.contains("verified main's call to increment"));
    assert!(
        report
            .lines()
            .any(|line| line == "target aarch64-apple-darwin")
    );
    assert!(
        report
            .lines()
            .any(|line| line.starts_with("scope import-free entry call"))
    );

    use truss::digest::sha256;
    let mut snapshot = b"truss-source-snapshot-v1\0".to_vec();
    for part in [b"main.truss".as_slice(), main.as_bytes()] {
        snapshot.extend_from_slice(&(part.len() as u64).to_le_bytes());
        snapshot.extend_from_slice(part);
    }
    for (label, bytes) in [
        ("image", fs::read(&image).unwrap()),
        ("source", snapshot),
        ("lock", fs::read(approved.join("package.lock")).unwrap()),
    ] {
        let expected = format!("{label}-sha256 {}", sha256(&bytes));
        assert!(report.lines().any(|line| line == expected), "{report}");
    }
    fs::write(
        approved.join("main.truss"),
        format!("{main}\n// Updated source."),
    )
    .unwrap();
    let rejected = verify();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("source identity"));

    fs::write(approved.join("main.truss"), main).unwrap();
    fs::write(
        approved.join("package.truss"),
        manifest("example/alternate"),
    )
    .unwrap();
    lock(&approved);
    let rejected = verify();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("lock identity"));
}

#[test]
fn stage_one_checks_dynamic_indices_and_slice_borrows() {
    use std::os::unix::process::ExitStatusExt;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let program = r#"
function update(data: &mutable Slice<UInt16>, index: UnsignedWord) -> ()
    effects { read(data), write(data) }
{
    data[index] = data[index] + 1
}


function main() -> UInt8 effects { read_stdin, write_stdout } {
    let mutable values: [UInt16; 2] = [64, 66]
    let index = UnsignedWord(read_byte())
    update(&mutable values, index)
    write_byte(UInt8(values[index]))
    0
}
"#;
    let image = succeed(fixture.compile(&compiler, program.as_bytes()));
    let application = fixture.save_executable(&image, "checked-index");
    assert_eq!(succeed(fixture.compile(&application, &[0])), b"A");
    let failure = fixture.compile(&application, &[2]);
    assert_eq!(failure.status.signal(), Some(5), "{failure:?}");
    assert!(failure.stdout.is_empty());

    let alias = r#"
function use_both(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> ()
    effects { write(output), read(input) }
{
    output[0] = input[0]
}

function main() -> UInt8 {
    let mutable storage: [UInt8; 1] = [65]
    use_both(&mutable storage, &storage)
    0
}
"#;
    let failure = fixture.compile(&compiler, alias.as_bytes());
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    assert!(failure.stdout.is_empty());
}

#[test]
fn both_compilers_replace_inline_array_fields_without_touching_neighbors() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
record Packet { before: UInt8, bytes: [UInt16; 5], after: UInt8 }

function replace(packet: &mutable Packet) -> ()
    effects { write(packet) }
    ensures packet.before == old(packet.before) and packet.after == old(packet.after)
{
    packet.bytes = [11, 12, 13, 14, 15]
}

function copy_first(to_buffer: &mutable Slice<UInt16>, from_buffer: &Slice<UInt16>) -> ()
    effects { write(to_buffer), read(from_buffer) }
{
    to_buffer[0] = from_buffer[0]
}

function main() -> UInt8 {
    let mutable packet = Packet { before: 9, bytes: [0; 5], after: 10 }
    packet.bytes = [7; 5]
    proof { assert packet.before == 9 and packet.after == 10 }
    if packet.bytes[4] != 7 { return 1 }
    replace(&mutable packet);
    proof { assert packet.before == 9 and packet.after == 10 }
    if packet.bytes[0] == 11 and packet.bytes[4] == 15 { 0 } else { 2 }
}
"#;
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let application = fixture.save_executable(&image, "inline-array-replace");
    succeed(Command::new(application).output().unwrap());

    let package = fixture.0.join("inline-array-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"inline-array-reference\" {}",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let reference = fixture.0.join("inline-array-reference-native");
    fixture.bootstrap(&package, &reference);
    succeed(Command::new(reference).output().unwrap());

    let aliased = source.replace(
        "replace(&mutable packet);",
        "copy_first(&mutable packet.bytes, &packet.bytes);",
    );
    let failure = fixture.compile(&compiler, aliased.as_bytes());
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    assert!(String::from_utf8_lossy(&failure.stderr).contains("conflicting borrow"));
    fs::write(package.join("main.truss"), aliased).unwrap();
    let failure = Command::new(env!("CARGO_BIN_EXE_truss"))
        .current_dir(&package)
        .arg("check")
        .output()
        .unwrap();
    assert!(!failure.status.success(), "{failure:?}");
    assert!(String::from_utf8_lossy(&failure.stderr).contains("alias"));
}

#[test]
fn both_compilers_preserve_aggregate_values_and_disjoint_record_borrows() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
record Pair { left: Cell, right: Cell }
record Cell { value: UInt8 }
enum Choice { Empty, Present(Pair) }
enum Fault { Missing }

function set(left: &mutable Cell, right: &mutable Cell) -> ()
    effects { write(left), write(right) }
{
    left.value = 19
    right.value = 23
}

function update(pair: &mutable Pair) -> () effects { write(pair) } {
    set(&mutable pair.left, &mutable pair.right);
}

function total(choice: Choice) -> Option<UInt8> {
    match choice {
        Present(pair) => Some(pair.left.value + pair.right.value),
        Empty => None,
    }
}

function require_value(value: Option<UInt8>) -> Result<UInt8, Fault> {
    match value { Some(byte) => Success(byte), None => Error(Missing) }
}

function main() -> UInt8 effects { write_stdout } {
    let mutable pair = Pair { right: Cell { value: 2 }, left: Cell { value: 1 } }
    let saved = pair
    update(&mutable pair);
    if saved.left.value != 1 or (&pair).right.value != 23 { return 1 }
    if match total(Choice.Empty) { None => false, Some(_) => true } { return 2 }
    match require_value(total(Present(pair))) {
        Success(byte) => {
            write_byte(byte + 23)
            0
        },
        Error(error) => match error { Missing => 3 },
    }
}
"#;
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let stage_one_native = fixture.save_executable(&image, "aggregate-native");

    let package = fixture.0.join("aggregate-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"aggregate-reference\" {}",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let stage_zero_native = fixture.0.join("aggregate-reference-native");
    fixture.bootstrap(&package, &stage_zero_native);

    let stage_one_result = succeed(Command::new(stage_one_native).output().unwrap());
    assert_eq!(stage_one_result, b"A");
    assert_eq!(
        stage_one_result,
        succeed(Command::new(stage_zero_native).output().unwrap())
    );
}

#[test]
fn stage_one_rejects_overlapping_record_borrows_without_emitting_code() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
record Pair { left: Cell, right: Cell }
record Cell { value: UInt8 }
function inspect(pair: &mutable Pair, left: &Cell) -> () { () }
function main() -> UInt8 {
    let mutable pair = Pair { left: Cell { value: 0 }, right: Cell { value: 0 } }
    inspect(&mutable pair, &pair.left);
    0
}
"#;
    let failure = fixture.compile(&compiler, source.as_bytes());
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    assert!(failure.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&failure.stderr).contains("conflicting borrow"),
        "{failure:?}"
    );
}

#[test]
fn both_compilers_evaluate_typed_constants_before_native_lowering() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
const VALUE: UInt8 = START + 11;
const START: UInt8 = 31
const LENGTH: UnsignedWord = COUNT + 1
const COUNT: UnsignedWord = 2
const SAFE: Bool = false and (START + 255 == 0) or VALUE == 42
const OUTPUT: UInt8 = if SAFE { VALUE + 23 } else { START + 255 }

function main() -> UInt8 effects { write_stdout } {
    let values: [UInt8; LENGTH] = [VALUE; LENGTH]
    if SAFE and values[2] == VALUE {
        write_byte(OUTPUT)
        return 0
    }
    1
}
"#;
    let stage_one_code = succeed(fixture.compile(&compiler, source.as_bytes()));
    let stage_one_native = fixture.save_executable(&stage_one_code, "constant-native");
    assert_eq!(
        succeed(Command::new(stage_one_native).output().unwrap()),
        b"A"
    );

    let package = fixture.0.join("constant-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"constant-reference\" {}",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let stage_zero_native = fixture.0.join("constant-reference-native");
    fixture.bootstrap(&package, &stage_zero_native);
    assert_eq!(
        succeed(Command::new(stage_zero_native).output().unwrap()),
        b"A"
    );

    for invalid in [
        "const A: UInt8 = B const B: UInt8 = A function main() -> UInt8 { 0 }",
        "const A: UInt8 = 255 + 1 function main() -> UInt8 { 0 }",
        "const A: Bool = false and 3 function main() -> UInt8 { 0 }",
        "const A: UnsignedWord = 1 / 0 function main() -> UInt8 { 0 }",
    ] {
        let output = fixture.compile(&compiler, invalid.as_bytes());
        assert_eq!(output.status.code(), Some(4), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");

        fs::write(package.join("main.truss"), invalid).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap();
        assert!(!output.status.success(), "{output:?}");
    }
}

#[test]
fn both_compilers_bound_process_argument_copies() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
external function argument_count() -> UnsignedWord
    effects { host_io } = "process_argc"
external function copy_argument(index: UnsignedWord, buffer: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(buffer) } = "process_copy_arg"

function main() -> UInt8 effects { host_io } {
    let argc = argument_count()
    if argc != 4 { return 1 }
    let mutable buffer: [UInt8; 2] = [255; 2]
    if copy_argument(argc, &mutable buffer) != 0 or buffer[0] != 255 { return 2 }
    if copy_argument(1, &mutable buffer) != 1 or buffer[0] != 0 or buffer[1] != 255 { return 3 }
    if copy_argument(2, &mutable buffer) != 2 or buffer[0] != 'a' or buffer[1] != 0 { return 4 }
    if copy_argument(3, &mutable buffer) != 3 or buffer[0] != 'b' or buffer[1] != 'y' { return 5 }
    0
}
"#;
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let self_hosted = fixture.save_executable(&image, "arguments");

    let package = fixture.0.join("arguments-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"arguments-reference\" {}",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let reference = fixture.0.join("arguments-reference-native");
    fixture.bootstrap(&package, &reference);

    for executable in [self_hosted, reference] {
        succeed(
            Command::new(executable)
                .args(["", "a", "bytes"])
                .output()
                .unwrap(),
        );
    }
}

#[test]
fn both_compilers_replay_affine_certificates() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let program = r#"
const TWO_ROWS: UnsignedWord = 2 * LINEAR_ROW_WORDS

function main() -> UInt8 {
    let one = proof_integer(1)
    let negative = proof_integer_negate(one)
    let max = ProofInteger { low: PROOF_WORD_MAX, high: PROOF_SIGN_BIT - 1, valid: true }
    if proof_integer_add(max, one).valid or proof_integer_scale(max, proof_integer(2)).valid {
        return 1
    }

    let mutable premises: [UnsignedWord; TWO_ROWS] = [0; TWO_ROWS]
    let mutable goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    // x >= y and y >= z imply x >= z.
    if linear_set_coefficient(&mutable premises, 0, 1, one) == false
        or linear_set_coefficient(&mutable premises, 0, 2, negative) == false
        or linear_set_coefficient(&mutable premises, 1, 2, one) == false
        or linear_set_coefficient(&mutable premises, 1, 3, negative) == false
        or linear_set_coefficient(&mutable goal, 0, 1, one) == false
        or linear_set_coefficient(&mutable goal, 0, 3, negative) == false
    { return 2 }
    if linear_implies(&premises, 2, &goal, 3) != 1 { return 3 }
    if linear_implies(&premises, 1, &goal, 3) != 0 { return 4 }
    if linear_implies(&premises, 2, &goal, 2) != 2 { return 5 }

    let mutable certificate: [UnsignedWord; 16] = [0; 16]
    let derived = linear_derive(&premises, 2, &goal, 3, &mutable certificate)
    if derived.status != 1 or linear_replay(&premises, 2, &goal, 3, &certificate) == false {
        return 6
    }
    if linear_set_coefficient(&mutable goal, 0, 0, negative) == false { return 7 }
    if linear_replay(&premises, 2, &goal, 3, &certificate) { return 8 }

    // Integer normalization turns 2*x - 1 >= 0 into x - 1 >= 0.
    if linear_set_coefficient(&mutable premises, 0, 0, negative) == false
        or linear_set_coefficient(&mutable premises, 0, 1, proof_integer(2)) == false
        or linear_set_coefficient(&mutable premises, 0, 2, proof_integer(0)) == false
        or linear_set_coefficient(&mutable goal, 0, 3, proof_integer(0)) == false
    { return 9 }
    if linear_implies(&premises, 1, &goal, 1) != 1 { return 10 }

    let wide = ProofInteger { low: 1, high: 1, valid: true }
    let factor = PROOF_HALF_WORD + 1
    let scaled = proof_integer_scale(wide, proof_integer(factor))
    if scaled.valid == false or scaled.low != factor or scaled.high != factor { return 11 }
    let minimum = ProofInteger { low: 0, high: PROOF_SIGN_BIT, valid: true }
    let divisor = ProofInteger { low: 1, high: PROOF_SIGN_BIT / 4, valid: true }
    let quotient = proof_integer_floor_divide(minimum, divisor)
    let minus_four = proof_integer_negate(proof_integer(4))
    if quotient.valid == false or proof_integer_order(quotient, minus_four) != 0 { return 12 }
    let gcd = proof_magnitude_gcd(
        proof_integer_scale(wide, proof_integer(2)),
        proof_integer_scale(wide, proof_integer(3)),
    )
    if gcd.low != wide.low or gcd.high != wide.high { return 13 }

    // Each triple uses two live parent slots and frees both. The certificate
    // has more steps than the arena has rows, so replay must reuse slots.
    let mutable long: [UnsignedWord; 601] = [0; 601]
    long[0] = 600
    let mutable step: UnsignedWord = 0
    while step < long[0] {
        long[step + 1] = 0
        long[step + 2] = LINEAR_NEGATED_GOAL
        long[step + 3] = LINEAR_COMBINATION + step + (step + 1) * LINEAR_STEP_INDEX_RADIX
        step = step + 3
    }
    if linear_replay(&premises, 1, &goal, 1, &long) == false { return 14 }
    long[600] = LINEAR_COMBINATION + 599 + 598 * LINEAR_STEP_INDEX_RADIX
    if linear_replay(&premises, 1, &goal, 1, &long) { return 15 }

    // Derive through a pivot beyond the first 64 columns, then replay.
    let mutable wide_premises: [UnsignedWord; TWO_ROWS] = [0; TWO_ROWS]
    let mutable wide_goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    if LINEAR_SYMBOLS < 66
        or linear_set_coefficient(&mutable wide_premises, 0, 64, one) == false
        or linear_set_coefficient(&mutable wide_premises, 0, 65, negative) == false
        or linear_set_coefficient(&mutable wide_premises, 1, 65, one) == false
        or linear_set_coefficient(&mutable wide_premises, 1, 66, negative) == false
        or linear_set_coefficient(&mutable wide_goal, 0, 64, one) == false
        or linear_set_coefficient(&mutable wide_goal, 0, 66, negative) == false
    { return 16 }
    let wide_derivation = linear_derive(&wide_premises, 2, &wide_goal, 66, &mutable certificate)
    if wide_derivation.status != 1 or linear_replay(&wide_premises, 2, &wide_goal, 66, &certificate) == false {
        return 17
    }
    if linear_set_coefficient(&mutable wide_goal, 0, 0, negative) == false { return 18 }
    if linear_replay(&wide_premises, 2, &wide_goal, 66, &certificate) { return 19 }
    0
}
"#;
    let source = [
        include_str!("../../compiler/proof_integer.truss"),
        include_str!("../../compiler/linear.truss"),
        program,
    ]
    .join("\n");
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let self_hosted = fixture.save_executable(&image, "affine");

    let package = fixture.0.join("affine-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"affine-reference\" {}",
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    let reference = fixture.0.join("affine-reference-native");
    fixture.bootstrap(&package, &reference);

    for executable in [self_hosted, reference] {
        succeed(Command::new(executable).output().unwrap());
    }
}

#[test]
fn truss_replays_and_serializes_rust_affine_cache_entries() {
    // Rust reference certificate for x - 2 >= 0 implying x - 1 >= 0.
    // Both combination weights were changed from one to two.
    const RUST_CACHE: &[u8] = &[
        0x54, 0x52, 0x41, 0x46, 0x50, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x45, 0x38,
        0x51, 0xbf, 0xf3, 0x8a, 0xfd, 0x89, 0xdc, 0x0f, 0xf4, 0x8a, 0xe7, 0xeb, 0x9a, 0x0d, 0x1a,
        0xac, 0x7a, 0x38, 0xe1, 0x1f, 0x83, 0x8c, 0xe6, 0xf5, 0x1b, 0x4f, 0x51, 0x93, 0xae, 0x2d,
        0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x00, 0x00, 0x01,
        0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00,
    ];
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let program = r#"
const TWO_ROWS: UnsignedWord = LINEAR_ROW_WORDS * 2
const PERMUTED_ROWS: UnsignedWord = LINEAR_ROW_WORDS * 6
const CACHE_BYTES: UnsignedWord = 93
const REPLAY_STEPS: UnsignedWord = 600
const REPLAY_BYTES: UnsignedWord = 4 + (REPLAY_STEPS / 4) * 78
const REPLAY_BUFFER_BYTES: UnsignedWord = PROOF_CACHE_ENTRY_HEADER + REPLAY_BYTES

function write_unit_combination(
    bytes: &mutable Slice<UInt8>, cursor: UnsignedWord, left: UnsignedWord, right: UnsignedWord,
) -> () effects { write(bytes) } {
    bytes[cursor] = 2
    proof_cache_write_word(bytes, cursor + 1, 2, left)
    proof_cache_write_word(bytes, cursor + 3, 2, right)
    bytes[cursor + 5] = 1
    bytes[cursor + 21] = 1
}

function canonical_order_with_duplicates() -> Bool {
    let mutable premises: [UnsignedWord; PERMUTED_ROWS] = [0; PERMUTED_ROWS]
    let goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    let mutable matrix: [UnsignedWord; PROOF_CACHE_MATRIX_WORDS] = [0; PROOF_CACHE_MATRIX_WORDS]
    let mutable keys: [UnsignedWord; PROOF_CACHE_ROW_KEY_WORDS] = [0; PROOF_CACHE_ROW_KEY_WORDS]
    let mutable order: [UnsignedWord; PROOF_CACHE_ORDER_WORDS] = [0; PROOF_CACHE_ORDER_WORDS]
    let one = proof_integer(1)
    let two = proof_integer(2)
    let negative_two = proof_integer_negate(two)
    linear_set_coefficient(&mutable premises, 0, 2, one);
    linear_set_coefficient(&mutable premises, 1, 0, one);
    linear_set_coefficient(&mutable premises, 1, 1, one);
    linear_set_coefficient(&mutable premises, 2, 1, one);
    linear_set_coefficient(&mutable premises, 3, 0, negative_two);
    linear_set_coefficient(&mutable premises, 3, 1, one);
    // Floor division of the signed constant makes this sparse row
    // identical to row 3 after normalization.
    linear_set_coefficient(&mutable premises, 4, 0, proof_integer_negate(proof_integer(7)));
    linear_set_coefficient(&mutable premises, 4, 1, proof_integer(4));
    if proof_cache_index_rows(&premises, 6, &goal, 2, &mutable matrix, &mutable keys, &mutable order) != 5
        or order[5] != 6 { return false }
    let expected: [UnsignedWord; 5] = [3, 5, 2, 0, 1]
    let mutable row: UnsignedWord = 0
    while row < expected.len {
        let actual_start = order[row] * LINEAR_ROW_WORDS
        let expected_start = expected[row] * LINEAR_ROW_WORDS
        let mutable word: UnsignedWord = 0
        while word < 6 {
            if matrix[actual_start + word] != premises[expected_start + word] { return false }
            word = word + 1
        }
        row = row + 1
    }
    true
}

function main() -> UInt8 effects { read_stdin, write_stdout } {
    if canonical_order_with_duplicates() == false { return 9 }
    let mutable cache: [UInt8; CACHE_BYTES] = [0; CACHE_BYTES]
    let mutable index: UnsignedWord = 0
    while index < CACHE_BYTES {
        cache[index] = UInt8(read_byte())
        index = index + 1
    }
    let mutable premises: [UnsignedWord; TWO_ROWS] = [0; TWO_ROWS]
    let mutable goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    let one = proof_integer(1)
    if linear_set_coefficient(&mutable premises, 0, 0, proof_integer_negate(proof_integer(6))) == false
        or linear_set_coefficient(&mutable premises, 0, 1, proof_integer(3)) == false
        or linear_set_coefficient(&mutable premises, 1, 0, proof_integer_negate(proof_integer(2))) == false
        or linear_set_coefficient(&mutable premises, 1, 1, one) == false
        or linear_set_coefficient(&mutable goal, 0, 0, proof_integer_negate(one)) == false
        or linear_set_coefficient(&mutable goal, 0, 1, one) == false
    { return 1 }
    if proof_cache_replay(&premises, 2, &goal, 1, &cache) != 1 { return 2 }

    cache[92] = 255
    if proof_cache_replay(&premises, 2, &goal, 1, &cache) != 2 { return 3 }

    let mutable entry_bytes: [UInt8; CACHE_BYTES] = [0; CACHE_BYTES]
    let entry_length = match proof_cache_write_entry(&premises, 2, &goal, 1, &mutable entry_bytes) {
        Verified(length) => length,
        Unavailable => { return 4 },
        Rejected => { return 4 },
    }
    let header = proof_cache_initialize(&mutable cache)
    if proof_cache_insert(&mutable cache, header, &entry_bytes, entry_length) != CACHE_BYTES { return 4 }
    if proof_cache_replay(&premises, 2, &goal, 1, &cache) != 1 { return 5 }

    let mutable matrix: [UnsignedWord; PROOF_CACHE_MATRIX_WORDS] = [0; PROOF_CACHE_MATRIX_WORDS]
    let mutable keys: [UnsignedWord; PROOF_CACHE_ROW_KEY_WORDS] = [0; PROOF_CACHE_ROW_KEY_WORDS]
    let mutable order: [UnsignedWord; PROOF_CACHE_ORDER_WORDS] = [0; PROOF_CACHE_ORDER_WORDS]
    let canonical = proof_cache_index_rows(&premises, 2, &goal, 1, &mutable matrix, &mutable keys, &mutable order)
    if canonical != 1 { return 6 }
    let mutable long: [UInt8; REPLAY_BUFFER_BYTES] = [0; REPLAY_BUFFER_BYTES]
    proof_cache_write_word(&mutable long, PROOF_CACHE_ENTRY_HEADER, 4, REPLAY_STEPS)
    let mutable cursor = PROOF_CACHE_ENTRY_HEADER + 4
    let mutable step: UnsignedWord = 0
    while step < REPLAY_STEPS {
        // The initial three zero bytes copy premise 0. Use that same
        // parent twice, then combine its normalized sum with the goal.
        write_unit_combination(&mutable long, cursor + 3, step, step)
        long[cursor + 40] = 1
        write_unit_combination(&mutable long, cursor + 41, step + 1, step + 2)
        cursor = cursor + 78
        step = step + 4
    }
    let entry = ProofCacheEntry {
        offset: 0, length: REPLAY_BYTES, steps: REPLAY_STEPS,
        entries: 1, total_steps: REPLAY_STEPS, status: 1,
    }
    if proof_cache_verify_entry(&matrix, &order[0..canonical + 1], 1, &long, &entry) == false { return 7 }
    proof_cache_write_word(&mutable long, cursor - 36, 2, REPLAY_STEPS - 1)
    if proof_cache_verify_entry(&matrix, &order[0..canonical + 1], 1, &long, &entry) { return 8 }

    index = 0
    while index < CACHE_BYTES {
        write_byte(cache[index])
        index = index + 1
    }
    0
}
"#;
    let source = [
        include_str!("../../compiler/proof_integer.truss"),
        include_str!("../../compiler/linear.truss"),
        include_str!("../../compiler/proof_cache.truss"),
        include_str!("../../compiler/sha256.truss"),
        program,
    ]
    .join("\n");
    let package = fixture.0.join("affine-cache");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "affine-cache" {
    requires Sha256 from "truss/crypto/sha256" version "1.0.0"
    bind Sha256 to provider "truss/crypto/sha256/inline" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let native = fixture.0.join("affine-cache-image");
    succeed(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(["build", "--output"])
            .arg(&native)
            .output()
            .unwrap(),
    );
    let input = fixture.0.join("affine-cache-input");
    fs::write(&input, RUST_CACHE).unwrap();
    let output = succeed(
        Command::new(native)
            .stdin(File::open(input).unwrap())
            .output()
            .unwrap(),
    );
    let mut expected = RUST_CACHE.to_vec();
    expected[61] = 1;
    expected[77] = 1;
    assert_eq!(output, expected);
}

fn check_source_proof_parity(source: &str, rejected: impl IntoIterator<Item = String>) {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let image = succeed(fixture.compile(&compiler, source.as_bytes()));
    let native = fixture.save_executable(&image, "proved-program");
    succeed(Command::new(native).output().unwrap());

    let package = fixture.0.join("proof-reference");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"proof-reference\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    let reference = fixture.0.join("proof-reference-native");
    fixture.bootstrap(&package, &reference);
    succeed(Command::new(reference).output().unwrap());

    for bad in rejected {
        let truss = fixture.compile(&compiler, bad.as_bytes());
        assert!(!truss.status.success(), "Truss accepted {bad}");
        assert!(truss.stdout.is_empty(), "Truss emitted code for {bad}");

        fs::write(&entry, &bad).unwrap();
        let rust = Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap();
        assert!(!rust.status.success(), "Rust accepted {bad}");
    }
}

#[test]
fn truss_resolves_constant_obligations_before_branching_over_premises() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("constant-proof");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "constant-proof" {}"#,
    )
    .unwrap();
    let source = r#"
function constant(
    a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8,
) -> UInt8
    requires (a == 0 or a == 1) and (b == 0 or b == 1) and (c == 0 or c == 1)
        and (d == 0 or d == 1) and (e == 0 or e == 1) and (f == 0 or f == 1)
        and (g == 0 or g == 1)
    ensures (result == 3 or a == 2) and (result < 4 and result >= 3)
    terminates
{ 3 }

function main() -> UInt8 { if constant(0, 0, 0, 0, 0, 0, 0) == 3 { 0 } else { 1 } }
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(&compiler)
            .current_dir(&package)
            .env("PATH", "/nonexistent")
            .args(args)
            .output()
            .unwrap()
    };
    succeed(invoke(&["lock"]));
    succeed(invoke(&["build"]));
    succeed(invoke(&["check", "--replay-only"]));
    fs::write(&entry, source.replace("result < 4", "result < 3")).unwrap();
    assert!(!invoke(&["check", "--replay-only"]).status.success());
    assert!(!invoke(&["check"]).status.success());
}

#[test]
fn both_compilers_enforce_scalar_preconditions_postconditions_and_termination() {
    let source = r#"
function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    value + 1
}

function forward(value: UInt8) -> UInt8
    requires value < 255
    ensures result > value
    terminates
{
    increment(value)
}

function main() -> UInt8 {
    if forward(5) == 6 { 0 } else { 1 }
}
"#;
    let recursion = r#"
function a() -> UInt8 terminates { b() }
function b() -> UInt8 terminates { a() }
function main() -> UInt8 { a() }
"#;
    check_source_proof_parity(
        source,
        [
            source.replace("ensures result > value", "ensures result > value + 1"),
            source.replace("forward(5)", "forward(255)"),
            recursion.to_owned(),
        ],
    );
}

#[test]
fn both_compilers_check_ranked_loops_and_reject_unsafe_mutations() {
    let source = r#"
function count(bytes: &Slice<UInt8>) -> UnsignedWord
    effects { read(bytes) }
    ensures result == bytes.len
    terminates
{
    let mutable i: UnsignedWord = 0
    while i < bytes.len
        invariant to_natural(i) <= to_natural(bytes.len)
        decreases to_natural(bytes.len) - to_natural(i)
    {
        proof { assert i < bytes.len }
        let element = bytes[i]
        i = i + 1
    }
    proof { assert i == bytes.len }
    i
}

function main() -> UInt8 {
    let bytes: [UInt8; 3] = [1, 2, 3]
    if count(&bytes) == 3 { 0 } else { 1 }
}
"#;
    let condition_mutation = r#"
function count() -> UInt8
    ensures result == 1
{
    let mutable i: UInt8 = 0
    while if i < 3 { i = i + 1; true } else { false } { () }
    i
}

function main() -> UInt8 { count() }
"#;
    check_source_proof_parity(
        source,
        [
            source.replace("assert i < bytes.len", "assert i == bytes.len"),
            source.replace("invariant to_natural(i) <=", "invariant to_natural(i) <"),
            source.replace(
                "decreases to_natural(bytes.len) - to_natural(i)",
                "decreases to_natural(i)",
            ),
            source.replace("bytes[i]", "bytes[i + 1]"),
            condition_mutation.to_owned(),
        ],
    );
}

#[test]
fn both_compilers_keep_declared_scalar_bounds_at_loop_heads() {
    let source = r#"
function drain(value: UInt8) -> UInt8 {
    if value == 0 { let discarded: UInt16 = 256; }
    let mutable remaining = value
    while remaining > 0 {
        proof { assert to_natural(remaining) <= 255 }
        remaining = remaining - 1
    }
    remaining
}

function main() -> UInt8 { drain(255) }
"#;
    let wide = r#"
function drain(value: UInt16) -> UInt8 {
    if value == 0 { let discarded: UInt8 = 255; }
    let mutable remaining = value
    while remaining > 0 {
        proof { assert to_natural(remaining) <= 255 }
        remaining = remaining - 1
    }
    UInt8(remaining)
}

function main() -> UInt8 { drain(256) }
"#;
    check_source_proof_parity(
        source,
        [
            source.replace(
                "to_natural(remaining) <= 255",
                "to_natural(remaining) < 255",
            ),
            wide.to_owned(),
        ],
    );
}

#[test]
fn truss_default_build_grows_a_proof_receipt_before_committing_modulo_optimization() {
    let fixture = Fixture::new();
    let compiler_package = fixture.0.join("compiler");
    compiler_package::copy_to(&compiler_package);
    let command_source = compiler_package.join("package_command.truss");
    let source = fs::read_to_string(&command_source).unwrap();
    let capacity = "let mutable receipt_capacity = PROOF_CACHE_MAX_BYTES";
    assert_eq!(source.matches(capacity).count(), 1);
    fs::write(
        command_source,
        source.replace(capacity, "let mutable receipt_capacity = 32"),
    )
    .unwrap();
    let compiler = fixture.0.join("tiny-cache-compiler");
    fixture.bootstrap(&compiler_package, &compiler);
    let package = fixture.0.join("capacity");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"capacity\" {}").unwrap();
    let program = br#"
function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    let masked: UInt8 = 3 modulo 2
    value + masked
}
function main() -> UInt8 { increment(6) }
"#;
    // Fill the initial source allocation so unused source bytes cannot hide
    // the tiny receipt reservation. Publication must retry the original core
    // before committing the proved modulo mask and checked-core lowering.
    let mut source = b"//".to_vec();
    source.resize(16 * 1024 - program.len(), b'x');
    source.extend_from_slice(program);
    fs::write(package.join("main.truss"), source).unwrap();
    let truss = |args: &[&str]| {
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    succeed(truss(&["lock"]));
    succeed(truss(&["check"]));
    succeed(truss(&["build"]));
    let output = package.join("build/aarch64-apple-darwin");
    assert!(fs::read(output.join(".proof-cache")).unwrap().len() > 32);
    succeed(truss(&["check", "--replay-only"]));
    let executable = output.join("capacity");
    assert_eq!(Command::new(&executable).status().unwrap().code(), Some(7));
    let image = fs::read(executable).unwrap();
    let code = &image[machine_text_range(&image)];
    let mask = 0x9240_0120_u32.to_le_bytes(); // AND X0, X9, #1
    assert_eq!(
        code.as_chunks::<4>()
            .0
            .iter()
            .filter(|instruction| **instruction == mask)
            .count(),
        1,
        "receipt growth preserves the proved modulo optimization",
    );
}

#[test]
fn both_compilers_keep_the_executable_when_optional_proof_receipt_cannot_be_written() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    for (name, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let package = fixture.0.join(name);
        let artifacts = package.join("build/aarch64-apple-darwin");
        let cache = artifacts.join(".proof-cache");
        fs::create_dir_all(&cache).unwrap();
        fs::write(package.join("package.truss"), "package \"receipt-test\" {}").unwrap();
        fs::write(
            package.join("main.truss"),
            r#"
function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{ value + 1 }

function forward(value: UInt8) -> UInt8
    requires value < 255
    ensures result > value
    terminates
{ increment(value) }

function main() -> UInt8 { forward(6) }
"#,
        )
        .unwrap();
        let truss = |args: &[&str]| {
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args)
                .output()
                .unwrap()
        };
        succeed(truss(&["lock"]));
        let build = truss(&["build"]);
        assert!(
            String::from_utf8_lossy(&build.stderr)
                .contains("warning: could not publish proof receipt")
        );
        succeed(build);
        assert!(cache.is_dir());
        let status = Command::new(artifacts.join("receipt-test"))
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(7));
        let replay = truss(&["check", "--replay-only"]);
        assert!(
            !replay.status.success(),
            "{name} replayed without a receipt"
        );
    }
}

#[test]
fn truss_package_build_publishes_cache_and_replay_rejects_tampered_evidence() {
    let fixture = Fixture::new();
    let compiler = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("cache-package");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"cache-package\" {}",
    )
    .unwrap();
    let source = r#"
function increment(value: UInt8) -> UInt8
    requires value < 255
    ensures result == value + 1
    terminates
{
    proof { assert value < 255 }
    value + 1
}

function main() -> UInt8 { increment(6) }
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    let truss = |args: &[&str]| {
        Command::new(&compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };

    succeed(truss(&["lock"]));
    assert!(!truss(&["check", "--replay-only"]).status.success());
    succeed(truss(&["build"]));
    let artifacts = package.join("build/aarch64-apple-darwin");
    let cache = artifacts.join(".proof-cache");
    let original = fs::read(&cache).unwrap();
    assert!(original.starts_with(b"TRAFP\x01\0\0"));
    assert!(original.len() >= 53);
    succeed(truss(&["build"]));
    succeed(truss(&["check", "--replay-only"]));
    succeed(truss(&["build", "--replay-only"]));
    assert_eq!(fs::read(&cache).unwrap(), original);

    // Keep the first key and replace its derivation with one syntactically
    // valid negated-goal step. It cannot establish a contradiction.
    let body_start = 48;
    let original_length = u32::from_le_bytes(original[44..48].try_into().unwrap()) as usize;
    let mut tampered = original[..44].to_vec();
    tampered.extend_from_slice(&5u32.to_le_bytes());
    tampered.extend_from_slice(&[1, 0, 0, 0, 1]);
    tampered.extend_from_slice(&original[body_start + original_length..]);
    fs::write(&cache, &tampered).unwrap();
    assert!(!truss(&["check", "--replay-only"]).status.success());
    assert_eq!(fs::read(&cache).unwrap(), tampered);

    succeed(truss(&["build"]));
    assert_eq!(fs::read(&cache).unwrap(), original);
    succeed(truss(&["check", "--replay-only"]));
    let application = Command::new(artifacts.join("cache-package"))
        .status()
        .unwrap();
    assert_eq!(application.code(), Some(7));

    // Preserve the valid packed derivation and encoded step count. Serialize
    // only negated-goal steps, which cannot prove this path contradictory.
    let encoder = fixture.0.join("compiler/proof_cache.truss");
    let encoder_source = fs::read_to_string(&encoder).unwrap();
    let finish = "            proof_cache_write_word(output, 32, 4, cursor - PROOF_CACHE_ENTRY_HEADER)\n            return cursor";
    assert_eq!(encoder_source.matches(finish).count(), 1);
    let corrupt_finish = r#"            let end = PROOF_CACHE_ENTRY_HEADER + 4 + steps
            let mutable byte = PROOF_CACHE_ENTRY_HEADER + 4
            while byte < end {
                output[byte] = 1
                byte = byte + 1
            }
            proof_cache_write_word(output, 32, 4, 4 + steps)
            return end"#;
    fs::write(&encoder, encoder_source.replace(finish, corrupt_finish)).unwrap();
    let corrupt_compiler = fixture.0.join("stage-one-corrupt-encoder");
    fixture.bootstrap(&fixture.0.join("compiler"), &corrupt_compiler);
    fs::remove_dir_all(package.join("build")).unwrap();
    let rejected = Command::new(corrupt_compiler)
        .env("PATH", "/nonexistent")
        .current_dir(&package)
        .arg("build")
        .output()
        .unwrap();
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("source verification failed"));
    assert!(!cache.exists());
    assert!(!artifacts.join("cache-package").exists());

    fs::write(
        &entry,
        source.replace("\n    value + 1\n", "\n    value + 2\n"),
    )
    .unwrap();
    assert!(!truss(&["check", "--replay-only"]).status.success());
    assert!(!truss(&["check"]).status.success());
}

#[test]
fn both_compilers_prove_borrowed_record_loops_and_disjoint_fields() {
    let source = r#"
record Cell { count: UInt8, active: Bool }
record Pair { left: Cell, right: Cell }

function raise(cell: &mutable Cell) -> ()
    effects { read(cell), write(cell) }
    requires cell.count <= 3
    ensures cell.count == 3 and cell.active == old(cell.active)
    terminates
{
    while cell.count < 3
        invariant cell.count <= 3
        invariant cell.active == old(cell.active)
        decreases 3 - to_natural(cell.count)
    {
        cell.count = cell.count + 1
    }
}

function main() -> UInt8 {
    let mutable pair = Pair {
        left: Cell { count: 1, active: true },
        right: Cell { count: 22, active: false },
    }
    raise(&mutable pair.left)
    proof { assert pair.left.count == 3 and pair.left.active and pair.right.count == 22 }
    if pair.left.count == 3 and pair.right.count == 22 { 0 } else { 1 }
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replace("count: 1, active: true", "count: 4, active: true"),
            source.replace(
                "cell.count = cell.count + 1",
                "cell.active = false\n        cell.count = cell.count + 1",
            ),
        ],
    );
}

#[test]
fn both_compilers_require_regular_package_files_and_allow_root_symlinks() {
    use std::os::unix::fs::symlink;

    let fixture = Fixture::new();
    let truss = fixture.stage_one();
    let rust = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("regular-package");
    fs::create_dir(&package).unwrap();
    let manifest = package.join("package.truss");
    let source = package.join("main.truss");
    let lock = package.join("package.lock");
    let manifest_text = b"package \"regular-package\" {}";
    let source_text = b"function main() -> UInt8 { 0 }";
    fs::write(&manifest, manifest_text).unwrap();
    fs::write(&source, source_text).unwrap();
    let root_link = fixture.0.join("package-root-link");
    symlink(&package, &root_link).unwrap();

    let command = |compiler: &Path, root: &Path, action: &str| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .arg(action)
            .arg(root)
            .output()
            .unwrap()
    };

    succeed(command(rust, &package, "lock"));
    let lock_text = fs::read(&lock).unwrap();
    for compiler in [rust, truss.as_path()] {
        succeed(command(compiler, &root_link, "check"));
    }

    let reject_link = |path: &Path, contents: &[u8], action: &str| {
        let target = fixture.0.join("outside-package-file");
        fs::write(&target, contents).unwrap();
        fs::remove_file(path).unwrap();
        symlink(&target, path).unwrap();
        for compiler in [rust, truss.as_path()] {
            let output = command(compiler, &package, action);
            assert!(!output.status.success(), "{compiler:?} accepted {path:?}");
        }
        fs::remove_file(path).unwrap();
        fs::write(path, contents).unwrap();
    };

    reject_link(&source, source_text, "check");
    reject_link(&manifest, manifest_text, "lock");
    reject_link(&lock, &lock_text, "check");

    let fifo = package.join("device.truss");
    succeed(Command::new("/usr/bin/mkfifo").arg(&fifo).output().unwrap());
    for compiler in [rust, truss.as_path()] {
        let output = command(compiler, &package, "check");
        assert!(
            !output.status.success(),
            "{compiler:?} accepted a FIFO source"
        );
    }
}

#[test]
fn both_compilers_reject_weakened_certificate_decoder_guards() {
    let fixture = Fixture::new();
    let truss = fixture.build_stage_one_with_sources();
    let rust = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("compiler");
    let decoder = package.join("proof_cache.truss");
    let source = fs::read_to_string(&decoder).unwrap();
    let check = |compiler: &Path| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap()
    };
    succeed(check(&truss));

    for (guard, weaker_guard, function) in [
        (
            "    if length > used - start { return invalid }\n",
            "",
            "proof_cache_decode_entry",
        ),
        (
            "left >= index or right >= index",
            "left > index or right > index",
            "proof_cache_decode_step",
        ),
    ] {
        assert_eq!(source.matches(guard).count(), 1);
        fs::write(&decoder, source.replacen(guard, weaker_guard, 1)).unwrap();
        for compiler in [rust, &truss] {
            let output = check(compiler);
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{compiler:?} accepted {function}");
            assert!(
                diagnostic.contains("source verification failed"),
                "{compiler:?} rejected {function} for the wrong reason: {diagnostic}",
            );
            if compiler == rust {
                assert!(diagnostic.contains(function), "{diagnostic}");
                assert!(diagnostic.contains("postcondition"), "{diagnostic}");
            }
        }
    }
}

fn archived_proof(text: &str, expected_digest: &str) -> Vec<u8> {
    let mut lines = text.lines();
    assert_eq!(lines.next(), Some("truss-proof-archive-hex-v1"));
    let bytes: Vec<u8> = lines
        .flat_map(|line| {
            assert!(line.len().is_multiple_of(2));
            (0..line.len())
                .step_by(2)
                .map(move |at| u8::from_str_radix(&line[at..at + 2], 16).unwrap())
        })
        .collect();
    assert_eq!(truss::digest::sha256(&bytes).to_string(), expected_digest);
    bytes
}

// Copyright Bret Taylor

use std::{
    fs,
    ops::Range,
    os::unix::{fs::PermissionsExt, process::ExitStatusExt},
    path::{Path, PathBuf},
    process::Command,
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

use crate::{
    asm::{ExternalCall, ObjectCode},
    core_validate, linked, macho_exec, native,
    package::{Inputs, Loaded},
    proof, proof_cache,
};

use super::*;

#[path = "../tests/support/compiler_package.rs"]
mod compiler_package;

fn copy_dependencies(package: &Path) {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    crate::package_acquisition::Acquisition::open(package)
        .and_then(|acquisition| acquisition.with_bundle(&checkout))
        .and_then(|acquisition| acquisition.stage_bundled(crate::target::Target::DarwinArm64))
        .unwrap();
}

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let serial = NEXT.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("truss-memory-{}-{serial}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn package(&self, name: &str) -> Loaded {
        let path = self.0.join(name);
        let inputs = Inputs::resolve(&path).unwrap();
        fs::write(path.join("package.lock"), &inputs.lock).unwrap();
        inputs.load_checked_lock().unwrap()
    }

    fn stage_one(&self) -> PathBuf {
        static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
        let image = IMAGE.get_or_init(|| {
            let fixture = Self::new();
            fs::read(fixture.build_stage_one_with_sources()).unwrap()
        });
        let destination = self.0.join("truss-c1");
        fs::write(&destination, image).unwrap();
        fs::set_permissions(&destination, fs::Permissions::from_mode(0o755)).unwrap();
        destination
    }

    fn build_stage_one_with_sources(&self) -> PathBuf {
        compiler_package::copy_sources(&self.0.join("compiler"));
        copy_dependencies(&self.0.join("compiler"));
        let compiler = self.package("compiler");
        let program = compiler.elaborate().unwrap();
        validate_source(&program);
        let destination = self.0.join("truss-c1");
        native::link(&program, compiler.lock_id, compiler.source_id, &destination)
            .unwrap()
            .install(&destination)
            .unwrap();
        destination
    }

    fn frame(&self) -> Loaded {
        let root = "frame-check";
        self.write(
            "frame-check/package.truss",
            include_str!("../../programs/frame-check/package.truss"),
        );
        self.write(
            "frame-check/main.truss",
            include_str!("../../programs/frame-check/main.truss"),
        );
        let frame = "frame-check/packages/net/frame-length/1.0.0";
        let endian = "frame-check/packages/net/big-endian-frame-length/1.0.0";
        self.write(
            &format!("{frame}/package.truss"),
            include_str!(
                "../../programs/frame-check/packages/net/frame-length/1.0.0/package.truss"
            ),
        );
        self.write(
            &format!("{frame}/module.truss"),
            include_str!(
                "../../programs/frame-check/packages/net/frame-length/1.0.0/frame_length.truss"
            ),
        );
        self.write(
            &format!("{endian}/package.truss"),
            include_str!(
                "../../programs/frame-check/packages/net/big-endian-frame-length/1.0.0/package.truss"
            ),
        );
        self.write(
            &format!("{endian}/module.truss"),
            include_str!(
                "../../programs/frame-check/packages/net/big-endian-frame-length/1.0.0/big_endian.truss"
            ),
        );
        self.package(root)
    }

    fn queue(&self) -> Loaded {
        self.write(
            "queue/package.truss",
            r#"package "queue-app" {
                requires ByteQueue from "net/byte-queue" version "1.0.0"
                bind ByteQueue to provider "alice/ring" version "1.0.0"
            }"#,
        );
        self.write(
            "queue/main.truss",
            include_str!("../tests/fixtures/queue-client.truss"),
        );
        self.write(
            "queue/packages/net/byte-queue/1.0.0/package.truss",
            r#"package "net/byte-queue" {}"#,
        );
        self.write(
            "queue/packages/net/byte-queue/1.0.0/module.truss",
            include_str!("../tests/fixtures/queue-contract.truss"),
        );
        self.write(
            "queue/packages/alice/ring/1.0.0/package.truss",
            r#"package "alice/ring" {}"#,
        );
        self.write(
            "queue/packages/alice/ring/1.0.0/module.truss",
            include_str!("../tests/fixtures/ring-provider.truss"),
        );
        self.package("queue")
    }

    fn build_image(&self, compiler: &Path, package: &str) -> PathBuf {
        let executable = self.0.join(format!("{package}-native"));
        let output = Command::new(compiler)
            .env("PATH", "/nonexistent")
            .arg("build")
            .arg(self.0.join(package))
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        executable
    }

    fn build(&self, compiler: &Path, package: &str) -> Vec<u8> {
        let executable = self.build_image(compiler, package);
        assert!(Command::new(&executable).status().unwrap().success());
        fs::read(executable).unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn validate_source(program: &Program) {
    core_validate::validate(program).unwrap();
    proof::verify(program, &mut proof_cache::Cache::default()).unwrap();
}

#[test]
fn checks_linked_unsigned_remainder_for_full_width_inputs() {
    let fixture = Fixture::new();
    fixture.write("wide-modulo/package.truss", "package \"wide-modulo\" {}");
    fixture.write(
        "wide-modulo/main.truss",
        r#"
function byte(value: UInt8) -> UInt8 { value modulo 16 }
function half(value: UInt16) -> UInt16 { value modulo 256 }
function word(value: UInt32) -> UInt32 { value modulo 65536 }
function wide(value: UInt64) -> UInt64 {
    let residue = value modulo 1024
    residue
}
function high(value: UInt64) -> UInt64 { value modulo 9223372036854775808 }
function main() -> UInt8 {
    if byte(255) == 15 and half(700) == 188 and word(4294967295) == 65535
        and wide(18446744073709551615) == 1023
        and high(18446744073709551615) == 9223372036854775807 { 0 } else { 1 }
}
"#,
    );
    let approved = fixture.package("wide-modulo");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&fixture.stage_one(), "wide-modulo");
    let verify = |bytes: &[u8]| {
        let (scoped, ranges) =
            artifact::read_scoped_image(bytes, approved.lock_id, approved.source_id)?;
        let linked =
            verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)?;
        verify_image::verify_scalar(&scoped.image, &program, &linked)
    };
    verify(&bytes).unwrap();
    let (scoped, _) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    for width in [4, 8, 10, 16, 63] {
        let opcode = 0x9240_0000 | ((width - 1) << 10);
        let at = (0..scoped.image.text.len())
            .step_by(4)
            .find(|&at| word_at(scoped.image.text, at) & 0xffff_fc00 == opcode)
            .expect("expected an AND with the approved residue mask width");
        let original = word_at(scoped.image.text, at);
        let changed = resign(&bytes, |text| replace_word(text, at, original - (1 << 10)));
        assert!(
            verify(&changed)
                .unwrap_err()
                .contains("native return value differs")
        );
    }
}

#[test]
fn checks_cache_step_decoder_in_the_self_hosted_compiler_image() {
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let approved = fixture.package("compiler");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let stage_two = fixture.build_image(&stage_one, "compiler");
    let bytes = fs::read(stage_two).unwrap();
    let (image, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    assert!(!image.external_calls.is_empty());
    let linked =
        verify_image::bind_scoped(&image.image, &program, &ranges, &image.external_calls).unwrap();
    let range = |name: &str| {
        let id = program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap();
        linked.ranges[&id].clone()
    };
    let name = "proof_cache_decode_step";
    let report = check(&bytes, &approved, &program, name).unwrap();
    assert!(report.contains("model Lean CacheStep decoder, all four return fields"));
    let branch_report = check(&bytes, &approved, &program, "a64_branch_delta").unwrap();
    assert!(branch_report.contains("a64_branch_delta"));

    let width_37 = 0xd280_0000 | (37 << 5);
    let sites: Vec<_> = range(name)
        .step_by(4)
        .filter(|&at| word_at(image.image.text, at) == width_37)
        .collect();
    let [guard, result] = sites[..] else {
        panic!("expected a combination width guard and result, found {sites:?}");
    };
    for at in [guard, result] {
        let changed = resign(&bytes, |text| {
            replace_word(text, at, 0xd280_0000 | (36 << 5))
        });
        let error = check(&changed, &approved, &program, name).unwrap_err();
        assert!(
            error.contains("native decoder disagrees with the Lean model"),
            "{error}"
        );
    }

    let scale = range("proof_cache_read_u16")
        .step_by(4)
        .find(|&at| word_at(image.image.text, at) == 0xd280_0000 | (256 << 5))
        .expect("little-endian high-byte scale");
    let changed = resign(&bytes, |text| {
        replace_word(text, scale, 0xd280_0000 | (257 << 5))
    });
    let error = check(&changed, &approved, &program, name).unwrap_err();
    assert!(
        error.contains("native decoder disagrees with the Lean model"),
        "{error}"
    );
}

fn function_range(bytes: &[u8], loaded: &Loaded, program: &Program, name: &str) -> Range<usize> {
    let (image, ranges) = artifact::read_image(bytes, loaded.lock_id, loaded.source_id).unwrap();
    let binding = verify_image::bind(&image, program, &ranges).unwrap().ranges;
    let id = program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap();
    binding[&id].clone()
}

fn word_at(text: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(text[at..at + 4].try_into().unwrap())
}

fn replace_word(text: &mut [u8], at: usize, word: u32) {
    text[at..at + 4].copy_from_slice(&word.to_le_bytes());
}

fn resign(bytes: &[u8], mutate: impl FnOnce(&mut [u8])) -> Vec<u8> {
    let scoped = linked::scoped_image(bytes).unwrap();
    let mut object = unlinked_object(&scoped);
    mutate(&mut object.text);
    macho_exec::link(&object, scoped.image.evidence).unwrap()
}

fn unlinked_object(scoped: &linked::ScopedImage<'_>) -> ObjectCode {
    let mut text = scoped.image.text.to_vec();
    let external_calls = scoped
        .external_calls
        .iter()
        .map(|(&at, import)| {
            replace_word(&mut text, at, 0x9400_0000);
            ExternalCall {
                offset: at as u32,
                symbol: import.symbol().unwrap().into(),
            }
        })
        .collect();
    ObjectCode {
        text,
        entry_offset: scoped.image.entry as u32,
        external_calls,
    }
}

fn check(bytes: &[u8], loaded: &Loaded, program: &Program, name: &str) -> Result<String, String> {
    verify_bytes(bytes, program, loaded.lock_id, loaded.source_id, name)
}

#[test]
fn checks_a_scoped_scalar_body_and_rejects_a_resigned_result_change() {
    let fixture = Fixture::new();
    fixture.write("body-end/package.truss", r#"package "body-end" {}"#);
    fixture.write(
        "body-end/main.truss",
        r#"
function body_end(header: UnsignedWord, length: UnsignedWord) -> UnsignedWord
    ensures result <= 20480
    terminates
{
    if header < 4 or header > 4096 or length > 16384 { return 0 }
    header + length
}
function main() -> UInt8 { if body_end(4, 1) == 5 { 0 } else { 1 } }
"#,
    );
    let loaded = fixture.package("body-end");
    let program = loaded.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "body-end");
    let report = check(&bytes, &loaded, &program, "body_end").unwrap();
    assert!(report.contains("scope selected scalar function's return, traps"));

    let range = function_range(&bytes, &loaded, &program, "body_end");
    let changed = resign(&bytes, |text| {
        let add = range
            .step_by(4)
            .find(|&at| word_at(text, at) == 0xab00_0120)
            .expect("checked addition in body_end");
        replace_word(text, add, 0xeb00_0120);
    });
    let error = check(&changed, &loaded, &program, "body_end").unwrap_err();
    assert!(error.contains("linked scalar body differs from body_end"));
}

#[test]
fn checks_a_frame_free_wrapping_add_and_rejects_a_resigned_change() {
    let fixture = Fixture::new();
    fixture.write("leaf-add/package.truss", r#"package "leaf-add" {}"#);
    fixture.write(
        "leaf-add/main.truss",
        r#"
function increment(value: UInt64) -> UInt64 { wrapping_add(value, 1) }
function add_limit(value: UInt64) -> UInt64 { wrapping_add(UInt64(4095), value) }
function add_large(value: UInt64) -> UInt64 { wrapping_add(value, 4096) }
function increment_byte(value: UInt8) -> UInt8 { wrapping_add(value, 1) }
function increment_checked(value: UInt64) -> UInt64 { value + 1 }
function main() -> UInt8 {
    if increment(42) != 43 or increment(18446744073709551615) != 0 { return 1 }
    if add_limit(1) != 4096 or add_large(1) != 4097 { return 2 }
    if increment_byte(255) != 0 or increment_checked(1) != 2 { return 3 }
    0
}
"#,
    );
    let approved = fixture.package("leaf-add");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "leaf-add");
    let (image, _) = artifact::read_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let range = |name| function_range(&bytes, &approved, &program, name);

    let increment = range("increment");
    for (name, add) in [("increment", 0x9100_0400), ("add_limit", 0x913f_fc00)] {
        let body = range(name);
        assert_eq!(body.len(), 8, "{name}");
        assert_eq!(word_at(image.text, body.start), add, "{name}");
        assert_eq!(word_at(image.text, body.start + 4), 0xd65f_03c0, "{name}");
        let report = check(&bytes, &approved, &program, name).unwrap();
        assert!(report.contains("scope selected scalar function's return, traps"));
    }
    for name in ["add_large", "increment_byte", "increment_checked"] {
        let body = range(name);
        assert!(body.len() > 8, "{name}");
        check(&bytes, &approved, &program, name).unwrap();
    }

    let changed = resign(&bytes, |text| {
        replace_word(text, increment.start, 0x9100_0800)
    });
    let error = check(&changed, &approved, &program, "increment").unwrap_err();
    assert!(error.contains("native return value differs from the typed core"));
}

#[test]
fn checks_fused_local_updates_and_indexed_reads() {
    let fixture = Fixture::new();
    fixture.write(
        "local-operands/package.truss",
        r#"package "local-operands" {}"#,
    );
    fixture.write(
        "local-operands/main.truss",
        r#"
function bump(value: UInt64) -> UInt64 {
    let mutable counter = value
    counter = counter + 1
    counter
}
function assign(left: UInt64, right: UInt64) -> UInt64 {
    let sum = left + right
    sum
}
function read_at(input: &Slice<UInt8>, index: UnsignedWord) -> UInt8 effects { read(input) } {
    input[index]
}
function main() -> UInt8 {
    let bytes: [UInt8; 3] = [7, 13, 17]
    if read_at(&bytes, 1) == 13 and bump(41) == 42 and assign(20, 22) == 42 { 0 } else { 1 }
}
"#,
    );
    let approved = fixture.package("local-operands");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "local-operands");
    let image = linked::pure_image(&bytes).unwrap();
    let at = |name, expected| {
        function_range(&bytes, &approved, &program, name)
            .step_by(4)
            .find(|&at| word_at(image.text, at) == expected)
            .unwrap_or_else(|| panic!("{name} has no instruction {expected:#x}"))
    };
    let add = at("bump", 0xb100_0400); // ADDS X0, X0, #1
    assert_eq!(word_at(image.text, add - 4), 0xf85f_03a0); // LDUR X0, [X29, #-16]
    assert_eq!(word_at(image.text, add + 4), 0x5400_0043); // B.LO past trap
    assert_eq!(word_at(image.text, add + 12), 0xf81f_03a0); // STUR X0, [X29, #-16]
    check(&bytes, &approved, &program, "bump").unwrap();
    let changed_update = resign(&bytes, |text| replace_word(text, add, 0xb100_0800));
    assert!(check(&changed_update, &approved, &program, "bump").is_err());
    let wrong_local = resign(&bytes, |text| replace_word(text, add + 12, 0xf81f_83a0)); // STUR to slot 0.
    assert!(check(&wrong_local, &approved, &program, "bump").is_err());

    let sum = at("assign", 0xab00_0120); // ADDS X0, X9, X0
    assert_eq!(word_at(image.text, sum - 8), 0xf85f_83a9); // LDUR X9, [X29, #-8]
    assert_eq!(word_at(image.text, sum - 4), 0xf85f_03a0); // LDUR X0, [X29, #-16]
    assert_eq!(word_at(image.text, sum + 4), 0x5400_0043); // B.LO past trap
    assert_eq!(word_at(image.text, sum + 12), 0xf81e_83a0); // STUR X0, [X29, #-24]
    check(&bytes, &approved, &program, "assign").unwrap();
    let skipped_overflow = resign(&bytes, |text| replace_word(text, sum + 4, 0x1400_0002));
    assert!(check(&skipped_overflow, &approved, &program, "assign").is_err());

    let load = at("read_at", 0x3863_7840); // LDRB W0, [X2, X3]
    assert_eq!(word_at(image.text, load - 24), 0xf85f_83a2); // LDUR X2, [X29, #-8]
    assert_eq!(word_at(image.text, load - 20), 0xf85f_03a1); // LDUR X1, [X29, #-16]
    assert_eq!(word_at(image.text, load - 16), 0xf85e_83a3); // LDUR X3, [X29, #-24]
    assert_eq!(word_at(image.text, load - 8), 0x5400_0043); // B.LO past trap
    check(&bytes, &approved, &program, "read_at").unwrap();
    let changed_bound = resign(&bytes, |text| replace_word(text, load - 8, 0x5400_0049)); // B.LS
    assert!(check(&changed_bound, &approved, &program, "read_at").is_err());
    artifact::verify_program_bytes(&bytes, &program, approved.lock_id, approved.source_id).unwrap();
}

#[test]
fn checks_register_word_expressions_and_keeps_the_shift_trap() {
    let fixture = Fixture::new();
    fixture.write(
        "word-expression/package.truss",
        r#"package "word-expression" {}"#,
    );
    let source = r#"
function mix(input: &Slice<UInt8>, amount: UInt64) -> UInt64 effects { read(input) } {
    if input[0] != 201 { return 0 }
    let seed: UInt64 = 14695981039346656037
    let mixed = wrapping_multiply(bitwise_xor(seed, shift_right(seed, amount)), 1099511628211)
    mixed
}
function main() -> UInt8 {
    let input: [UInt8; 1] = [201]
    if mix(&input, 17) == 16014379843912543068 { 0 } else { 1 }
}
"#;
    fixture.write("word-expression/main.truss", source);
    let approved = fixture.package("word-expression");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "word-expression");
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        artifact::verify_program_bytes(bytes, program, approved.lock_id, approved.source_id)
            .map(|result| result.report)
    };
    verify(&bytes, &approved, &program).unwrap();
    let shift = |bytes: &[u8], approved: &Loaded, program: &Program| {
        let image = linked::pure_image(bytes).unwrap();
        let range = function_range(bytes, approved, program, "mix");
        let shift = range
            .step_by(4)
            .find(|&at| word_at(image.text, at) == 0x9acd_258c) // LSR X12, X12, X13
            .expect("shift operates on retained registers");
        assert_eq!(word_at(image.text, shift - 12), 0xf101_01bf); // CMP X13, #64
        assert_eq!(word_at(image.text, shift - 8), 0x5400_0043); // B.LO past trap
        shift
    };
    let image = linked::pure_image(&bytes).unwrap();
    let shift_at = shift(&bytes, &approved, &program);
    let body = function_range(&bytes, &approved, &program, "mix");
    let product = (shift_at..body.end)
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0x9b0c_7d6b) // MUL X11, X11, X12
        .expect("product operates on retained registers");
    assert!(
        (shift_at..=product)
            .step_by(4)
            .all(|at| { !matches!(word_at(image.text, at) & !31, 0xf81f_0fe0 | 0xf841_07e0) })
    );
    let changed = resign(&bytes, |text| {
        replace_word(text, product, 0xd280_000b); // MOVZ X11, #0
    });
    assert!(
        verify(&changed, &approved, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );

    fixture.write(
        "word-expression/main.truss",
        &source.replace("mix(&input, 17)", "mix(&input, 64)"),
    );
    let approved = fixture.package("word-expression");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let trap = fixture.build_image(&compiler, "word-expression");
    let bytes = fs::read(trap).unwrap();
    verify(&bytes, &approved, &program).unwrap();
    let branch = shift(&bytes, &approved, &program) - 8;
    let skipped = resign(&bytes, |text| replace_word(text, branch, 0x1400_0002)); // B past trap
    assert!(
        verify(&skipped, &approved, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );
}

#[test]
fn checks_narrow_register_expressions_with_two_guarded_loads() {
    let fixture = Fixture::new();
    fixture.write(
        "indexed-expression/package.truss",
        "package \"indexed-expression\" {}",
    );
    let source = r#"
function combine(values: &Slice<UInt32>, left: UnsignedWord, right: UnsignedWord, amount: UnsignedWord)
    -> UInt32 effects { read(values) }
{
    let shifted = shift_left(values[left], amount)
    let result = bitwise_xor(shifted, shift_right(wrapping_add(values[left], values[right]), 1))
    result
}
function main() -> UInt8 {
    let values: [UInt32; 2] = [2147483649, 2147483650]
    if combine(&values, 0, 1, 1) == 3 { 0 } else { 1 }
}
"#;
    fixture.write("indexed-expression/main.truss", source);
    let approved = fixture.package("indexed-expression");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "indexed-expression");
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        artifact::verify_program_bytes(bytes, program, approved.lock_id, approved.source_id)
            .map(|_| ())
    };
    verify(&bytes, &approved, &program).unwrap();
    let body = function_range(&bytes, &approved, &program, "combine");
    let image = linked::pure_image(&bytes).unwrap();
    let index_bounds = |text: &[u8], body: Range<usize>| {
        body.step_by(4)
            .find(|&at| word_at(text, at) == 0xeb0e_01ff) // CMP X15, X14
            .expect("second indexed input uses the fifth temporary")
    };
    let bounds = index_bounds(image.text, body.clone());
    assert_eq!(word_at(image.text, bounds + 4), 0x5400_0043); // B.LO past trap
    let shift = (body.start..bounds)
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0xf100_819f) // CMP X12, #32
        .expect("check the narrow shift amount");
    assert_eq!(word_at(image.text, shift + 4), 0x5400_0043);
    let sum = (bounds..body.end)
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0x0b0d_018c) // ADD W12, W12, W13
        .expect("wrap the narrow sum at its native width");
    let literal_shift = sum + 4;
    assert_eq!(word_at(image.text, literal_shift), 0x4a4c_056b); // EOR W11, W11, W12, LSR #1.
    assert!(
        (shift..=literal_shift)
            .step_by(4)
            .all(|at| { !matches!(word_at(image.text, at) & !31, 0xf81f_0fe0 | 0xf841_07e0) })
    );
    // The fused W instruction truncates its operand before shifting. A
    // wider ADD followed by this same consumer has the same narrow sum.
    let wide_sum = resign(&bytes, |text| replace_word(text, sum, 0x8b0d_018c));
    verify(&wide_sum, &approved, &program).unwrap();
    for (offset, word) in [(sum, 0x4b0d_018c), (literal_shift, 0x4a4c_016b)] {
        let changed = resign(&bytes, |text| replace_word(text, offset, word));
        let error = verify(&changed, &approved, &program).unwrap_err();
        assert!(error.contains("return or trap differs"), "{error}");
    }

    fixture.write(
        "indexed-expression/main.truss",
        &source.replace("combine(&values, 0, 1, 1)", "combine(&values, 0, 2, 1)"),
    );
    let approved = fixture.package("indexed-expression");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "indexed-expression")).unwrap();
    verify(&bytes, &approved, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let bounds = index_bounds(
        image.text,
        function_range(&bytes, &approved, &program, "combine"),
    );
    let skipped = resign(&bytes, |text| replace_word(text, bounds + 4, 0x1400_0002));
    assert!(verify(&skipped, &approved, &program).is_err());
}

#[test]
fn checks_immediate_left_shifts_and_proved_conversion_widths() {
    let fixture = Fixture::new();
    fixture.write("left-shift/package.truss", "package \"left-shift\" {}");
    let source = r#"
function pack(bytes: &Slice<UInt8>, position: UInt64) -> UInt32 effects { read(bytes) } {
    let high = shift_left(UInt32(bytes[position]), 24)
    high
}
function narrow_shift(value: UInt8) -> UInt8 {
    let shifted = shift_left(value, 3)
    shifted
}
function zero_shift(value: UInt16) -> UInt16 {
    let shifted = shift_left(value, 0)
    shifted
}
function wide_shift(value: UInt64) -> UInt64 {
    let shifted = shift_left(value, 63)
    shifted
}
function checked_byte(words: &Slice<UInt64>) -> UInt8 effects { read(words) } {
    let byte = UInt8(words[0])
    byte
}
function main() -> UInt8 {
    let bytes: [UInt8; 1] = [254]
    let words: [UInt64; 1] = [240]
    if pack(&bytes, 0) == 4261412864 and narrow_shift(254) == 240
        and wide_shift(3) == 9223372036854775808 and zero_shift(65535) == 65535
        and checked_byte(&words) == 240 { 0 } else { 1 }
}
"#;
    fixture.write("left-shift/main.truss", source);
    let approved = fixture.package("left-shift");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "left-shift");
    closed_check(&bytes, &approved, &program).unwrap();
    let scoped = check(&bytes, &approved, &program, "pack").unwrap();
    assert!(scoped.contains("a readable initialized byte slice"));

    let image = linked::pure_image(&bytes).unwrap();
    let site = |name: &str, word: u32| {
        function_range(&bytes, &approved, &program, name)
            .step_by(4)
            .find(|&at| word_at(image.text, at) == word)
            .unwrap_or_else(|| panic!("expected {word:#010x} in {name}"))
    };
    let pack = site("pack", 0x5308_1d6b); // LSL W11, W11, #24.
    assert_eq!(word_at(image.text, pack - 4), 0x386d_796b); // LDRB W11, [X11, X13].
    let wide = site("wide_shift", 0xd341_016b); // LSL X11, X11, #63.
    let narrow = site("narrow_shift", 0x9240_1d6b); // AND X11, X11, #255.
    let guard = site("checked_byte", 0xd348_fd6a); // LSR X10, X11, #8.
    assert_eq!(word_at(image.text, guard + 4), 0xb400_004a);
    for (offset, word) in [
        (pack, 0x5309_216b),   // Use shift 23.
        (pack, 0x5308_196b),   // A neighboring UBFM encoding is outside the model.
        (wide, 0xd342_054b),   // Use shift 62.
        (narrow, 0xaa0b_03eb), // Skip the narrow result mask.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, offset, word));
        assert!(closed_check(&altered, &approved, &program).is_err());
    }

    let altered = resign(&bytes, |text| replace_word(text, pack, 0x5309_216b));
    assert!(check(&altered, &approved, &program, "pack").is_err());

    for (changed, function, check) in [
        (source.replace("]), 24)", "]), 32)"), "pack", 0xf100_819f),
        (
            source.replace("[240]", "[256]"),
            "checked_byte",
            0xd348_fd6a,
        ),
    ] {
        fixture.write("left-shift/main.truss", &changed);
        let approved = fixture.package("left-shift");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "left-shift");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        let bytes = fs::read(executable).unwrap();
        closed_check(&bytes, &approved, &program).unwrap();
        let image = linked::pure_image(&bytes).unwrap();
        let guard = function_range(&bytes, &approved, &program, function)
            .step_by(4)
            .find(|&at| word_at(image.text, at) == check)
            .expect("out-of-range operand must retain its guard");
        let altered = resign(&bytes, |text| replace_word(text, guard + 4, 0x1400_0002));
        assert!(closed_check(&altered, &approved, &program).is_err());
    }
}

#[test]
fn checks_framed_checked_arithmetic_with_literal_operands() {
    let fixture = Fixture::new();
    fixture.write(
        "literal-arithmetic/package.truss",
        "package \"literal-arithmetic\" {}",
    );
    let routines = r#"
function add(value: UInt32) -> UInt32 {
    let result = wrapping_subtract(value + 7, 7)
    result
}
function subtract(value: UInt64) -> UInt64 {
    let result = wrapping_add(value - 7, 7)
    result
}
function input(values: &Slice<UInt32>) -> UInt32 effects { read(values) } {
    values[0]
}
"#;
    let compiler = fixture.stage_one();
    let build = |function, value, succeeds| {
        let input = if function == "add" {
            "input(&values)"
        } else {
            "UInt64(input(&values))"
        };
        fixture.write(
            "literal-arithmetic/main.truss",
            &format!(
                "{routines}\nfunction main() -> UInt8 {{
                    let values: [UInt32; 1] = [{value}]
                    if {function}({input}) == {value} {{ 0 }} else {{ 1 }}
                }}"
            ),
        );
        let approved = fixture.package("literal-arithmetic");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let bytes = if succeeds {
            fixture.build(&compiler, "literal-arithmetic")
        } else {
            fs::read(fixture.build_image(&compiler, "literal-arithmetic")).unwrap()
        };
        closed_check(&bytes, &approved, &program).unwrap();
        (bytes, approved, program)
    };
    for (function, arithmetic, bad_input, guard_offset) in [
        ("add", 0xb100_1d6b, u32::MAX, 16), // ADDS X11, X11, #7, then narrow-range CBZ.
        ("subtract", 0xf100_1d6b, 6, 4),    // SUBS X11, X11, #7, then B.HS.
    ] {
        build(function, 32, true);
        let (bytes, approved, program) = build(function, bad_input, false);
        let image = linked::pure_image(&bytes).unwrap();
        let instruction = function_range(&bytes, &approved, &program, function)
            .step_by(4)
            .find(|&at| word_at(image.text, at) == arithmetic)
            .expect("lower the checked arithmetic to its immediate instruction");
        let guard = instruction + guard_offset;
        assert_eq!(
            word_at(image.text, guard),
            if function == "add" {
                0xb400_004a
            } else {
                0x5400_0042
            }
        );
        let skipped = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002));
        let error = closed_check(&skipped, &approved, &program).unwrap_err();
        assert!(error.contains("return or trap differs"), "{error}");
    }
}

#[test]
fn checks_guarded_scalar_stores_with_register_right_hand_sides() {
    let fixture = Fixture::new();
    fixture.write("scalar-store/package.truss", "package \"scalar-store\" {}");
    let source = r#"
function update(values: &mutable Slice<UInt32>, out: UInt64, left: UInt64, right: UInt64,
    increase: UInt32, amount: UInt64) -> () effects { read(values), write(values) }
{
    values[out] = wrapping_add(wrapping_add(values[left], increase), shift_left(values[right], amount))
}
function main() -> UInt8 {
    let mutable values: [UInt32; 3] = [2147483648, 2147483649, 7]
    update(&mutable values, 1, 0, 1, 2147483651, 1)
    if values[0] == 2147483648 and values[1] == 5 and values[2] == 7 { 0 } else { 1 }
}
"#;
    fixture.write("scalar-store/main.truss", source);
    let approved = fixture.package("scalar-store");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "scalar-store");
    closed_check(&bytes, &approved, &program).unwrap();
    let locate = |bytes: &[u8], approved: &Loaded, program: &Program| {
        let image = linked::pure_image(bytes).unwrap();
        let body = function_range(bytes, approved, program, "update");
        let site = |opcode| {
            let mut sites = body
                .clone()
                .step_by(4)
                .filter(|&at| word_at(image.text, at) == opcode);
            let at = sites.next().unwrap();
            assert!(sites.next().is_none());
            at
        };
        let bounds = site(0xeb01_007f) + 4; // CMP X3, X1, then B.LO.
        let first = site(0xb86d_796b); // LDR W11, [X11, X13, LSL #2]
        let second = site(0xb86e_798c); // LDR W12, [X12, X14, LSL #2]
        let shift = site(0xf100_81bf) + 4; // CMP X13, #32, then B.LO.
        let store = site(0xb823_784b); // STR W11, [X2, X3, LSL #2]
        assert!(bounds < first && first < second && second < shift && shift < store);
        assert_eq!(word_at(image.text, bounds), 0x5400_0043);
        assert_eq!(word_at(image.text, shift), 0x5400_0043);
        assert!(
            (bounds..=store)
                .step_by(4)
                .all(|at| { !matches!(word_at(image.text, at) & !31, 0xf81f_0fe0 | 0xf841_07e0) })
        );
        (bounds, shift, store)
    };
    let (_, _, store) = locate(&bytes, &approved, &program);
    let partial = resign(&bytes, |text| replace_word(text, store, 0xb823_784c));
    assert!(closed_check(&partial, &approved, &program).is_err());

    for (arguments, destination_trap) in [
        ("3, 0, 1, 2147483651, 1", true),
        ("1, 0, 1, 2147483651, 32", false),
    ] {
        fixture.write(
            "scalar-store/main.truss",
            &source.replace("1, 0, 1, 2147483651, 1", arguments),
        );
        let approved = fixture.package("scalar-store");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let bytes = fs::read(fixture.build_image(&compiler, "scalar-store")).unwrap();
        closed_check(&bytes, &approved, &program).unwrap();
        let (bounds, shift, _) = locate(&bytes, &approved, &program);
        let guard = if destination_trap { bounds } else { shift };
        let changed = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002));
        assert!(closed_check(&changed, &approved, &program).is_err());
    }
}

#[test]
fn checks_frame_free_rotates_and_rejects_changed_results_and_guards() {
    let fixture = Fixture::new();
    fixture.write("rotate/package.truss", "package \"rotate\" {}");
    let routines = r#"
function right32(value: UInt32, amount: UnsignedWord) -> UInt32 {
    bitwise_or(shift_right(value, amount), shift_left(value, 32 - amount))
}
function right64(value: UInt64, amount: UnsignedWord) -> UInt64 {
    bitwise_or(shift_right(value, amount), shift_left(value, 64 - amount))
}
function first(input: &Slice<UInt32>) -> UInt32 effects { read(input) } {
    input[0]
}
"#;
    let value32 = 0x8123_abcd_u32;
    let value64 = 0x8123_abcd_4567_ef00_u64;
    let compiler = fixture.stage_one();
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        artifact::verify_program_bytes(bytes, program, approved.lock_id, approved.source_id)
            .map(|result| result.report)
    };
    let argument32 = "first(&input)";
    let argument64 = value64.to_string();
    let valid = format!(
        "{routines}\nfunction main() -> UInt8 {{
            let input: [UInt32; 1] = [{value32}]
            if right32({argument32}, 31) == {} and right64({argument64}, 63) == {} {{ 0 }} else {{ 1 }}
        }}",
        value32.rotate_right(31),
        value64.rotate_right(63),
    );
    fixture.write("rotate/main.truss", &valid);
    let approved = fixture.package("rotate");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "rotate");
    verify(&bytes, &approved, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    for (name, compare, rotate) in [
        ("right32", 0xf100_7d3f, 0x1ac1_2c00),
        ("right64", 0xf100_fd3f, 0x9ac1_2c00),
    ] {
        let body = function_range(&bytes, &approved, &program, name);
        assert_eq!(body.len(), 24);
        assert_eq!(word_at(image.text, body.start), 0xd100_0429); // SUB X9, X1, #1
        assert_eq!(word_at(image.text, body.start + 4), compare);
        assert_eq!(word_at(image.text, body.start + 8), 0x5400_0043); // B.LO
        assert_eq!(word_at(image.text, body.start + 16), rotate);
        assert_eq!(word_at(image.text, body.start + 20), 0xd65f_03c0); // RET
        let changed = resign(&bytes, |text| {
            replace_word(text, body.start + 16, rotate | (31 << 16)); // Rotate by zero.
        });
        assert!(
            verify(&changed, &approved, &program)
                .unwrap_err()
                .contains("return or trap differs")
        );
    }

    for (name, argument, valid_amount, invalid_amount) in [
        ("right32", argument32, 31, 0),
        ("right32", argument32, 31, 32),
        ("right64", argument64.as_str(), 63, 64),
        ("right64", argument64.as_str(), 63, u64::MAX),
    ] {
        let call = format!("{name}({argument}, {valid_amount})");
        let invalid_call = format!("{name}({argument}, {invalid_amount})");
        fixture.write("rotate/main.truss", &valid.replace(&call, &invalid_call));
        let approved = fixture.package("rotate");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "rotate");
        let bytes = fs::read(executable).unwrap();
        verify(&bytes, &approved, &program).unwrap();
        let body = function_range(&bytes, &approved, &program, name);
        let skipped = resign(&bytes, |text| {
            replace_word(text, body.start + 8, 0x1400_0002); // B past trap.
        });
        assert!(
            verify(&skipped, &approved, &program)
                .unwrap_err()
                .contains("return or trap differs")
        );
    }
}

#[test]
fn checks_register_only_scan_across_loop_edges() {
    let fixture = Fixture::new();
    fixture.write(
        "register-scan/package.truss",
        "package \"register-scan\" {}",
    );
    let source = r#"
function scan(input: &Slice<UInt8>, marker: UInt8, limit: UnsignedWord, initial: UInt64) -> UInt64
    effects { read(input) }
{
    let mutable position: UnsignedWord = 0
    let mutable matches = initial
    while position < limit {
        if input[position] == marker { matches = matches + 1 }
        position = position + 1
    }
    matches
}
function main() -> UInt8 {
    let input: [UInt8; 3] = [7, 8, 7]
    if scan(&input, 7, 3, 0) == 2 { 0 } else { 1 }
}
"#;
    let compiler = fixture.stage_one();
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        artifact::verify_program_bytes(bytes, program, approved.lock_id, approved.source_id)
            .map(|result| result.report)
    };
    let load_site = |bytes: &[u8], approved: &Loaded, program: &Program| {
        let image = linked::pure_image(bytes).unwrap();
        let body = function_range(bytes, approved, program, "scan");
        let mut words = body.clone().step_by(4).map(|at| word_at(image.text, at));
        let indexed_byte = 0x386f_7900; // LDRB W0, [X8, X15]
        assert!(
            !words
                .clone()
                .any(|word| matches!(word & !31, 0xf81f_0fe0 | 0xf841_07e0))
        );
        assert_eq!(word_at(image.text, body.start), 0xaa00_03e8); // MOV X8, X0
        assert!(words.any(|word| word == 0xeb0d_01ff)); // CMP X15, X13
        let load = body
            .step_by(4)
            .find(|&at| word_at(image.text, at) == indexed_byte)
            .unwrap();
        assert_eq!(word_at(image.text, load - 8), 0x5400_0043); // Bounds guard B.LO
        load
    };

    fixture.write("register-scan/main.truss", source);
    let approved = fixture.package("register-scan");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "register-scan");
    verify(&bytes, &approved, &program).unwrap();
    let load = load_site(&bytes, &approved, &program);
    let changed = resign(&bytes, |text| replace_word(text, load, 0xd280_0000)); // MOV X0, #0
    assert!(
        verify(&changed, &approved, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );

    fixture.write(
        "register-scan/main.truss",
        &source.replace("scan(&input, 7, 3, 0)", "scan(&input, 7, 4, 0)"),
    );
    let approved = fixture.package("register-scan");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "register-scan")).unwrap();
    verify(&bytes, &approved, &program).unwrap();
    let load = load_site(&bytes, &approved, &program);
    let changed = resign(&bytes, |text| replace_word(text, load - 8, 0x1400_0002)); // B past trap
    assert!(verify(&changed, &approved, &program).is_err());

    let overflow = format!("scan(&input, 7, 3, {})", u64::MAX);
    fixture.write(
        "register-scan/main.truss",
        &source.replace("scan(&input, 7, 3, 0)", &overflow),
    );
    let approved = fixture.package("register-scan");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "register-scan")).unwrap();
    verify(&bytes, &approved, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let range = function_range(&bytes, &approved, &program, "scan");
    let add = range
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0xab01_0200) // ADDS X0, X16, X1
        .unwrap();
    assert_eq!(word_at(image.text, add + 4), 0x5400_0043); // Carry guard B.LO
    let changed = resign(&bytes, |text| replace_word(text, add + 4, 0x1400_0002)); // B past trap
    assert!(
        verify(&changed, &approved, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );
}

#[test]
fn checks_register_leaf_bounds_and_their_control_flow_scope() {
    let fixture = Fixture::new();
    fixture.write("leaf-bounds/package.truss", "package \"leaf-bounds\" {}");
    let source = r#"
function bounded(input: &Slice<UInt8>, marker: UInt8) -> UInt64 effects { read(input) } {
    let mutable i: UInt64 = 0
    let mutable matches: UInt64 = 0
    while i < input.len {
        if input[i] == marker { matches = matches + 1 }
        i = i + 1
    }
    matches
}
function after_index(input: &Slice<UInt8>, rewrite: Bool) -> UInt8 effects { read(input) } {
    let mutable i: UInt64 = 0
    let mutable result: UInt8 = 0
    while i < input.len {
        if rewrite { i = input.len }
        result = input[i]
        i = i + 1
    }
    result
}
function after_join(position: UInt64, limit: UInt64) -> UInt64 {
    let mutable pass: UInt64 = 0
    let mutable result = position
    while pass < 1 {
        if position < limit { result = 7 }
        result = position + 1
        pass = pass + 1
    }
    result
}
function main() -> UInt8 {
    let values: [UInt8; 3] = [7, 7, 8]
    if bounded(&values[0..0], 7) == 0 and bounded(&values, 7) == 2
        and after_index(&values, false) == 8 and after_join(2, 3) == 3 { 0 } else { 1 }
}
"#;
    fixture.write("leaf-bounds/main.truss", source);
    let approved = fixture.package("leaf-bounds");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "leaf-bounds");
    closed_check(&bytes, &approved, &program).unwrap();

    let one = |bytes: &[u8], approved: &Loaded, program: &Program, name: &str, opcode| {
        let image = linked::pure_image(bytes).unwrap();
        let mut sites = function_range(bytes, approved, program, name)
            .step_by(4)
            .filter(|&at| word_at(image.text, at) == opcode);
        let at = sites.next().unwrap();
        assert!(sites.next().is_none());
        at
    };
    let increment = one(&bytes, &approved, &program, "bounded", 0x9100_05ad); // ADD X13, X13, #1
    let image = linked::pure_image(&bytes).unwrap();
    let comparisons: Vec<_> = function_range(&bytes, &approved, &program, "bounded")
        .step_by(4)
        .filter(|&at| word_at(image.text, at) == 0xeb0b_01bf) // CMP X13, X11
        .collect();
    let [entry, bottom] = comparisons[..] else {
        panic!("expected an entry check and a rotated backedge");
    };
    let branch = |at, condition: u32| {
        let word = word_at(image.text, at);
        assert_eq!(word & 0xff00_001f, 0x5400_0000 | condition);
        let displacement = ((word << 8) as i32 >> 13) as isize * 4;
        (word, at.checked_add_signed(displacement).unwrap())
    };
    let (entry_word, exit) = branch(entry + 4, 2); // B.HS to the exit.
    let (bottom_word, body) = branch(bottom + 4, 3); // B.LO to the load.
    assert_eq!(exit, bottom + 8);
    assert_eq!(body, entry + 8);
    assert_eq!(word_at(image.text, body), 0x386d_7900); // LDRB W0, [X8, X13]
    for (offset, opcode) in [
        (increment, 0x9100_09ad),
        (entry + 4, entry_word ^ 1),
        (bottom + 4, bottom_word ^ 1),
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, opcode));
        assert!(closed_check(&changed, &approved, &program).is_err());
    }

    for (original, invalid, name, opcode, guard_offset) in [
        (
            "after_index(&values, false)",
            "after_index(&values, true)",
            "after_index",
            0x386d_7900,
            -8,
        ),
        (
            "after_join(2, 3)",
            "after_join(18446744073709551615, 3)",
            "after_join",
            0xab01_0100,
            4,
        ),
    ] {
        fixture.write("leaf-bounds/main.truss", &source.replace(original, invalid));
        let approved = fixture.package("leaf-bounds");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let bytes = fs::read(fixture.build_image(&compiler, "leaf-bounds")).unwrap();
        closed_check(&bytes, &approved, &program).unwrap();
        let at = one(&bytes, &approved, &program, name, opcode);
        let guard = at.checked_add_signed(guard_offset).unwrap();
        let image = linked::pure_image(&bytes).unwrap();
        assert_eq!(word_at(image.text, guard), 0x5400_0043); // Existing checked branch.
        let changed = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002));
        assert!(closed_check(&changed, &approved, &program).is_err());
    }
}

#[test]
fn checks_register_only_stores_with_hoisted_literals_and_traps() {
    let fixture = Fixture::new();
    fixture.write(
        "register-store/package.truss",
        "package \"register-store\" {}",
    );
    let multiply = 6364136223846793005_u64;
    let increment = 1442695040888963407_u64;
    let source = format!(
        r#"
function update(values: &mutable Slice<UInt64>, limit: UInt64, amount: UInt64) -> ()
    effects {{ write(values) }}
{{
    let mutable i: UInt64 = 0
    while i < limit {{
        values[i] = wrapping_add(wrapping_multiply(shift_right(i, amount), {multiply}), {increment})
        i = i + 1
    }}
}}
function main() -> UInt8 {{
    let mutable values: [UInt64; 2] = [111, 222]
    update(&mutable values, 2, 0)
    if values[0] == {increment} and values[1] == {} {{ 0 }} else {{ 1 }}
}}
"#,
        multiply.wrapping_add(increment),
    );
    let compiler = fixture.stage_one();
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        artifact::verify_program_bytes(bytes, program, approved.lock_id, approved.source_id)
            .map(|result| result.report)
    };
    let sites = |bytes: &[u8], approved: &Loaded, program: &Program| {
        let image = linked::pure_image(bytes).unwrap();
        let range = function_range(bytes, approved, program, "update");
        let at = |word| {
            range
                .clone()
                .step_by(4)
                .find(|&offset| word_at(image.text, offset) == word)
                .unwrap_or_else(|| panic!("missing native word {word:#010x}"))
        };
        assert_eq!(word_at(image.text, range.start), 0xaa00_03e8); // MOV X8, X0
        let first = at(0xd28f_e5b0); // MOVZ X16, #32557
        let second = at(0xd290_29f1); // MOVZ X17, #33103
        let bounds = at(0xeb0b_01df); // CMP X14, X11
        let shift = at(0xf101_01bf); // CMP X13, #64
        let mix = at(0x9b10_4463); // MADD X3, X3, X16, X17
        let store = at(0xf82e_7903); // STR X3, [X8, X14, LSL #3]
        assert!(first < second && second < bounds && bounds < shift);
        assert!(shift < mix && mix < store);
        assert_eq!(word_at(image.text, bounds + 4), 0x5400_0043); // B.LO
        assert_eq!(word_at(image.text, shift + 4), 0x5400_0043); // B.LO
        (bounds + 4, shift + 4, store)
    };

    fixture.write("register-store/main.truss", &source);
    let approved = fixture.package("register-store");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "register-store");
    verify(&bytes, &approved, &program).unwrap();
    let (_, _, store) = sites(&bytes, &approved, &program);
    let changed = resign(&bytes, |text| replace_word(text, store, 0xf82e_791f)); // Store zero.
    assert!(verify(&changed, &approved, &program).is_err());

    for (limit, amount) in [(3, 0), (2, 64)] {
        let invalid = format!("update(&mutable values, {limit}, {amount})");
        let edited = source.replace("update(&mutable values, 2, 0)", &invalid);
        fixture.write("register-store/main.truss", &edited);
        let approved = fixture.package("register-store");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let bytes = fs::read(fixture.build_image(&compiler, "register-store")).unwrap();
        verify(&bytes, &approved, &program).unwrap();
        let (bounds, shift, _) = sites(&bytes, &approved, &program);
        let guard = if limit == 3 { bounds } else { shift };
        let changed = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002)); // B past trap.
        assert!(verify(&changed, &approved, &program).is_err());
    }
}

#[test]
fn checks_framed_record_loads_and_direct_comparison_branches() {
    let fixture = Fixture::new();
    fixture.write(
        "framed-record/package.truss",
        "package \"framed-record\" {}",
    );
    fixture.write(
        "framed-record/main.truss",
        r#"
record Row { key: UInt64, count: UInt64 }
function find(rows: &Slice<Row>, index: UInt64, threshold: UInt64) -> UInt64 effects { read(rows) } {
    let row = rows[index]
    if row.count > threshold { return row.key }
    0
}
function main() -> UInt8 effects { host_io } {
    let mutable rows = match allocate<Row>(2) {
        Success(storage) => storage,
        Error(_) => { return 2 },
    }
    defer release_storage(rows)
    if initialize_next(rows, Row { key: 7, count: 1 }) == false { return 3 }
    if initialize_next(rows, Row { key: 99, count: 9 }) == false { return 4 }
    if find(&rows, 1, 7) == 99 { 0 } else { 1 }
}
"#,
    );
    let approved = fixture.package("framed-record");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "framed-record");
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            approved.lock_id,
            approved.source_id,
        )
    };
    assert!(
        verify(&bytes)
            .unwrap()
            .contains("verified 2 closed linked heap scenarios")
    );

    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let binding =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let find = program
        .functions
        .iter()
        .position(|function| function.name == "find")
        .unwrap();
    let body = &binding.ranges[&find];
    let text = scoped.image.text;
    let stride = body
        .clone()
        .step_by(4)
        .find(|&at| word_at(text, at) == 0x8b03_1042)
        .expect("ADD X2, X2, X3, LSL #4");
    assert_eq!(word_at(text, stride - 12), 0xeb01_007f); // CMP X3, X1
    assert_eq!(word_at(text, stride - 8), 0x5400_0043); // B.LO
    assert_eq!(word_at(text, stride + 4), 0xf940_004b); // LDR X11, [X2]
    assert_eq!(word_at(text, stride + 8), 0xf940_044c); // LDR X12, [X2, #8]
    let branch = (stride..body.end)
        .step_by(4)
        .find(|&at| word_at(text, at) == 0x5400_0048)
        .expect("B.HI consumes the comparison directly");
    assert_eq!(word_at(text, branch - 4), 0xeb00_013f); // CMP X9, X0

    for (offset, replacement) in [
        (stride - 8, 0x5400_0042), // Reversed index guard.
        (stride + 8, 0xf940_004c), // Read the first field twice.
        (branch, 0x5400_0049),     // Select the wrong comparison outcome.
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, replacement));
        assert!(verify(&changed).is_err());
    }
}

#[test]
fn checks_short_circuit_comparisons_and_labeled_consumers() {
    let fixture = Fixture::new();
    fixture.write(
        "scalar-branches/package.truss",
        "package \"scalar-branches\" {}",
    );
    let source = r#"
function either(left: UInt64, values: &Slice<UInt8>, index: UInt64) -> UInt8 effects { read(values) } {
    if left == 0 or values[index] == 7 { 1 } else { 0 }
}
function both(left: UInt64, values: &Slice<UInt8>, index: UInt64) -> UInt8 effects { read(values) } {
    if left == 0 and values[index] == 7 { 1 } else { 0 }
}
function choices(left: UInt64, right: UInt64) -> UInt8 {
    if left == 0 or right == 7 { 1 } else { 0 }
}
function main() -> UInt8 {
    let values: [UInt8; 1] = [7]
    if either(0, &values, 1) == 1 and both(1, &values, 1) == 0
        and either(1, &values, 0) == 1 and both(0, &values, 0) == 1
        and choices(0, 8) == 1 and choices(1, 7) == 1 and choices(1, 8) == 0 { 0 } else { 1 }
}
"#;
    fixture.write("scalar-branches/main.truss", source);
    let approved = fixture.package("scalar-branches");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "scalar-branches");
    closed_check(&bytes, &approved, &program).unwrap();
    let site = |bytes: &[u8], approved: &Loaded, program: &Program, name: &str, opcode| {
        let image = linked::pure_image(bytes).unwrap();
        let mut sites = function_range(bytes, approved, program, name)
            .step_by(4)
            .filter(|&at| word_at(image.text, at) == opcode);
        let offset = sites.next().unwrap();
        assert!(sites.next().is_none());
        offset
    };
    let either = site(&bytes, &approved, &program, "either", 0x5400_0081); // B.NE to RHS.
    let both = site(&bytes, &approved, &program, "both", 0x5400_0060); // B.EQ to RHS.
    let choices = site(&bytes, &approved, &program, "choices", 0x5400_0081);
    let direct = site(&bytes, &approved, &program, "choices", 0x5400_00a0); // B.EQ consumes flags.
    let image = linked::pure_image(&bytes).unwrap();
    assert_eq!(word_at(image.text, either + 4), 0xd280_0020); // MOVZ X0, #1
    assert_eq!(word_at(image.text, either + 8), 0xf81f_0fe0); // Push true for the join.
    assert_eq!(word_at(image.text, both + 4), 0xf81f_0fff); // Push false for the join.
    let jump = word_at(image.text, choices + 12);
    assert_eq!(jump & 0xfc00_0000, 0x1400_0000);
    let offset = ((jump << 6) as i32 >> 6) as isize * 4;
    assert_eq!((choices + 12).checked_add_signed(offset), Some(direct + 8));
    assert_eq!(word_at(image.text, direct + 8), 0xf841_07e0); // The join still pops.

    for (offset, opcode) in [
        (either, 0x5400_0080),
        (both, 0x5400_0061),
        (direct, 0x5400_00a1),
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, opcode));
        assert!(closed_check(&changed, &approved, &program).is_err());
    }

    fixture.write(
        "scalar-branches/main.truss",
        &source.replace("either(0, &values, 1)", "either(1, &values, 1)"),
    );
    let approved = fixture.package("scalar-branches");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "scalar-branches")).unwrap();
    closed_check(&bytes, &approved, &program).unwrap();
    let either = site(&bytes, &approved, &program, "either", 0x5400_0081);
    let changed = resign(&bytes, |text| replace_word(text, either, 0x5400_0080));
    assert!(closed_check(&changed, &approved, &program).is_err());
}

#[test]
fn checks_guard_reuse_for_same_slice_reads_before_a_framed_store() {
    let fixture = Fixture::new();
    fixture.write(
        "guarded-store/package.truss",
        r#"package "guarded-store" {}"#,
    );
    let source = r#"
function revise(bytes: &mutable Slice<UInt8>, index: UInt64) -> ()
    effects { read(bytes), write(bytes) }
{
    bytes[index] = bytes[index - 1] + bytes[index]
}
function copy_other(bytes: &mutable Slice<UInt8>, destination: UInt64, source: UInt64) -> ()
    effects { read(bytes), write(bytes) }
{
    bytes[destination] = bytes[source]
}
function change_first(bytes: &mutable Slice<UInt8>) -> ()
    effects { read(bytes), write(bytes) }
{
    bytes[0] = bytes[0] + 1
}
function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(4) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(bytes)
    if initialize_next(bytes, 2) == false { return 2 }
    if initialize_next(bytes, 7) == false { return 2 }
    if initialize_next(bytes, 12) == false { return 2 }
    if initialize_next(bytes, 14) == false { return 2 }
    revise(&mutable bytes, 2)
    copy_other(&mutable bytes, 3, 1)
    change_first(&mutable bytes)
    if bytes[0] == 3 and bytes[1] == 7 and bytes[2] == 19 and bytes[3] == 7 { 0 } else { 1 }
}
"#;
    fixture.write("guarded-store/main.truss", source);
    let package = fixture.package("guarded-store");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "guarded-store");

    for name in ["revise", "change_first", "copy_other"] {
        let report = check(&bytes, &package, &program, name).unwrap();
        assert!(report.contains("an exclusive mutable borrow"));
    }
    let heap = |bytes: &[u8], package: &Loaded, program: &Program| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            program,
            package.lock_id,
            package.source_id,
        )
    };
    assert!(
        heap(&bytes, &package, &program)
            .unwrap()
            .contains("checked 15 typed heap element accesses")
    );

    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let site = |name: &str, word: u32| {
        let id = program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap();
        linked.ranges[&id]
            .clone()
            .step_by(4)
            .find(|&at| word_at(scoped.image.text, at) == word)
            .unwrap_or_else(|| panic!("expected {word:#010x} in {name}"))
    };

    let destination = site("revise", 0xeb01_007f); // CMP X3, X1.
    let earlier = site("revise", 0xf100_046b); // SUBS X11, X3, #1.
    let previous = site("revise", 0x386b_784b); // LDRB W11, [X2, X11].
    let current = site("revise", 0x3863_784c); // LDRB W12, [X2, X3].
    let store = site("revise", 0x3823_784b); // STRB W11, [X2, X3].
    assert_eq!(earlier, destination + 12);
    assert_eq!(previous, earlier + 12);
    assert_eq!(current, previous + 4);
    assert!(current < store);
    assert_eq!(word_at(scoped.image.text, destination + 4), 0x5400_0043); // B.LO.
    assert_eq!(word_at(scoped.image.text, earlier + 4), 0x5400_0042); // B.HS.

    // The addition still obtains the same result after swapping the reads.
    // Ordered typed heap replay must reject the changed access sequence.
    let reversed = resign(&bytes, |text| {
        replace_word(text, earlier, 0xf100_046a); // SUBS X10, X3, #1.
        replace_word(text, previous, 0x3863_784b); // LDRB W11, [X2, X3].
        replace_word(text, current, 0x386a_784c); // LDRB W12, [X2, X10].
    });
    let error = heap(&reversed, &package, &program).unwrap_err();
    assert!(error.contains("typed heap access"), "{error}");
    check(&reversed, &package, &program, "revise").unwrap();

    let other = site("copy_other", 0xeb0c_01bf); // CMP X13, X12.
    assert_eq!(word_at(scoped.image.text, other + 4), 0x5400_0043);
    let first = site("change_first", 0xeb01_007f);
    assert_eq!(word_at(scoped.image.text, first + 12), 0x3863_784b);
    for (name, at, word) in [
        ("revise", destination + 4, 0x1400_0002), // Bypass the destination guard.
        ("revise", earlier + 4, 0x1400_0002),     // Bypass the predecessor guard.
        ("revise", previous, 0x3863_784b),        // Read the guarded byte twice.
        ("revise", store, 0x3823_784c),           // Store the wrong byte.
        ("copy_other", other + 4, 0x1400_0002),   // Bypass the separate source bound.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, at, word));
        assert!(check(&altered, &package, &program, name).is_err());
    }

    for index in [0, 4] {
        let altered = source.replace(
            "revise(&mutable bytes, 2)",
            &format!("revise(&mutable bytes, {index})"),
        );
        fixture.write("guarded-store/main.truss", &altered);
        let package = fixture.package("guarded-store");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "guarded-store");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        let bytes = fs::read(executable).unwrap();
        check(&bytes, &package, &program, "revise").unwrap();
    }
}

#[test]
fn checks_bounded_framed_loop_entry_progress_and_exit() {
    let fixture = Fixture::new();
    fixture.write("framed-loop/package.truss", r#"package "framed-loop" {}"#);
    let source = r#"
function increase(bytes: &mutable Slice<UInt8>, initial: UInt64) -> UInt64
    effects { read(bytes), write(bytes) }
    requires initial >= 2
{
    let seed = bytes[0]
    let first = seed + 1
    let second = first + 2
    let delta = second + 3
    let mutable i = initial
    while i < 4 {
        let value = bytes[i] + delta
        bytes[i] = value
        i = i + 1
    }
    i
}
function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(4) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(bytes)
    if initialize_next(bytes, 1) == false { return 2 }
    if initialize_next(bytes, 2) == false { return 2 }
    if initialize_next(bytes, 3) == false { return 2 }
    if initialize_next(bytes, 4) == false { return 2 }
    if increase(&mutable bytes, 2) != 4 { return 3 }
    if increase(&mutable bytes, 4) != 4 { return 4 }
    if bytes[0] == 1 and bytes[1] == 2 and bytes[2] == 10 and bytes[3] == 11 { 0 } else { 1 }
}
"#;
    fixture.write("framed-loop/main.truss", source);
    let package = fixture.package("framed-loop");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "framed-loop");
    let report = check(&bytes, &package, &program, "increase").unwrap();
    assert!(report.contains("an exclusive mutable borrow"));
    let heap = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = heap(&bytes).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));
    assert!(report.contains("checked 14 typed heap element accesses"));

    let function = program
        .functions
        .iter()
        .position(|function| function.name == "increase")
        .unwrap();
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let text = scoped.image.text;
    let mut comparisons = linked.ranges[&function]
        .clone()
        .step_by(4)
        .filter(|&at| word_at(text, at) == 0xf100_127f); // CMP X19, #4.
    let entry = comparisons.next().unwrap() + 4;
    let latch = comparisons.next().unwrap() + 4;
    assert!(comparisons.next().is_none());
    assert_eq!(word_at(text, entry) & 0xff00_001f, 0x5400_0002); // B.HS.
    assert_eq!(word_at(text, latch - 8), 0x9100_0673); // ADD X19, X19, #1.
    assert_eq!(word_at(text, latch) & 0xff00_001f, 0x5400_0003); // B.LO.
    for (at, different) in [
        (entry, (word_at(text, entry) & !15) | 8), // B.HI admits the zero-iteration index.
        (latch - 8, 0x9100_0a73),                  // Step by two and miss a write.
        (latch, (word_at(text, latch) & !15) | 9), // B.LS visits one extra index.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, at, different));
        assert!(check(&altered, &package, &program, "increase").is_err());
        assert!(heap(&altered).is_err());
    }

    let short = source.replace(
        "increase(&mutable bytes, 2)",
        "increase(&mutable bytes[0..3], 2)",
    );
    let overflow = source
        .replace("initial >= 2", "initial >= 18446744073709551614")
        .replace("i < 4", "i < 18446744073709551615")
        .replace("i = i + 1", "i = i + 2")
        .replace("bytes[i]", "bytes[0]")
        .replace(
            "increase(&mutable bytes, 2)",
            "increase(&mutable bytes, 18446744073709551614)",
        )
        .replace(
            "increase(&mutable bytes, 4)",
            "increase(&mutable bytes, 18446744073709551614)",
        );
    for (source, expect_checked_step) in [(short, false), (overflow, true)] {
        fixture.write("framed-loop/main.truss", &source);
        let package = fixture.package("framed-loop");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "framed-loop");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        let bytes = fs::read(executable).unwrap();
        check(&bytes, &package, &program, "increase").unwrap();
        let (scoped, ranges) =
            artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
        let linked =
            verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
                .unwrap();
        assert_eq!(
            linked.ranges[&function].clone().step_by(4).any(|at| {
                let word = word_at(scoped.image.text, at);
                word == 0xb100_0a73 // ADDS X19, X19, #2.
            }),
            expect_checked_step
        );
    }
}

#[test]
fn checks_overflow_eliminated_only_within_bounded_loop_body() {
    let fixture = Fixture::new();
    fixture.write(
        "bounded-arithmetic/package.truss",
        r#"package "bounded-arithmetic" {}"#,
    );
    let source = r#"
function take_seed(seed: UInt64) -> UInt64 { seed }

function scaled(words: &mutable Slice<UInt8>, initial: UInt64, seed: UInt64) -> UInt64
    effects { write(words) }
    requires initial >= 2
{
    let mutable i = initial
    while i < 4 {
        let multiplier = i * 3
        let current_seed = take_seed(seed)
        let value = current_seed + 17 * i
        words[i] = UInt8(multiplier + value)
        i = i + 1
    }
    i
}

function main() -> UInt8 effects { host_io } {
    let mutable words = match allocate<UInt8>(4) {
        Success(storage) => storage,
        Error(_) => { return 2 },
    }
    defer release_storage(words)
    if initialize_next(words, 1) == false { return 3 }
    if initialize_next(words, 2) == false { return 3 }
    if initialize_next(words, 3) == false { return 3 }
    if initialize_next(words, 4) == false { return 3 }
    if scaled(&mutable words, 2, 7) != 4 { return 4 }
    if scaled(&mutable words, 18446744073709551615, 18446744073709551615) != 18446744073709551615 {
        return 5
    }
    if words[0] == 1 and words[1] == 2 and words[2] == 47 and words[3] == 67 { 0 } else { 1 }
}
"#;
    let compiler = fixture.stage_one();
    let path = "bounded-arithmetic/main.truss";
    fixture.write(path, source);
    let package = fixture.package("bounded-arithmetic");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "bounded-arithmetic");
    assert!(Command::new(&image).status().unwrap().success());
    let bytes = fs::read(image).unwrap();
    check(&bytes, &package, &program, "scaled").unwrap();
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let function = program
        .functions
        .iter()
        .position(|function| function.name == "scaled")
        .unwrap();
    let text = scoped.image.text;
    let body = linked.ranges[&function].clone();
    let instructions = || body.clone().step_by(4).map(|at| (at, word_at(text, at)));
    let multiplies: Vec<_> = instructions()
        .filter(|&(_, word)| word & 0xffe0_fc00 == 0x9b00_7c00)
        .collect();
    assert_eq!(multiplies.len(), 1); // MUL i by 3.
    assert!(instructions().any(|(_, word)| word & 0xffe0_fc00 == 0x8b00_1000)); // ADD for 17*i.
    assert!(!instructions().any(|(_, word)| word & 0xffe0_fc00 == 0x9bc0_7c00)); // UMULH.
    assert!(instructions().any(|(_, word)| word & 0xff20_0000 == 0xab00_0000)); // ADDS.
    let (at, multiply) = multiplies[0];
    let add = 0x8b00_0000 | (multiply & 0x001f_03ff);
    let altered = resign(&bytes, |text| replace_word(text, at, add));
    assert!(check(&altered, &package, &program, "scaled").is_err());

    let addition_overflow = source.replace(
        "scaled(&mutable words, 2, 7)",
        "scaled(&mutable words, 2, 18446744073709551615)",
    );
    let multiplication_overflow = source
        .replace("initial >= 2", "initial >= 18446744073709551614")
        .replace("i < 4", "i < 18446744073709551615")
        .replace(
            "scaled(&mutable words, 2, 7)",
            "scaled(&mutable words, 18446744073709551614, 0)",
        );
    let short_slice = source.replace(
        "scaled(&mutable words, 2, 7)",
        "scaled(&mutable words[0..2], 2, 7)",
    );
    let after_loop_overflow = source
        .replace("    i\n}", "    let scaled = i * 3\n    scaled\n}")
        .replace(
            "scaled(&mutable words, 2, 7) != 4",
            "scaled(&mutable words, 2, 7) != 12",
        );
    for (variant, verify_symbolically) in [
        (addition_overflow, true),
        (short_slice, true),
        (multiplication_overflow, false),
        (after_loop_overflow, false),
    ] {
        fixture.write(path, &variant);
        let package = fixture.package("bounded-arithmetic");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let image = fixture.build_image(&compiler, "bounded-arithmetic");
        assert_eq!(Command::new(&image).status().unwrap().signal(), Some(5));
        // The symbolic ARM64 checker only models UMULH for products that fit.
        if verify_symbolically {
            check(&fs::read(image).unwrap(), &package, &program, "scaled").unwrap();
        }
    }
}

#[test]
fn checks_lower_bound_from_the_preceding_framed_loop() {
    let fixture = Fixture::new();
    fixture.write(
        "successive-loops/package.truss",
        r#"package "successive-loops" {}"#,
    );
    let source = r#"
function permit_copy(index: UInt64) -> Bool { index < 9 }

function copy_tail(bytes: &mutable Slice<UInt8>, start: UInt64) -> UInt64
    effects { read(bytes), write(bytes) }
    requires bytes.len >= 8
{
    let mutable i = start
    while i < 4 { i = i + 1 }
    while i < 8 {
        if permit_copy(i) == false { return i }
        bytes[i] = bytes[i - 4]
        i = i + 1
    }
    i
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 8] = [1, 2, 3, 4, 0, 0, 0, 0]
    let end = copy_tail(&mutable bytes, 0)
    if end == 8 and bytes[4] == 1 and bytes[7] == 4 { 0 } else { 1 }
}
"#;
    let compiler = fixture.stage_one();
    let path = "successive-loops/main.truss";
    fixture.write(path, source);
    let package = fixture.package("successive-loops");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "successive-loops");
    assert!(Command::new(&image).status().unwrap().success());
    let bytes = fs::read(image).unwrap();
    check(&bytes, &package, &program, "copy_tail").unwrap();
    let (scoped, _) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let subtraction = function_range(&bytes, &package, &program, "copy_tail")
        .step_by(4)
        .find_map(|at| {
            let word = word_at(scoped.image.text, at);
            (word & 0xffc0_0000 == 0xd100_0000 && (word >> 10) & 0xfff == 4).then_some((at, word))
        })
        .expect("unchecked SUB #4 after the completed first loop");
    let altered = resign(&bytes, |text| {
        replace_word(text, subtraction.0, subtraction.1 + (1 << 10));
    });
    assert!(check(&altered, &package, &program, "copy_tail").is_err());

    let bypass = source
        .replace("start: UInt64", "start: UInt64, run_first: Bool")
        .replace(
            "    while i < 4 { i = i + 1 }",
            "    if run_first { while i < 4 { i = i + 1 } }",
        )
        .replace(
            "copy_tail(&mutable bytes, 0)",
            "copy_tail(&mutable bytes, 0, false)",
        );
    fixture.write(path, &bypass);
    let package = fixture.package("successive-loops");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "successive-loops");
    assert_eq!(Command::new(&image).status().unwrap().signal(), Some(5));
    check(&fs::read(image).unwrap(), &package, &program, "copy_tail").unwrap();
}

#[test]
fn checks_bounded_latch_with_linked_call_and_early_return() {
    let fixture = Fixture::new();
    fixture.write(
        "frame-loop-branch/package.truss",
        r#"package "frame-loop-branch" {}"#,
    );
    let source = r#"
function allowed(value: UInt8, reject: UInt8) -> Bool { value != reject }

function change(bytes: &mutable Slice<UInt8>, initial: UInt64, reject: UInt8) -> UInt64
    effects { read(bytes), write(bytes) }
    requires initial >= 2
{
    let seed = bytes[0]
    let first = seed + 1
    let second = first + 2
    let delta = second + 3
    let mutable i = initial
    while i < 4 {
        if allowed(bytes[i], reject) == false { return i }
        let value = bytes[i] + delta
        bytes[i] = value
        i = i + 1
    }
    i
}

function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(4) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(bytes)
    if initialize_next(bytes, 1) == false { return 2 }
    if initialize_next(bytes, 2) == false { return 2 }
    if initialize_next(bytes, 3) == false { return 2 }
    if initialize_next(bytes, 4) == false { return 2 }
    if change(&mutable bytes, 2, 4) != 3 { return 3 }
    if change(&mutable bytes, 4, 0) != 4 { return 4 }
    if change(&mutable bytes, 3, 0) != 4 { return 5 }
    if bytes[0] == 1 and bytes[1] == 2 and bytes[2] == 10 and bytes[3] == 11 { 0 } else { 1 }
}
"#;
    fixture.write("frame-loop-branch/main.truss", source);
    let package = fixture.package("frame-loop-branch");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "frame-loop-branch");
    check(&bytes, &package, &program, "change").unwrap();
    let heap = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = heap(&bytes).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));
    assert!(report.contains("checked 18 typed heap element accesses"));

    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let function = program
        .functions
        .iter()
        .position(|function| function.name == "change")
        .unwrap();
    let [helper] = linked.calls[&function].as_slice() else {
        panic!("expected the physical allowed call");
    };
    let body = linked.ranges[&function].clone();
    let text = scoped.image.text;
    let call = body.start + helper.offset;
    assert!(helper.rotate.is_none());
    assert_eq!(word_at(text, call) & 0xfc00_0000, 0x9400_0000); // BL.
    let early_return = call + 4;
    assert_eq!(word_at(text, early_return), 0xb400_0040); // CBZ X0, +8.
    let saved_argument = (body.start..call)
        .step_by(4)
        .find(|&at| {
            let word = word_at(text, at);
            word & 0xffff_ffe0 == 0xaa03_03e0 && (19..=28).contains(&(word & 31))
        })
        .expect("the incoming reject byte is copied to a saved register");
    let back_edge = body
        .step_by(4)
        .find(|&at| word_at(text, at) & 0xff80_001f == 0x5480_0003)
        .expect("expected the bounded latch's backward B.LO");
    assert_eq!(word_at(text, back_edge - 8), 0x9100_0673); // ADD X19, X19, #1.
    assert!(early_return < back_edge - 8);

    let continue_branch = early_return + 4;
    let skip_writes = (back_edge - 8 - continue_branch) as u32 / 4;
    assert_eq!(word_at(text, continue_branch) & 0xfc00_0000, 0x1400_0000);
    for (at, different) in [
        (early_return, 0xb500_0040), // Return early on a successful call.
        (saved_argument, word_at(text, saved_argument) | (31 << 16)), // Discard the reject byte.
        (continue_branch, 0x1400_0000 | skip_writes), // Skip the successful store.
        (back_edge, (word_at(text, back_edge) & !15) | 9), // B.LS visits one extra index.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, at, different));
        assert!(check(&altered, &package, &program, "change").is_err());
        assert!(heap(&altered).is_err());
    }

    let short = source.replace(
        "change(&mutable bytes, 3, 0)",
        "change(&mutable bytes[0..3], 3, 0)",
    );
    fixture.write("frame-loop-branch/main.truss", &short);
    let package = fixture.package("frame-loop-branch");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let executable = fixture.build_image(&compiler, "frame-loop-branch");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
    check(&fs::read(executable).unwrap(), &package, &program, "change").unwrap();
}

#[test]
fn checks_saved_large_loop_limit_across_call() {
    let fixture = Fixture::new();
    fixture.write(
        "retained-loop-limit/package.truss",
        r#"package "retained-loop-limit" {}"#,
    );
    let source = r#"
function stop_at(index: UInt64, stop: UInt64) -> Bool { index == stop }

function visit(bytes: &mutable Slice<UInt8>, initial: UInt64, stop: UInt64) -> UInt64
    effects { write(bytes) }
    requires initial >= 262234
{
    let mutable index = initial
    while index < 262237 {
        if stop_at(index, stop) { return index }
        bytes[index - 262234] = 9
        index = index + 1
    }
    index
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 3] = [1, 2, 3]
    if visit(&mutable bytes, 262234, 262235) != 262235 { return 1 }
    if bytes[0] != 9 or bytes[1] != 2 or bytes[2] != 3 { return 2 }
    if visit(&mutable bytes, 262235, 262238) != 262237 { return 3 }
    if bytes[1] != 9 or bytes[2] != 9 { return 4 }
    if visit(&mutable bytes[0..0], 262237, 262238) == 262237 { 0 } else { 5 }
}
"#;
    let path = "retained-loop-limit/main.truss";
    fixture.write(path, source);
    let package = fixture.package("retained-loop-limit");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let image = fixture.build_image(&compiler, "retained-loop-limit");
    assert!(Command::new(&image).status().unwrap().success());
    let bytes = fs::read(image).unwrap();
    check(&bytes, &package, &program, "visit").unwrap();

    let (scoped, _) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let body = function_range(&bytes, &package, &program, "visit");
    let text = scoped.image.text;
    let materialize = body
        .clone()
        .step_by(4)
        .find(|&at| word_at(text, at) & !31 == 0xd280_0ba0)
        .expect("load the low half of the loop limit");
    let register = word_at(text, materialize) & 31;
    assert!((19..=28).contains(&register));
    assert_eq!(word_at(text, materialize + 4), 0xf2a0_0080 | register);
    let comparisons: Vec<_> = body
        .step_by(4)
        .filter(|&at| word_at(text, at) == (0xeb00_027f | (register << 16)))
        .collect();
    let [entry, latch] = comparisons[..] else {
        panic!("expected both loop guards to use the saved limit");
    };
    assert_eq!(entry, materialize + 8);
    assert!(
        (entry + 4..latch)
            .step_by(4)
            .any(|at| word_at(text, at) >> 26 == 0b100101)
    );
    assert_eq!(word_at(text, latch - 4), 0x9100_0673);
    for (at, replacement) in [
        (materialize, word_at(text, materialize) + 32),
        (latch, 0xeb00_027f),
    ] {
        let altered = resign(&bytes, |text| replace_word(text, at, replacement));
        assert!(check(&altered, &package, &program, "visit").is_err());
    }

    let short = source.replace(
        "visit(&mutable bytes, 262235, 262238)",
        "visit(&mutable bytes[0..2], 262235, 262238)",
    );
    fixture.write(path, &short);
    let package = fixture.package("retained-loop-limit");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "retained-loop-limit");
    assert_eq!(Command::new(&image).status().unwrap().signal(), Some(5));
    check(&fs::read(image).unwrap(), &package, &program, "visit").unwrap();
}

#[test]
fn checks_guarded_framed_record_replacement_and_field_order() {
    let fixture = Fixture::new();
    fixture.write("record-store/package.truss", "package \"record-store\" {}");
    let source = r#"
record Row { key: UInt64, count: UInt64 }
function replace(rows: &mutable Slice<Row>, index: UInt64, key: UInt64, count: UInt64)
    -> () effects { write(rows) }
{
    rows[index] = Row { key: key, count: count + 1 }
}
function main() -> UInt8 effects { host_io } {
    let mutable rows = match allocate<Row>(2) {
        Success(storage) => storage,
        Error(_) => { return 2 },
    }
    defer release_storage(rows)
    if initialize_next(rows, Row { key: 11, count: 17 }) == false { return 3 }
    if initialize_next(rows, Row { key: 19, count: 23 }) == false { return 4 }
    replace(&mutable rows, 1, 7, 41)
    let first = rows[0]
    let second = rows[1]
    if first.key == 11 and first.count == 17 and second.key == 7 and second.count == 42 { 0 } else { 1 }
}
"#;
    fixture.write("record-store/main.truss", source);
    let approved = fixture.package("record-store");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "record-store");
    let checked = verify_image::native_host::check_heap_bytes(
        &bytes,
        &program,
        approved.lock_id,
        approved.source_id,
    )
    .unwrap();
    assert!(
        checked
            .report
            .contains("verified 2 closed linked heap scenarios")
    );
    let replace = program
        .functions
        .iter()
        .position(|function| function.name == "replace")
        .unwrap();
    let body = &checked.linked.ranges[&replace];
    let text = checked.image.image.text;
    let at = |opcode| {
        let mut sites = body
            .clone()
            .step_by(4)
            .filter(|&offset| word_at(text, offset) == opcode);
        let found = sites.next().unwrap();
        assert!(sites.next().is_none());
        found
    };
    let bounds = at(0xeb01_007f) + 4; // CMP X3, X1, then its guard.
    let overflow = at(0xb100_056b) + 4; // ADDS X11, X11, #1, then its guard.
    let address = at(0x8b03_1042); // ADD X2, X2, X3, LSL #4
    assert!(bounds < overflow && overflow < address);
    assert_eq!(word_at(text, bounds), 0x5400_0043); // B.LO
    assert_eq!(word_at(text, overflow), 0x5400_0043);
    assert_eq!(word_at(text, address + 4), 0xf900_044c); // STR X12, [X2, #8]
    assert_eq!(word_at(text, address + 8), 0xf900_004b); // STR X11, [X2]
    assert!(
        (bounds..=address)
            .step_by(4)
            .all(|at| { !matches!(word_at(text, at) & !31, 0xf81f_0fe0 | 0xf841_07e0) })
    );
    for (offset, opcode) in [
        (bounds, 0x5400_0042),      // Reverse the bounds condition.
        (overflow, 0x5400_0042),    // Reverse the overflow condition.
        (address + 4, 0xf900_044b), // Write the first field twice.
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, opcode));
        assert!(
            verify_image::native_host::verify_heap_bytes(
                &changed,
                &program,
                approved.lock_id,
                approved.source_id
            )
            .is_err()
        );
    }
    for input in [
        "replace(&mutable rows, 2, 7, 41)",
        "replace(&mutable rows, 1, 7, 18446744073709551615)",
    ] {
        fixture.write(
            "record-store/main.truss",
            &source.replace("replace(&mutable rows, 1, 7, 41)", input),
        );
        let image = fixture.build_image(&compiler, "record-store");
        let status = Command::new(image).status().unwrap();
        assert_eq!(status.signal(), Some(5)); // Darwin SIGTRAP from BRK.
    }
}

#[test]
fn checks_direct_signed_call_arguments_and_retains_computed_argument_guards() {
    let fixture = Fixture::new();
    fixture.write("direct-call/package.truss", "package \"direct-call\" {}");
    fixture.write(
        "direct-call/main.truss",
        r#"
function difference(left: Int64, right: Int64) -> Int64 { left - right }
function plus(left: Int64, right: Int64) -> Int64 { left + right }
function compose(left: Int64, right: Int64) -> Int64 {
    let first = difference(left, right)
    let second = plus(first, 5)
    difference(second, right)
}
function guarded(left: Int64, right: Int64) -> Int64 { difference(left + 1, right) }
function main() -> UInt8 {
    if compose(-8, 3) == -9 and guarded(8, 3) == 6 { 0 } else { 1 }
}
"#,
    );
    let approved = fixture.package("direct-call");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "direct-call");
    let verify = |bytes: &[u8]| {
        artifact::verify_program_bytes(bytes, &program, approved.lock_id, approved.source_id)
            .map(|_| ())
    };
    verify(&bytes).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let range = |name| function_range(&bytes, &approved, &program, name);
    let call_sites = |name| {
        range(name)
            .step_by(4)
            .filter_map(|offset| {
                let word = word_at(image.text, offset);
                let displacement = ((word << 6) as i32 >> 6) as isize * 4;
                (word & 0xfc00_0000 == 0x9400_0000)
                    .then(|| (offset, offset.checked_add_signed(displacement).unwrap()))
            })
            .collect::<Vec<_>>()
    };
    let [
        (first, first_target),
        (second, second_target),
        (third, third_target),
    ] = call_sites("compose")[..]
    else {
        panic!("expected all three typed calls");
    };
    let difference = range("difference").start;
    assert_eq!(
        [first_target, second_target, third_target],
        [difference, range("plus").start, difference]
    );
    assert_eq!(word_at(image.text, first - 8), 0xf85f_83a0); // LDUR X0, [X29, #-8]
    assert_eq!(word_at(image.text, first - 4), 0xf85f_03a1); // LDUR X1, [X29, #-16]
    assert_eq!(word_at(image.text, second - 8), 0xf85e_83a0); // LDUR X0, [X29, #-24]
    assert_eq!(word_at(image.text, second - 4), 0xd280_00a1); // MOVZ X1, #5
    assert_eq!(word_at(image.text, third - 4), 0xf85f_03a1); // LDUR X1, [X29, #-16]
    assert_eq!(word_at(image.text, third + 4), 0xf81f_0fe0); // Keep the result on the operand stack.

    for (offset, replacement) in [(first - 8, 0xf85f_03a0), (second - 4, 0xd280_00c1)] {
        let changed = resign(&bytes, |text| replace_word(text, offset, replacement));
        let error = verify(&changed).err().unwrap();
        assert!(error.contains("different scalar argument"), "{error}");
    }
    let displacement = (difference as isize - second as isize) / 4;
    let changed_target = resign(&bytes, |text| {
        replace_word(
            text,
            second,
            0x9400_0000 | (displacement as u32 & 0x03ff_ffff),
        );
    });
    assert!(verify(&changed_target).is_err());

    let [(guarded_call, guarded_target)] = call_sites("guarded")[..] else {
        panic!("expected one call after the checked addition");
    };
    assert_eq!(guarded_target, difference);
    assert_eq!(word_at(image.text, guarded_call - 8), 0xf841_07e1); // LDR X1, [SP], #16
    assert_eq!(word_at(image.text, guarded_call - 4), 0xf841_07e0); // LDR X0, [SP], #16
    let guard = (range("guarded").start..guarded_call)
        .step_by(4)
        .find(|&offset| word_at(image.text, offset) == 0x5400_0047) // B.VC
        .expect("signed overflow check before the call");
    let skipped_guard = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002));
    assert!(verify(&skipped_guard).is_err());
}

#[test]
fn checks_register_call_results_through_a_checked_expression() {
    let fixture = Fixture::new();
    fixture.write("call-result/package.truss", "package \"call-result\" {}");
    let value = 0x8123_abcd_u32;
    let result = (value.rotate_right(1) ^ value.rotate_right(7) ^ (value >> 3)).rotate_right(3);
    let source = format!(
        r#"
function rotate(value: UInt32, amount: UnsignedWord) -> UInt32 {{
    bitwise_or(shift_right(value, amount), shift_left(value, 32 - amount))
}}
function selected(value: UInt32, amount: UnsignedWord) -> UInt32 {{
    if amount == 7 {{ value }} else {{ 0 }}
}}
function first(values: &Slice<UInt32>) -> UInt32 effects {{ read(values) }} {{ values[0] }}
function chain(value: UInt32, amount: UnsignedWord) -> UInt32 {{
    let mixed = bitwise_xor(bitwise_xor(rotate(value, 1), rotate(value, amount)), shift_right(value, 3))
    let saved = rotate(mixed, 3)
    saved
}}
function main() -> UInt8 {{
    let input: [UInt32; 1] = [{value}]
    let value = selected(first(&input), 7)
    if chain(value, 7) == {result} {{ 0 }} else {{ 1 }}
}}
"#,
    );
    fixture.write("call-result/main.truss", &source);
    let approved = fixture.package("call-result");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "call-result");
    closed_check(&bytes, &approved, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let body = function_range(&bytes, &approved, &program, "chain");
    let rotate = function_range(&bytes, &approved, &program, "rotate").start;
    let calls: Vec<_> = body
        .step_by(4)
        .filter(|&at| word_at(image.text, at) & 0xfc00_0000 == 0x9400_0000)
        .collect();
    let [first, second, third] = calls[..] else {
        panic!("expected all three calls in the expression and final binding");
    };
    for &at in &calls {
        let word = word_at(image.text, at);
        let displacement = ((word << 6) as i32 >> 6) as isize * 4;
        assert_eq!(at.checked_add_signed(displacement), Some(rotate));
    }
    assert_eq!(word_at(image.text, first + 4), 0xf81f_0fe0); // Preserve X0 across BL.
    assert_eq!(word_at(image.text, second + 4), 0xf841_07e9); // Pop only the older value.
    assert_eq!(word_at(image.text, second + 8), 0xca00_0120); // EOR X0, X9, X0
    assert_eq!(word_at(image.text, second + 12), 0xaa00_03eb); // MOV X11, X0
    assert_eq!(word_at(image.text, third + 4), 0xf81e_03a0); // STUR X0, [X29, #-32]
    assert!(
        (second + 8..third)
            .step_by(4)
            .all(|at| { !matches!(word_at(image.text, at) & !31, 0xf81f_0fe0 | 0xf841_07e0) })
    );

    let wrong_value = resign(&bytes, |text| replace_word(text, second + 8, 0xca09_0120));
    assert!(closed_check(&wrong_value, &approved, &program).is_err());
    let alternative = function_range(&bytes, &approved, &program, "selected").start;
    let wrong_target = resign(&bytes, |text| {
        let displacement = (alternative as isize - second as isize) / 4;
        replace_word(
            text,
            second,
            0x9400_0000 | (displacement as u32 & 0x03ff_ffff),
        );
    });
    assert!(closed_check(&wrong_target, &approved, &program).is_err());

    fixture.write(
        "call-result/main.truss",
        &source.replace("chain(value, 7)", "chain(value, 32)"),
    );
    let approved = fixture.package("call-result");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "call-result")).unwrap();
    closed_check(&bytes, &approved, &program).unwrap();
    let rotate = function_range(&bytes, &approved, &program, "rotate").start;
    let skipped_guard = resign(&bytes, |text| replace_word(text, rotate + 8, 0x1400_0002));
    assert!(closed_check(&skipped_guard, &approved, &program).is_err());
}

#[test]
fn checks_branches_that_consume_a_scalar_call_result() {
    let fixture = Fixture::new();
    fixture.write(
        "call-condition/package.truss",
        "package \"call-condition\" {}",
    );
    fixture.write(
        "call-condition/main.truss",
        r#"
function identity(value: UInt64) -> UInt64 { value }
function nonzero(value: UInt64) -> Bool { value != 0 }
function equal(value: UInt64) -> UInt64 {
    if identity(value) == 0 { 5 } else { 11 }
}
function unequal(value: UInt64) -> UInt64 {
    if identity(value) != 0 { 7 } else { 13 }
}
function boolean(value: UInt64) -> UInt64 {
    if nonzero(value) { 17 } else { 23 }
}
function nested(value: UInt64, bias: UInt64) -> UInt64 {
    wrapping_add(bias, if identity(value) == 0 { 29 } else { 31 })
}
function guarded(value: UInt64) -> UInt64 {
    if identity(value - 1) == 0 { 37 } else { 41 }
}
function main() -> UInt8 {
    if equal(0) == 5 and equal(256) == 11 and unequal(0) == 13 and unequal(256) == 7
        and boolean(0) == 23 and boolean(256) == 17
        and nested(0, 10) == 39 and nested(256, 10) == 41
        and guarded(1) == 37 and guarded(257) == 41 { 0 } else { 1 }
}
"#,
    );
    let approved = fixture.package("call-condition");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let image = fixture.build_image(&compiler, "call-condition");
    assert!(Command::new(&image).status().unwrap().success());
    let bytes = fs::read(image).unwrap();
    let verify = |image: &[u8]| {
        artifact::verify_program_bytes(image, &program, approved.lock_id, approved.source_id)
            .map(|_| ())
    };
    verify(&bytes).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    for (name, expected) in [
        ("equal", 0xb400_0040),   // CBZ X0, +8
        ("unequal", 0xb500_0040), // CBNZ X0, +8
        ("boolean", 0xb500_0040),
        ("nested", 0xb400_0040),
        ("guarded", 0xb400_0040),
    ] {
        let call = function_range(&bytes, &approved, &program, name)
            .step_by(4)
            .find(|&at| word_at(image.text, at) & 0xfc00_0000 == 0x9400_0000)
            .expect("linked direct call");
        assert_eq!(word_at(image.text, call + 4), expected, "{name}");
        assert_eq!(word_at(image.text, call + 8) & 0xfc00_0000, 0x1400_0000);
        let reversed = resign(&bytes, |text| {
            replace_word(text, call + 4, expected ^ (1 << 24))
        });
        assert!(verify(&reversed).is_err(), "{name}");
    }
}

#[test]
fn rejects_changed_exec_stdio_destinations() {
    use crate::{host::Import, target::Target};

    let fixture = Fixture::new();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/subprocess/tests");
    let stage = |case: &str, target: Target| {
        let package = fixture.0.join(case);
        fs::create_dir(&package).unwrap();
        let original = source.join(case);
        fs::copy(
            original.join("package.truss"),
            package.join("package.truss"),
        )
        .unwrap();
        let lock = crate::package::locks::read_required(&original, target, false).unwrap();
        fs::write(package.join(target.lock_name(false)), lock).unwrap();
        fs::copy(source.join("stdio/main.truss"), package.join("main.truss")).unwrap();
        copy_dependencies(&package);
        Inputs::resolve_with_overrides(&package, &[], target)
            .unwrap()
            .load_checked_lock()
            .unwrap()
    };

    let darwin = stage("stdio", Target::DarwinArm64);
    let program = darwin.elaborate().unwrap();
    let compiler = fixture.stage_one();
    let image = fs::read(fixture.build_image(&compiler, "stdio")).unwrap();
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_bytes(bytes, &program, darwin.lock_id, darwin.source_id)
    };
    let report = verify(&image).unwrap();
    assert!(
        report.contains("selected stdin/stdout destinations"),
        "{report}"
    );
    let scoped = linked::scoped_image(&image).unwrap();
    let input_call = scoped
        .external_calls
        .iter()
        .find_map(|(&at, &import)| (import == Import::PosixSpawnActionsDup2).then_some(at))
        .expect("child stdin dup2 action");
    assert_eq!(word_at(scoped.image.text, input_call - 4), 0x5280_0002); // mov w2, #0
    let changed = resign(&image, |text| {
        replace_word(text, input_call - 4, 0x5280_0042)
    });
    let error = verify(&changed).unwrap_err();
    assert!(
        error.contains("linked host adapter differs from approved function start_stdio"),
        "{error}"
    );

    let linux = stage("linux-stdio", Target::LinuxArm64);
    let program = linux.elaborate().unwrap();
    let image = fixture.0.join("linux-stdio.elf");
    native::link_linux(&program, linux.lock_id, linux.source_id, &image)
        .unwrap()
        .install(&image)
        .unwrap();
    let verify = |path: &Path| native::verify_linux(path, &program, linux.lock_id, linux.source_id);
    let report = verify(&image).unwrap();
    assert!(
        report.contains("close-on-exec launch report and selected-child routes"),
        "{report}"
    );
    let mut bytes = fs::read(&image).unwrap();
    let output_route: Vec<u8> = [
        0xb940_1be0_u32, // ldr w0, [sp, #24]
        0xd280_0021,     // mov x1, #1
        0xd280_0002,     // mov x2, #0
        0xd280_0308,     // mov x8, #24 (dup3)
        0xd400_0001,     // svc #0
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    let mut sites = bytes
        .windows(output_route.len())
        .enumerate()
        .filter_map(|(at, window)| (window == output_route).then_some(at));
    let route = sites.next().expect("child stdout dup3 route");
    assert!(sites.next().is_none(), "child stdout route is ambiguous");
    replace_word(&mut bytes, route + 4, 0xd280_0041); // mov x1, #2
    let changed = fixture.0.join("linux-stdio-changed.elf");
    fs::write(&changed, bytes).unwrap();
    let error = verify(&changed).unwrap_err();
    assert!(
        error.contains("ELF exec with child stdin/stdout thunk changed"),
        "{error}"
    );
}

#[test]
fn checks_linked_host_adapter_bytes_and_resolved_stubs() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write("host/package.truss", "package \"host-adapters\" {}");
    fixture.write(
        "host/main.truss",
        r#"
external function map(size: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map";
external function unmap(owner: ByteRegion) -> () effects { host_io } = "memory_unmap";
external function send(fd: UInt32, data: &Slice<UInt8>) -> UnsignedWord
    effects { host_io, read(data) } = "send_no_signal";
external function bind_address(fd: UInt32, address: &Slice<UInt8>) -> UInt32
    effects { host_io, read(address) } = "bind_ipv4";
external function open(path: &Slice<UInt8>, flags: UInt32, mode: UInt16) -> UInt32
    effects { host_io, read(path) } = "open_checked";
external function launch(path: &Slice<UInt8>, arguments: &Slice<UInt8>) -> UInt32
    effects { host_io, read(path), read(arguments) } = "process_run_checked";
external function clock(id: UInt32) -> UnsignedWord effects { host_io } = "monotonic_clock";
function main() -> UInt8 effects { host_io } {
    let owner = map(16)
    let fd = open(&"ignored", 0, 0)
    let bound = bind_address(fd, &owner)
    let sent = send(fd, &owner)
    unmap(owner)
    let exit = launch(&"ignored", &"")
    let ticks = clock(6)
    UInt8(ticks modulo 255)
}
"#,
    );
    let package = fixture.package("host");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "host");
    let bytes = fs::read(&image).unwrap();
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_bytes(bytes, &program, package.lock_id, package.source_id)
    };
    let report = verify(&bytes).unwrap();
    for assumption in [
        "mmap.zeroed-private-byte-region",
        "munmap.owned-byte-region",
        "send.shared-byte-span.no-sigpipe",
        "bind.ipv4-address",
        "open",
        "posix_spawn",
        "clock_gettime_nsec_np",
    ] {
        assert!(report.contains(&format!("assumption darwin.libSystem.{assumption}.v1")));
    }

    let scoped = linked::scoped_image(&bytes).unwrap();
    let call = |import| {
        scoped
            .external_calls
            .iter()
            .find_map(|(&at, &actual)| (actual == import).then_some(at))
            .unwrap()
    };
    let send = call(crate::host::Import::SendNoSignal);
    let bind = call(crate::host::Import::BindIpv4);
    let map = call(crate::host::Import::Mmap);
    for at in [send - 4, bind - 12, map - 24] {
        // Rebuild the canonical Mach-O layout and signature with one changed
        // ABI setup instruction and the original import table and source pins.
        let changed = resign(&bytes, |text| replace_word(text, at, 0xd280_0003));
        let error = verify(&changed).unwrap_err();
        assert!(error.contains("linked host adapter differs"), "{error}");
    }
    let entry = scoped.image.entry;
    let jump = 0x1400_0000 | ((send - entry) / 4) as u32;
    let changed = resign(&bytes, |text| replace_word(text, entry, jump));
    assert!(
        verify(&changed)
            .unwrap_err()
            .contains("direct branch enters the middle")
    );
    let mut object = unlinked_object(&scoped);
    for call in &mut object.external_calls {
        if call.offset as usize == send {
            call.symbol = "_bind".to_owned();
        } else if call.offset as usize == bind {
            call.symbol = "_send".to_owned();
        }
    }
    let changed = macho_exec::link(&object, scoped.image.evidence).unwrap();
    assert!(
        verify(&changed)
            .unwrap_err()
            .contains("linked host adapter differs")
    );
    let mut evidence = scoped.image.evidence.to_vec();
    let assumption = b"darwin.libSystem.send.shared-byte-span.no-sigpipe.v1";
    let at = evidence
        .windows(assumption.len())
        .position(|window| window == assumption)
        .unwrap();
    evidence[at] = b'x';
    let changed = macho_exec::link(&unlinked_object(&scoped), &evidence).unwrap();
    assert!(
        verify(&changed)
            .unwrap_err()
            .contains("recorded host assumptions differ from the linked imports")
    );
}

#[test]
fn rejects_malformed_linked_darwin_unix_socket_address_windows() {
    use crate::host::Import;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write(
        "unix-socket/package.truss",
        r#"package "unix-socket-windows" {
            requires UnixSocket from "truss/network/unix-socket" version "1.0.0"
            bind UnixSocket to provider "truss/network/unix-socket/system" version "1.0.0"
        }"#,
    );
    fixture.write(
        "unix-socket/main.truss",
        r#"
function main() -> UInt8 imports U = UnixSocket effects { host_io } {
    let listener = U.listen(&"/tmp/truss-unix-window")
    let stream = U.connect_until(&"/tmp/truss-unix-window", 0)
    let first = U.close_listener(listener)
    let second = U.close_stream(stream)
    if first and second { 0 } else { 1 }
}
"#,
    );
    copy_dependencies(&fixture.0.join("unix-socket"));
    let package = fixture.package("unix-socket");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "unix-socket");
    let bytes = fs::read(&image).unwrap();
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_bytes(bytes, &program, package.lock_id, package.source_id)
    };
    let report = verify(&bytes).unwrap();
    let scoped = linked::scoped_image(&bytes).unwrap();
    for import in [Import::BindUnix, Import::SocketConnectUnix] {
        assert!(report.contains(&import.assumption()), "{report}");
        let call = scoped
            .external_calls
            .iter()
            .find_map(|(&at, &binding)| (binding.symbol() == import.symbol()).then_some(at))
            .unwrap();
        let guard = call - 12;
        assert_eq!(word_at(scoped.image.text, guard), 0xf101_a85f); // cmp x2, #106
        let changed = resign(&bytes, |text| replace_word(text, guard, 0xf101_a45f));
        let error = verify(&changed).unwrap_err();
        assert!(error.contains("linked host adapter differs"), "{error}");
    }
}

#[test]
fn checks_closed_linked_growth_and_cleanup_across_mapping_outcomes() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write(
        "heap/package.truss",
        r#"package "linked-heap" {
            requires Memory from "truss/memory/regions" version "1.0.0"
            bind Memory to provider "truss/memory/regions/system" version "1.0.0"
        }"#,
    );
    copy_dependencies(&fixture.0.join("heap"));
    fixture.write(
        "heap/main.truss",
        r#"
function seed(bytes: &mutable Slice<UInt8>) -> () effects { write(bytes) } {
    bytes[0] = 17
    bytes[1] = 39
    bytes[2] = 81
}

function matches(bytes: &Slice<UInt8>) -> Bool effects { read(bytes) } {
    bytes[0] == 17 and bytes[1] == 39 and bytes[2] == 81 and bytes[3] == 0
}

function empty(bytes: &Slice<UInt8>) -> Bool { bytes.len == 0 }

function main() -> UInt8 imports Heap = Memory effects { host_io } {
    let mutable original = Heap.reserve(8)
    if original.len == 0 {
        let valid = empty(&original)
        Heap.release(original)
        return if valid { 0 } else { 2 }
    }
    seed(&mutable original[0..3])
    let grown = Heap.grow(original, 3, 16)
    let length = grown.len
    let contents = matches(&grown[0..4])
    Heap.release(grown)
    if contents and (length == 8 or length == 16) { 0 } else { 1 }
}
"#,
    );
    let package = fixture.package("heap");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "heap");
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = verify(&bytes).unwrap();
    for scenario in [
        "all allocations succeed, 2 mapped, 2 released, exit 0",
        "allocation request 1 fails, 0 mapped, 0 released, exit 0",
        "allocation request 2 fails, 1 mapped, 1 released, exit 0",
    ] {
        assert!(report.contains(scenario), "{report}");
    }
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let copy = program
        .functions
        .iter()
        .position(|function| function.name == "copy")
        .unwrap();
    let at = linked.ranges[&copy]
        .clone()
        .step_by(4)
        .find(|&at| word_at(scoped.image.text, at) & 0xffe0_fc00 == 0x3820_7800)
        .expect("linked byte-copy store");
    let changed = resign(&bytes, |text| {
        replace_word(text, at, word_at(text, at) | 31)
    });
    let error = verify(&changed).unwrap_err();
    assert!(
        error.contains("leaves different borrowed memory"),
        "{error}"
    );

    let release = program
        .functions
        .iter()
        .position(|function| function.name == "release")
        .unwrap();
    let entry = &linked.ranges[&program.executable_entry().unwrap()];
    let call = linked.calls[&program.executable_entry().unwrap()]
        .iter()
        .rev()
        .find(|call| call.function == release)
        .unwrap();
    let before_release = entry.start + call.offset - 4;
    // Skip the direct release call, leaving its static BL and validated
    // adapter intact. Dynamic checking must still require the release.
    let skipped = resign(&bytes, |text| {
        replace_word(text, before_release, 0x1400_0002)
    });
    let error = verify(&skipped).unwrap_err();
    assert!(error.contains("skips an approved call"), "{error}");
}

#[test]
fn checks_wide_nested_storage_calls_and_cleanup() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write("nested-heap/package.truss", r#"package "nested-heap" {}"#);
    fixture.write(
        "nested-heap/main.truss",
        r#"
record Bag { first: Storage<UInt8>, second: Storage<UInt8>, third: Storage<UInt8> }

function roundtrip(value: UInt8, mode: UInt8, bag: Bag) -> Result<Bag, Bag> {
    let first = bag.first
    let second = bag.second
    let mutable third = bag.third
    if third.len > 0 { third[0] = value }
    let returned = Bag { first: first, second: second, third: third }
    if mode == 19 { Success(returned) } else { Error(returned) }
}

function make_bag() -> Result<Bag, AllocationError> effects { host_io } {
    let mutable first = try allocate<UInt8>(2)
    if initialize_next(first, 11) == false { release_storage(first); return Error(SizeOverflow) }
    let mutable second = match allocate<UInt8>(3) {
        Success(owner) => owner,
        Error(error) => { release_storage(first); return Error(error) },
    }
    if initialize_next(second, 17) == false {
        release_storage(first); release_storage(second); return Error(SizeOverflow)
    }
    let mutable third = match allocate<UInt8>(4) {
        Success(owner) => owner,
        Error(error) => { release_storage(first); release_storage(second); return Error(error) },
    }
    if initialize_next(third, 23) == false {
        release_storage(first); release_storage(second); release_storage(third); return Error(SizeOverflow)
    }
    Success(Bag { first: first, second: second, third: third })
}

function finish(returned: Bag) -> UInt8 effects { host_io } {
    let final_first = returned.first
    let final_second = returned.second
    let final_third = returned.third
    let correct = final_first[0] == 11 and final_second[0] == 17 and final_third[0] == 73
    release_storage(final_first)
    release_storage(final_second)
    release_storage(final_third)
    if correct { 0 } else { 4 }
}

function main() -> UInt8 effects { host_io } {
    let initial = match make_bag() { Success(owner) => owner, Error(_) => { return 0 }, }
    let success = match roundtrip(41, 19, initial) { Success(owner) => owner, Error(owner) => owner, }
    let returned = match roundtrip(73, 0, success) { Success(owner) => owner, Error(owner) => owner, }
    finish(returned)
}
"#,
    );
    let package = fixture.package("nested-heap");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "nested-heap");
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = verify(&bytes).unwrap();
    for scenario in [
        "all allocations succeed, 3 mapped, 3 released, exit 0",
        "allocation request 1 fails, 0 mapped, 0 released, exit 0",
        "allocation request 2 fails, 1 mapped, 1 released, exit 0",
        "allocation request 3 fails, 2 mapped, 2 released, exit 0",
    ] {
        assert!(report.contains(scenario), "{report}");
    }
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let roundtrip = program
        .functions
        .iter()
        .position(|function| function.name == "roundtrip")
        .unwrap();
    let call = linked.calls[&program.executable_entry().unwrap()]
        .iter()
        .find(|call| call.function == roundtrip)
        .unwrap();
    let outgoing = linked.ranges[&program.executable_entry().unwrap()].start + call.offset - 24;
    let changed_argument = resign(&bytes, |text| {
        assert_eq!(word_at(text, outgoing), 0xf900_03e9); // STR X9, [SP]
        replace_word(text, outgoing, 0xf900_03ff); // STR XZR, [SP]
    });
    assert!(
        verify(&changed_argument)
            .unwrap_err()
            .contains("region identity")
    );

    let slot = linked.ranges[&roundtrip]
        .clone()
        .step_by(4)
        .find(|&at| word_at(scoped.image.text, at) == 0xf900_1d09) // STR X9, [X8, #56]
        .expect("wide result writes the third storage pointer");
    let changed_result = resign(&bytes, |text| {
        replace_word(text, slot, 0xf900_1d1f); // STR XZR, [X8, #56]
    });
    assert!(
        verify(&changed_result)
            .unwrap_err()
            .contains("region identity")
    );
}

#[test]
fn checks_initialized_record_transfer_and_wrapping_hash() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write(
        "heap-transfer/package.truss",
        r#"package "heap-transfer" {}"#,
    );
    fixture.write(
        "heap-transfer/main.truss",
        r#"
record Row { key: UInt64, value: UInt64 }

function bucket(byte: UInt8, count: UInt64) -> UInt64 {
    let hash = wrapping_multiply(bitwise_xor(14695981039346656037, UInt64(byte)), 1099511628211)
    hash modulo count
}

function exercise(source: Storage<Row>, destination: Storage<Row>) -> UInt8 effects { host_io } {
    let mutable input = source
    let mutable output = destination
    defer release_storage(input)
    defer release_storage(output)
    let mutable index: UInt64 = 0
    while index < 3 {
        if initialize_next(input, Row { key: index + 10, value: index + 20 }) == false { return 1 }
        index = index + 1
    }
    if initialize_next(output, Row { key: 7, value: 8 }) == false { return 2 }
    if transfer_initialized(input, output) { return 3 }
    if input.len != 3 or output.len != 1 { return 4 }
    let last = match pop_initialized(input) { Some(row) => row, None => { return 5 }, }
    if last.key != 12 or last.value != 22 { return 6 }
    if transfer_initialized(input, output) == false { return 7 }
    if input.len != 0 or input.capacity != 3 or output.len != 3 or output.capacity != 3 { return 8 }
    let prefix = output[0]
    let first = output[1]
    let second = output[2]
    if prefix.key != 7 or prefix.value != 8 or first.key != 10 or first.value != 20
        or second.key != 11 or second.value != 21 { return 9 }
    if bucket(120, 257) != 121 { return 10 }
    0
}

function main() -> UInt8 effects { host_io } {
    let source = match allocate<Row>(3) { Success(owner) => owner, Error(_) => { return 0 }, }
    let destination = match allocate<Row>(3) {
        Success(owner) => owner,
        Error(_) => { release_storage(source); return 0 },
    }
    exercise(source, destination)
}
"#,
    );
    let approved = fixture.package("heap-transfer");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "heap-transfer");
    let verify = |image: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            image,
            &program,
            approved.lock_id,
            approved.source_id,
        )
    };
    let report = verify(&bytes).unwrap();
    for scenario in [
        "all allocations succeed, 2 mapped, 2 released, exit 0",
        "allocation request 1 fails, 0 mapped, 0 released, exit 0",
        "allocation request 2 fails, 1 mapped, 1 released, exit 0",
    ] {
        assert!(report.contains(scenario), "{report}");
    }
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let range = |name| {
        let id = program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap();
        linked.ranges[&id].clone()
    };
    let lanes: Vec<_> = range("exercise")
        .step_by(4)
        .filter(|&at| {
            word_at(scoped.image.text, at) == 0xf940_0048 // LDR X8, [X2]
            && word_at(scoped.image.text, at + 4) == 0xf900_0088 // STR X8, [X4]
        })
        .collect();
    let [_, used] = lanes.as_slice() else {
        panic!("expected copy loops for the declined and successful transfers");
    };
    for (at, instruction) in [
        (*used, 0xf940_1048),     // read out of the initialized prefix
        (*used + 4, 0xf900_009f), // write zero instead of the copied lane
    ] {
        let changed = resign(&bytes, |text| replace_word(text, at, instruction));
        assert!(verify(&changed).unwrap_err().contains("typed heap access"));
    }

    let product = range("bucket")
        .step_by(4)
        .find(|&at| word_at(scoped.image.text, at) & 0xffe0_fc00 == 0x9b00_7c00)
        .expect("wrapping multiplication");
    let changed = resign(&bytes, |text| {
        let register = word_at(text, product) & 31;
        replace_word(text, product, 0xd280_0000 | register); // MOVZ Xd, #0
    });
    assert!(
        verify(&changed)
            .unwrap_err()
            .contains("bucket return or trap differs")
    );
}

#[test]
fn checks_actual_frame_and_ring_memory_and_rejects_resigned_changes() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let frame = fixture.frame();
    let program = frame.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "frame-check");
    let verified = check(&bytes, &frame, &program, "read").unwrap();
    assert!(verified.contains("initialized byte slice"));
    assert!(verified.contains("premises is the caller's responsibility"));
    let range = function_range(&bytes, &frame, &program, "read");
    let image = linked::pure_image(&bytes).unwrap();
    let reads: Vec<_> = range
        .step_by(4)
        .filter(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0x3860_7800)
        .collect();
    let [first, second] = reads[..] else {
        panic!("expected the frame parser's two byte loads");
    };

    let wrong_byte = resign(&bytes, |text| {
        let load = word_at(text, second);
        replace_word(text, second, load | (31 << 16)); // use XZR as the byte index
    });
    assert!(
        check(&wrong_byte, &frame, &program, "read")
            .unwrap_err()
            .contains("return value")
    );

    let write = resign(&bytes, |text| {
        let load = word_at(text, first);
        replace_word(text, first, (load & !0x0040_001f) | 31); // STRB WZR
    });
    assert!(
        check(&write, &frame, &program, "read")
            .unwrap_err()
            .contains("borrow effects")
    );

    let out_of_bounds = resign(&bytes, |text| {
        // Allow offset two on the successful two-byte-header path.
        assert_eq!(word_at(text, first - 16), 0xd280_000d); // MOVZ X13, #0
        replace_word(text, first - 16, 0xd280_004d); // MOVZ X13, #2
        let branch = word_at(text, first - 8);
        assert_eq!(branch & 15, 3); // LO
        replace_word(text, first - 8, (branch & !15) | 9); // LS
    });
    assert!(
        check(&out_of_bounds, &frame, &program, "read")
            .unwrap_err()
            .contains("slice extent")
    );

    let queue = fixture.queue();
    let program = queue.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "queue");
    let verified = check(&bytes, &queue, &program, "push").unwrap();
    assert!(verified.contains("exclusive mutable borrow"));
    assert!(
        check(&bytes, &queue, &program, "compare")
            .unwrap_err()
            .contains("outside the linked call graph")
    );
    let range = function_range(&bytes, &queue, &program, "push");
    let image = linked::pure_image(&bytes).unwrap();
    let byte_store = range
        .clone()
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0x3820_7800)
        .unwrap();
    let field_store = range
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0xf900_0040)
        .unwrap();

    let wrong_slot = resign(&bytes, |text| {
        let store = word_at(text, byte_store);
        replace_word(text, byte_store, store | (31 << 16));
    });
    assert!(
        check(&wrong_slot, &queue, &program, "push")
            .unwrap_err()
            .contains("final memory")
    );

    let wrong_width = resign(&bytes, |text| {
        replace_word(text, byte_store, 0xf900_0040); // STR X0, [X2]
    });
    assert!(
        check(&wrong_width, &queue, &program, "push")
            .unwrap_err()
            .contains("access width")
    );

    let wrong_length = resign(&bytes, |text| {
        replace_word(text, field_store, 0xf900_005f); // STR XZR, [X2]
    });
    assert!(
        check(&wrong_length, &queue, &program, "push")
            .unwrap_err()
            .contains("final memory")
    );
}

fn closed_check(bytes: &[u8], loaded: &Loaded, program: &Program) -> Result<String, String> {
    artifact::verify_program_bytes(bytes, program, loaded.lock_id, loaded.source_id)
        .map(|artifact| artifact.report)
}

#[test]
fn closes_frame_and_queue_borrow_premises_over_actual_caller_code() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();

    let frame = fixture.frame();
    let program = frame.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "frame-check");
    let report = closed_check(&bytes, &frame, &program).unwrap();
    assert!(report.contains("linked borrowed calls"));
    assert!(report.contains("function payload_fits"));
    let entry = function_range(&bytes, &frame, &program, "main");
    let image = linked::pure_image(&bytes).unwrap();
    let first_byte = entry
        .clone()
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0xd280_0000)
        .unwrap();
    let length = entry
        .clone()
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0xd280_00a0)
        .unwrap();
    let call = entry
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xfc00_0000 == 0x9400_0000)
        .unwrap();

    let changed = resign(&bytes, |text| replace_word(text, first_byte, 0xd280_0020));
    assert!(
        closed_check(&changed, &frame, &program)
            .unwrap_err()
            .contains("borrowed bytes")
    );
    let changed = resign(&bytes, |text| replace_word(text, length, 0xd280_0080));
    assert!(
        closed_check(&changed, &frame, &program)
            .unwrap_err()
            .contains("slice length")
    );
    let changed = resign(&bytes, |text| {
        assert_eq!(word_at(text, call - 8), 0xf85f_03a0); // LDUR X0, [X29, #-16]
        assert_eq!(word_at(text, call - 4), 0xf85e_83a1); // LDUR X1, [X29, #-24]
        replace_word(text, call - 8, 0xf85e_83a0); // Load the length as the pointer.
    });
    assert!(
        closed_check(&changed, &frame, &program)
            .unwrap_err()
            .contains("not a pointer")
    );

    let queue = fixture.queue();
    let program = queue.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "queue");
    let report = closed_check(&bytes, &queue, &program).unwrap();
    assert!(report.contains("function pop"));
    let push = function_range(&bytes, &queue, &program, "push");
    let image = linked::pure_image(&bytes).unwrap();
    let store = push
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0x3820_7800)
        .unwrap();
    let changed = resign(&bytes, |text| {
        let word = word_at(text, store);
        replace_word(text, store, (word & !31) | 31);
    });
    assert!(
        closed_check(&changed, &queue, &program)
            .unwrap_err()
            .contains("different borrowed memory")
    );
}

#[test]
fn rejects_a_native_alias_between_distinct_equal_queues() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.queue();
    fixture.write(
        "queue/main.truss",
        r#"
function main() -> UInt8 imports Q = ByteQueue {
    let mutable first = Q.empty()
    let mutable second = Q.empty()
    let a: UInt8 = match Q.pop(&mutable first) { None => 0, Some(byte) => byte, }
    let b: UInt8 = match Q.pop(&mutable second) { None => 0, Some(byte) => byte, }
    if a == 1 {
        match Q.push(&mutable second, 42) { Success(_) => (), Error(_) => { return 2 }, };
    }
    if a == 0 and b == 0 { 0 } else { 1 }
}"#,
    );
    let queue = fixture.package("queue");
    let program = queue.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "queue");
    let report = closed_check(&bytes, &queue, &program).unwrap();
    assert!(!function_range(&bytes, &queue, &program, "push").is_empty());
    assert!(!report.contains("function push at"));
    let entry = function_range(&bytes, &queue, &program, "main");
    let pop = function_range(&bytes, &queue, &program, "pop");
    let image = linked::pure_image(&bytes).unwrap();
    let calls: Vec<_> = entry
        .step_by(4)
        .filter(|&at| {
            let word = word_at(image.text, at);
            let displacement = (((word << 6) as i32) >> 6) as isize * 4;
            word & 0xfc00_0000 == 0x9400_0000
                && at.checked_add_signed(displacement) == Some(pop.start)
        })
        .collect();
    let [first, second] = calls[..] else {
        panic!("expected two linked pop calls");
    };
    let changed = resign(&bytes, |text| {
        let first_offset = word_at(text, first - 12);
        let second_offset = word_at(text, second - 12);
        assert_eq!(first_offset & 0xffc0_03ff, 0xd100_03aa); // SUB X10, X29, #offset
        assert_eq!(second_offset & 0xffc0_03ff, 0xd100_03aa);
        assert_ne!(first_offset, second_offset);
        replace_word(text, second - 12, first_offset);
    });
    assert!(
        closed_check(&changed, &queue, &program)
            .unwrap_err()
            .contains("aliases a different live source allocation")
    );
}

#[test]
fn verifies_the_frame_caller_and_a_runtime_selected_slice() {
    const REQUIRES_PREMISE: &str = "premise selected function's declared requires clauses hold";
    const STACK_PREMISE: &str =
        "enough aligned writable stack for this function and its nested calls";

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();

    let frame = fixture.frame();
    let program = frame.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "frame-check");
    let report = check(&bytes, &frame, &program, "payload_fits").unwrap();
    assert!(report.contains("verified linked ARM64 body of payload_fits"));
    assert!(report.contains(STACK_PREMISE));
    assert!(!report.lines().any(|line| line == REQUIRES_PREMISE));

    let window = r#"
function window_payload_fits(bytes: &Slice<UInt8>, start: UnsignedWord, end: UnsignedWord)
    -> Bool effects { read(bytes) }
{
    if start > end or end > bytes.len { return false }
    payload_fits(&bytes[start..end])
}

function payload_fits_with_header(bytes: &Slice<UInt8>) -> Bool effects { read(bytes) }
    requires bytes.len >= 2
{
    payload_fits(bytes)
}
"#;
    let source = include_str!("../../programs/frame-check/main.truss");
    let main = "function main() -> UInt8 {";
    let source = source.replace(main, &format!("{window}\n{main}")).replace(
        "payload_fits(&frame)",
        "window_payload_fits(&frame, 0, 5) and payload_fits_with_header(&frame)",
    );
    fixture.write("frame-check/main.truss", &source);
    let frame = fixture.package("frame-check");
    let program = frame.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "frame-check");
    let report = check(&bytes, &frame, &program, "window_payload_fits").unwrap();
    assert!(report.contains("verified linked ARM64 body of window_payload_fits"));
    let report = check(&bytes, &frame, &program, "payload_fits_with_header").unwrap();
    assert!(report.contains(STACK_PREMISE));
    assert!(report.lines().any(|line| line == REQUIRES_PREMISE));

    let range = function_range(&bytes, &frame, &program, "window_payload_fits");
    let image = linked::pure_image(&bytes).unwrap();
    let mut additions = range
        .step_by(4)
        .filter(|&at| word_at(image.text, at) == 0x8b03_0042); // ADD X2, X2, X3
    let advance = additions
        .next()
        .expect("expected the slice pointer adjustment");
    assert!(additions.next().is_none());
    let changed = resign(&bytes, |text| {
        replace_word(text, advance, 0x8b1f_0042); // ADD X2, X2, XZR
    });
    assert!(
        check(&changed, &frame, &program, "window_payload_fits")
            .unwrap_err()
            .contains("slice call arguments")
    );
}

#[test]
fn verifies_runtime_arena_reservations_in_the_linked_image() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    fixture.write(
        "bounded-arena/package.truss",
        include_str!("../tests/fixtures/bounded-arena/package.truss"),
    );
    fixture.write(
        "bounded-arena/arena.truss",
        include_str!("../tests/fixtures/bounded-arena/arena.truss"),
    );
    fixture.write(
        "bounded-arena/main.truss",
        include_str!("../tests/fixtures/bounded-arena/main.truss"),
    );
    let arena = fixture.package("bounded-arena");
    let program = arena.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "bounded-arena");

    let report = closed_check(&bytes, &arena, &program).unwrap();
    assert!(report.contains("verified main and its linked borrowed calls"));
    assert!(report.contains("function arena_fill_pair"));
    let name = "arena_reserve_pair";
    let report = check(&bytes, &arena, &program, name).unwrap();
    assert!(report.contains("verified linked ARM64 body of arena_reserve_pair"));
    assert!(report.contains("exclusive mutable borrow of a live initialized byte slice"));
    assert!(report.contains("declared requires clauses hold"));

    let image = linked::pure_image(&bytes).unwrap();
    let fill = function_range(&bytes, &arena, &program, "arena_fill_pair");
    let store = fill
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0x3820_7800)
        .expect("expected the first linked byte store");
    let changed = resign(&bytes, |text| {
        replace_word(text, store, word_at(text, store) | 31)
    });
    let error = check(&changed, &arena, &program, name).unwrap_err();
    assert!(
        error.contains("native final slice memory differs"),
        "{error}"
    );

    let changed = resign(&bytes, |text| {
        let word = word_at(text, store);
        assert_eq!(word & !31, 0x3823_7840); // STRB Wt, [X2, X3]
        replace_word(text, store, (word & !(31 << 16)) | (1 << 16)); // Use the extent as the index.
    });
    let error = check(&changed, &arena, &program, name).unwrap_err();
    assert!(error.contains("slice extent"), "{error}");

    let reserve = function_range(&bytes, &arena, &program, name);
    let second_base = reserve
        .step_by(4)
        .filter(|&at| word_at(image.text, at) == 0x8b03_0042) // ADD X2, X2, X3
        .nth(1)
        .expect("expected to compute a pointer for each view");
    let changed = resign(&bytes, |text| {
        replace_word(text, second_base, 0x8b1f_0042); // ADD X2, X2, XZR
    });
    let error = check(&changed, &arena, &program, name).unwrap_err();
    assert!(
        error.contains("overlapping") || error.contains("slice call arguments"),
        "{error}"
    );
}

#[test]
fn verifies_linked_copy_through_disjoint_windows() {
    let fixture = Fixture::new();
    fixture.write("copy-frame/package.truss", r#"package "copy-frame" {}"#);
    fixture.write(
        "copy-frame/main.truss",
        r#"
function copy_prefix(source: &Slice<UInt8>, destination: &mutable Slice<UInt8>, used: UnsignedWord)
    -> () effects { read(source), write(destination) }
    requires used <= source.len and used <= destination.len
    terminates
{
    let mutable i: UnsignedWord = 0
    while i < used
        invariant i <= used
        decreases used - i
    {
        destination[i] = source[i]
        i = i + 1
    }
}

function copy_into_tail(storage: &mutable Slice<UInt8>, used: UnsignedWord) -> Bool
    effects { read(storage), write(storage) }
    ensures result or unchanged(storage)
    terminates
{
    if storage.len < 24 or used > 8 { return false }
    copy_prefix(&storage[0..8], &mutable storage[8..24], used)
    true
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 24] = [0; 24]
    bytes[0] = 11
    bytes[1] = 23
    if copy_into_tail(&mutable bytes, 2) and bytes[8] == 11 and bytes[9] == 23
        and bytes[10] == 0 { 0 } else { 1 }
}
"#,
    );
    let compiler = fixture.stage_one();
    let package = fixture.package("copy-frame");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "copy-frame");

    let report = closed_check(&bytes, &package, &program).unwrap();
    assert!(report.contains("function copy_into_tail"));
    assert!(report.contains("function copy_prefix"));
    let name = "copy_into_tail";
    let report = check(&bytes, &package, &program, name).unwrap();
    assert!(report.contains("verified linked ARM64 body of copy_into_tail"));
    assert!(report.contains("frame write occurrence matches the typed execution"));

    let image = linked::pure_image(&bytes).unwrap();
    let copy = function_range(&bytes, &package, &program, "copy_prefix");
    let conditions: Vec<_> = copy
        .clone()
        .step_by(4)
        .filter(|&at| word_at(image.text, at) == 0xeb0e_01ff) // CMP X15, X14
        .map(|at| at + 4)
        .collect();
    let [entry, backedge] = conditions[..] else {
        panic!("expected the entry and backedge copy loop conditions");
    };
    let entry_word = word_at(image.text, entry);
    let backedge_word = word_at(image.text, backedge);
    assert_eq!(entry_word & 0xff00_001f, 0x5400_0002); // B.HS
    assert_eq!(backedge_word & 0xff00_001f, 0x5400_0003); // B.LO
    let extra_iteration = resign(&bytes, |text| {
        replace_word(text, entry, (entry_word & !15) | 8); // B.HI
        replace_word(text, backedge, (backedge_word & !15) | 9); // B.LS
    });
    let error = check(&extra_iteration, &package, &program, name).unwrap_err();
    assert!(error.contains("typed frame guarantee"), "{error}");

    let store = copy
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0x382f_7983) // STRB W3, [X12, X15]
        .expect("expected the copy loop byte store");
    let outside_destination = resign(&bytes, |text| {
        replace_word(text, store, 0x382d_7983); // Use X13, the destination length, as the index.
    });
    let error = check(&outside_destination, &package, &program, name).unwrap_err();
    assert!(error.contains("slice extent"), "{error}");
}

#[test]
fn checks_resigned_channel_copy_and_publication_mutations() {
    let fixture = Fixture::new();
    fixture.write(
        "channel-windows/package.truss",
        r#"package "channel-windows" {}"#,
    );
    fixture.write(
        "channel-windows/main.truss",
        r#"
record Pair { left: UInt64, right: UInt64 }

function offer(sender: Sender<Pair>) -> Bool {
    let sent = try_send(sender, Pair { left: 42, right: 73 })
    close_sender(sender)
    match sent { Sent => true, SendFull(_) => false, SendClosed(_) => false }
}

function reclaim(receiver: Receiver<Pair>) -> () effects { host_io } {
    match try_close_receiver(receiver) {
        ReceiverClosed => {},
        ReceiverBusy(retained) => reclaim(retained),
    }
}

function take(receiver: Receiver<Pair>) -> Bool effects { host_io } {
    let matches = match try_receive(receiver) {
        Received(value) => value.left == 42 and value.right == 73,
        Empty => false,
        Closed => false,
    }
    request_receiver_close(receiver)
    reclaim(receiver)
    matches
}

function main() -> UInt8 effects { host_io } {
    let pair = match channel<Pair>(1) {
        Success(value) => value,
        Error(_) => { return 1 },
    }
    let sent = offer(pair.sender)
    let received = take(pair.receiver)
    if sent and received { 0 } else { 2 }
}
"#,
    );
    let compiler = fixture.stage_one();
    let package = fixture.package("channel-windows");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let image = fixture.build_image(&compiler, "channel-windows");
    assert!(Command::new(&image).status().unwrap().success());
    let bytes = fs::read(&image).unwrap();
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_bytes(bytes, &program, package.lock_id, package.source_id)
    };
    let report = verify(&bytes).unwrap();
    for expected in [
        "verified 4 linked channel operation windows",
        "scope exact typed slot copies",
        "channel site offer",
        "channel site take",
        "expose the final tail after acquiring sender close",
    ] {
        assert!(report.contains(expected), "{report}");
    }
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let functions =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let instruction = |name, opcode| {
        let function = program
            .functions
            .iter()
            .position(|item| item.name == name)
            .unwrap();
        functions.ranges[&function]
            .clone()
            .step_by(4)
            .find(|&at| word_at(scoped.image.text, at) == opcode)
            .unwrap_or_else(|| panic!("missing opcode {opcode:#x} in {name}"))
    };
    let acquire_request = instruction("offer", 0xc8df_fdad); // LDAR X13, [X13]
    let acquire_head = instruction("offer", 0xc8df_fd2d); // LDAR X13, [X9]
    let store = instruction("offer", 0xf900_0568); // STR X8, [X11, #8]
    let publish_tail = instruction("offer", 0xc89f_fd0c); // STLR X12, [X8]
    let acquire_close = instruction("take", 0xc8df_fdce); // LDAR X14, [X14]
    let load = instruction("take", 0xf940_0561); // LDR X1, [X11, #8]
    let publish_head = instruction("take", 0xc89f_fd2c); // STLR X12, [X9]
    let sender_flag = instruction("offer", 0x9100_4128); // ADD X8, X9, #16
    let receiver_flag = instruction("take", 0x9100_6128); // ADD X8, X9, #24

    let rejected = |image: &[u8], reason: &str| {
        // Regeneration of the Mach-O signature is separate from the check.
        assert!(artifact::read_scoped_image(image, package.lock_id, package.source_id).is_ok());
        let error = verify(image).unwrap_err();
        assert!(error.contains(reason), "{error}");
    };
    assert_eq!(
        word_at(scoped.image.text, acquire_head + 8) & 0xff00_001f,
        0x5400_0000
    );
    for (offset, replacement, operation) in [
        (acquire_request, 0xf940_01ad, "try_send"), // LDR replaces LDAR.
        (
            acquire_head + 8,
            word_at(scoped.image.text, acquire_head + 8) ^ 1,
            "try_send",
        ),
        (store, 0xf900_0968, "try_send"), // Store one word past the slot.
        (load, 0xf940_0161, "try_receive"), // Duplicate the first word.
        (publish_tail, 0xf900_010c, "try_send"), // STR replaces STLR.
        (sender_flag, 0x9100_6128, "close_sender"),
        (receiver_flag, 0x9100_4128, "request_receiver_close"),
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, replacement));
        rejected(&changed, &format!("linked inline {operation} differs"));
    }
    let early_tail = resign(&bytes, |text| {
        assert_eq!(publish_tail, store + 8);
        text[store - 4..publish_tail + 4].rotate_left(8);
    });
    rejected(&early_tail, "linked inline try_send differs");

    let early_head = resign(&bytes, |text| {
        assert_eq!(publish_head, load + 4);
        text[load..publish_head + 4].rotate_left(4);
    });
    rejected(&early_head, "linked inline try_receive differs");

    let late_close = resign(&bytes, |text| {
        assert_eq!(word_at(text, acquire_close + 8), 0xc8df_fdad);
        text[acquire_close - 4..acquire_close + 12].rotate_left(8);
    });
    rejected(&late_close, "linked inline try_receive differs");

    let skip_entry = resign(&bytes, |text| {
        let preceding = acquire_request - 16;
        let branch = 0x1400_0000 | ((publish_tail - preceding) / 4) as u32;
        replace_word(text, preceding, branch);
    });
    rejected(
        &skip_entry,
        "branch enters the middle of a verified adapter",
    );

    let unbound = resign(&bytes, |text| {
        replace_word(text, acquire_request - 16, 0xc8df_fc00)
    });
    rejected(&unbound, "unbound acquire or release instruction");
}

#[test]
fn checks_linked_mutex_predicate_and_candidate_effects() {
    let fixture = Fixture::new();
    fixture.write(
        "mutex-callbacks/package.truss",
        r#"package "mutex-callbacks" {}"#,
    );
    fixture.write(
        "mutex-callbacks/main.truss",
        include_str!("../tests/fixtures/mutex-transactions.truss"),
    );
    let compiler = fixture.stage_one();
    let package = fixture.package("mutex-callbacks");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "mutex-callbacks");
    let verify = |bytes: &[u8], strict| {
        let check = if strict {
            verify_image::native_host::verify_mutex_bytes
        } else {
            verify_image::native_host::verify_bytes
        };
        check(bytes, &program, package.lock_id, package.source_id)
    };
    assert!(
        verify(&bytes, true)
            .unwrap()
            .contains("verified 4 linked mutex callbacks")
    );
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let instruction = |name, opcode| {
        let function = program
            .functions
            .iter()
            .position(|item| item.name == name)
            .unwrap();
        linked.ranges[&function]
            .clone()
            .step_by(4)
            .find(|&at| word_at(scoped.image.text, at) == opcode)
            .unwrap_or_else(|| panic!("missing opcode {opcode:#x} in {name}"))
    };
    for (name, original, replacement, reason) in [
        (
            "ordered",
            0x9a9f_87e0,
            0xd280_0020,
            "linked mutex predicate ordered",
        ),
        (
            "ordered",
            0xf940_0040,
            0xf900_005f,
            "linked mutex predicate ordered",
        ),
        (
            "valid",
            0xf900_0040,
            0xf900_0440,
            "linked mutex update valid",
        ),
        (
            "valid",
            0xd280_00a0,
            0xd280_00c0,
            "linked mutex update valid",
        ),
    ] {
        let at = instruction(name, original);
        let changed = resign(&bytes, |text| replace_word(text, at, replacement));
        assert!(verify(&changed, false).is_ok(), "{name} at {at:#x}");
        let error = verify(&changed, true).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
}

const BYTE_COUNT_ROUTINE: &str = r#"
function count_equal(input: &Slice<UInt8>, marker: UInt8) -> UInt64 effects { read(input) } {
    let mutable i: UInt64 = 0
    let mutable matches: UInt64 = 0
    while i < input.len {
        if input[i] == marker { matches = matches + 1 }
        i = i + 1
    }
    matches
}
"#;

#[test]
fn checks_vector_byte_counts_and_the_exact_scalar_tail() {
    let fixture = Fixture::new();
    fixture.write("vector-scan/package.truss", "package \"vector-scan\" {}");
    let input: Vec<_> = (0..80)
        .map(|index| match index % 11 {
            1 | 3 | 8 => 255,
            2 | 5 | 6 => 0,
            _ => 7,
        })
        .collect();
    let contents = input
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut cases = [
        (0, 0),
        (1, 1),
        (2, 15),
        (0, 16),
        (0, 17),
        (2, 31),
        (1, 32),
        (1, 33),
        (0, 47),
        (0, 48),
        (1, 63),
        (1, 64),
        (15, 65),
    ]
    .to_vec();
    cases.extend((0..16).map(|start| (start, 65)));
    let checks = cases
        .into_iter()
        .enumerate()
        .map(|(index, (start, len))| {
            let marker = index % 3;
            let end = start + len;
            let expected = input[start..end].iter().filter(|&&byte| byte == input[marker]).count();
            format!("if count_equal(&values[{start}..{end}], values[{marker}]) != {expected} {{ return 1 }}")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let source = format!(
        "{BYTE_COUNT_ROUTINE}
        function full_group() -> Bool {{
            let all: [UInt8; 129] = [255; 129]
            count_equal(&all, 255) == 129 and count_equal(&all, 7) == 0
        }}
        function check_cases(values: &Slice<UInt8>) -> UInt8 effects {{ read(values) }} {{
            {checks}
            0
        }}
        function main() -> UInt8 {{
            let values: [UInt8; 80] = [{contents}]
            let original: [UInt8; 80] = [{contents}]
            if check_cases(&values) != 0 {{ return 1 }}
            if full_group() == false {{ return 3 }}
            let mutable i: UInt64 = 0
            while i < 80 {{
                if values[i] != original[i] {{ return 2 }}
                i = i + 1
            }}
            0
        }}"
    );
    fixture.write("vector-scan/main.truss", &source);
    let approved = fixture.package("vector-scan");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "vector-scan");
    closed_check(&bytes, &approved, &program).unwrap();

    let range = function_range(&bytes, &approved, &program, "count_equal");
    let image = linked::pure_image(&bytes).unwrap();
    let wide_load = range
        .clone()
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0x4c40_2000)
        .expect("contiguous four-vector load");
    let wide_guard = wide_load - 16;
    let wide_latch = wide_load + 56;
    assert_eq!(word_at(image.text, wide_guard) & 0xff00_001f, 0x5400_0003);
    assert_eq!(word_at(image.text, wide_latch) & 0xff00_001f, 0x5400_0009);
    let load = range
        .step_by(4)
        .find(|&at| word_at(image.text, at) & !0x001f_03e0 == 0x3ce0_6800)
        .expect("indexed 16-byte load");
    let guard = load - 12;
    let duplicate = load - 4;
    let latch = load + 32;
    let guard_word = word_at(image.text, guard);
    let latch_word = word_at(image.text, latch);
    assert_eq!(guard_word & 0xff00_001f, 0x5400_0003); // B.LO to the scalar tail.
    assert_eq!(latch_word & 0xff00_001f, 0x5400_0009); // B.LS back to the SIMD bundle.
    assert_eq!(word_at(image.text, load + 4), 0x6e21_8c00); // CMEQ.16B
    for (offset, word) in [
        (wide_guard - 4, word_at(image.text, wide_guard - 4) - 1024), // Admit a group at 63.
        (wide_guard, 0x5400_0083),                                    // Enter the group at LD1.
        (wide_load, 0x4c40_2100), // Load through a different address register.
        (wide_load - 8, word_at(image.text, wide_load - 8) | 0x3e0), // Broadcast zero.
        (wide_load + 24, 0x4e22_8442), // Count the third vector twice.
        (wide_load + 40, 0x0e03_3c00), // Extract a different byte after reduction.
        (wide_latch, (word_at(image.text, wide_latch) & !15) | 2),
        (guard, guard_word ^ 1), // Admit a vector read on an empty slice.
        (guard, 0x5400_0063),    // Branch into the vector bundle's indexed load.
        (duplicate, word_at(image.text, duplicate) | 0x3e0), // Match zero.
        (load + 4, 0x6e22_8c00), // Use an untracked SIMD register.
        (latch, (latch_word & !15) | 2), // Repeat on the high side of the bound.
    ] {
        let changed = resign(&bytes, |text| replace_word(text, offset, word));
        assert!(
            closed_check(&changed, &approved, &program).is_err(),
            "mutation at {offset:#x}"
        );
    }
}

#[test]
fn checks_vector_byte_counts_preserve_typed_heap_reads_and_short_scopes() {
    let fixture = Fixture::new();
    fixture.write("vector-heap/package.truss", "package \"vector-heap\" {}");
    let short = BYTE_COUNT_ROUTINE
        .replace("count_equal", "count_short")
        .replace(
            "effects { read(input) } {",
            "effects { read(input) } requires input.len <= 3 {",
        );
    let source = format!(
        "{BYTE_COUNT_ROUTINE}{short}
function main() -> UInt8 effects {{ host_io }} {{
    let mutable storage = match allocate<UInt8>(130) {{
        Success(storage) => storage,
        Error(_) => {{ return 0 }},
    }}
    defer release_storage(storage)
    let mutable i: UInt64 = 0
    while i < 130 {{
        let seed: UInt8 = if i modulo 16 == 0 or i == 129 {{ 7 }} else {{ 0 }}
        if initialize_next(storage, seed) == false {{ return 1 }}
        i = i + 1
    }}
    let result = count_equal(&storage[1..34], storage[0])
    if result == 2 and count_equal(&storage[1..130], storage[0]) == 9
        and storage[0] == 7 and storage[129] == 7
        and count_short(&storage[15..18], storage[0]) == 1 {{ 0 }} else {{ 1 }}
}}"
    );
    fixture.write("vector-heap/main.truss", &source);
    let package = fixture.package("vector-heap");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "vector-heap");
    let verify = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = verify(&bytes).unwrap();
    for scenario in [
        "all allocations succeed, 1 mapped, 1 released, exit 0",
        "allocation request 1 fails, 0 mapped, 0 released, exit 0",
    ] {
        assert!(report.contains(scenario), "{report}");
    }
    check(&bytes, &package, &program, "count_short").unwrap();
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let count = program
        .functions
        .iter()
        .position(|f| f.name == "count_equal")
        .unwrap();
    let wide_address = linked.ranges[&count]
        .clone()
        .step_by(4)
        .find(|&at| word_at(scoped.image.text, at) == 0x4c40_2000)
        .expect("four-vector load")
        - 4;
    let duplicate_reads = resign(&bytes, |text| {
        replace_word(text, wide_address, word_at(text, wide_address) | (31 << 16));
    });
    assert!(verify(&duplicate_reads).is_err());
    let load = linked.ranges[&count]
        .clone()
        .step_by(4)
        .find(|&at| word_at(scoped.image.text, at) & !0x001f_03e0 == 0x3ce0_6800)
        .expect("indexed 16-byte load");
    let duplicate_reads = resign(&bytes, |text| {
        replace_word(text, load, word_at(text, load) | (31 << 16)); // Always load group zero.
    });
    let error = verify(&duplicate_reads).unwrap_err();
    assert!(error.contains("typed heap access"), "{error}");
}

#[test]
fn checks_promoted_frame_words_and_callee_saved_registers() {
    let fixture = Fixture::new();
    fixture.write(
        "frame-registers/package.truss",
        "package \"frame-registers\" {}",
    );
    let source = r#"
function guarded_increment(value: UInt64) -> UInt64 { value + 1 }
function adjust(value: UInt64) -> UInt64 {
    let mutable i: UInt64 = 0
    let mutable total = value
    while i < 2 {
        total = guarded_increment(total)
        i = i + 1
    }
    total
}
function fold(values: &Slice<UInt64>) -> UInt64 effects { read(values) } {
    let mutable i: UInt64 = 0
    let mutable total: UInt64 = 0
    while i < values.len {
        total = wrapping_add(total, adjust(values[i]))
        i = i + 1
    }
    total
}
function first(values: &Slice<UInt64>) -> UInt64 effects { read(values) } { values[0] }
function addressed(value: UInt64) -> UInt64 {
    let values: [UInt64; 1] = [value]
    let mutable i: UInt64 = 0
    let mutable total: UInt64 = 0
    while i < 2 {
        total = wrapping_add(total, first(&values))
        i = i + 1
    }
    total
}
function main() -> UInt8 {
    let values: [UInt64; 2] = [7, 16]
    if fold(&values) == 27 and addressed(19) == 38 { 0 } else { 1 }
}
"#;
    let compiler = fixture.stage_one();
    fixture.write("frame-registers/main.truss", source);
    let package = fixture.package("frame-registers");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&compiler, "frame-registers");
    closed_check(&bytes, &package, &program).unwrap();

    let image = linked::pure_image(&bytes).unwrap();
    let instruction = |name, expected| {
        function_range(&bytes, &package, &program, name)
            .step_by(4)
            .find(|&at| word_at(image.text, at) == expected)
    };
    for function in ["adjust", "fold"] {
        let save = instruction(function, 0xa9bf_53f3).expect("STP X19, X20, [SP, #-16]!");
        let restore = instruction(function, 0xa8c1_53f3).expect("LDP X19, X20, [SP], #16");
        for (offset, word) in [(save, 0xa9bf_4ff4), (restore, 0xa8c1_4ff4)] {
            let altered = resign(&bytes, |text| replace_word(text, offset, word));
            let error = closed_check(&altered, &package, &program).unwrap_err();
            assert!(error.contains("callee-saved registers"), "{error}");
        }
    }
    assert!(instruction("addressed", 0xf81f_0ff3).is_none());
    assert!(instruction("addressed", 0xa9bf_53f3).is_none());
    let argument = instruction("adjust", 0xaa14_03e0).expect("MOV X0, X20");
    let altered = resign(&bytes, |text| replace_word(text, argument, 0xaa1f_03e0));
    let error = closed_check(&altered, &package, &program).unwrap_err();
    assert!(
        error.contains("guarded_increment passes different argument words"),
        "{error}"
    );

    fixture.write(
        "frame-registers/main.truss",
        &source.replace("[7, 16]", "[18446744073709551615, 16]"),
    );
    let package = fixture.package("frame-registers");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let bytes = fs::read(fixture.build_image(&compiler, "frame-registers")).unwrap();
    closed_check(&bytes, &package, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let check = function_range(&bytes, &package, &program, "guarded_increment")
        .step_by(4)
        .find(|&at| word_at(image.text, at) == 0x5400_0043) // B.LO over the overflow trap.
        .unwrap();
    let altered = resign(&bytes, |text| replace_word(text, check, 0x1400_0002));
    let error = closed_check(&altered, &package, &program).unwrap_err();
    assert!(error.contains("return or trap differs"), "{error}");
}

#[test]
fn checks_cached_incoming_words_at_framed_slice_guards() {
    let fixture = Fixture::new();
    fixture.write(
        "incoming-cache/package.truss",
        r#"package "incoming-cache" {}"#,
    );
    let source = r#"
function add_byte(left: UInt8, right: UInt8) -> UInt8 { left + right }
function apply(bytes: &mutable Slice<UInt8>, source: UInt64, rounds: UInt64) -> ()
    effects { read(bytes), write(bytes) }
    requires rounds <= 2
{
    let original = bytes[0]
    let bias = original + 1
    let scale = bias + 2
    let mutable i: UInt64 = 0
    while i < rounds {
        let amount = bytes[source] + scale
        bytes[i] = bytes[i] + amount
        i = i + 1
    }
}
function apply_call(bytes: &mutable Slice<UInt8>, source: UInt64, rounds: UInt64) -> ()
    effects { read(bytes), write(bytes) }
    requires rounds <= 2
{
    let original = bytes[0]
    let bias = original + 1
    let scale = bias + 2
    let mutable i: UInt64 = 0
    while i < rounds {
        let amount = add_byte(bytes[source], scale)
        bytes[i] = bytes[i] + amount
        i = i + 1
    }
}
function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(4) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(bytes)
    if initialize_next(bytes, 2) == false { return 2 }
    if initialize_next(bytes, 3) == false { return 2 }
    if initialize_next(bytes, 4) == false { return 2 }
    if initialize_next(bytes, 5) == false { return 2 }
    apply(&mutable bytes, 2, 2)
    apply_call(&mutable bytes, 2, 2)
    if bytes[0] == 29 and bytes[1] == 30 and bytes[2] == 4 and bytes[3] == 5 { 0 } else { 1 }
}
"#;
    fixture.write("incoming-cache/main.truss", source);
    let package = fixture.package("incoming-cache");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "incoming-cache");

    let report = check(&bytes, &package, &program, "apply").unwrap();
    assert!(report.contains("an exclusive mutable borrow"));
    check(&bytes, &package, &program, "apply_call").unwrap();
    let heap = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = heap(&bytes).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));
    assert!(report.contains("checked 22 typed heap element accesses"));

    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let id = |name: &str| {
        program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap()
    };
    let site = |name: &str, word: u32| {
        linked.ranges[&id(name)]
            .clone()
            .step_by(4)
            .find(|&at| word_at(scoped.image.text, at) == word)
    };
    let base = site("apply", 0xaa00_03f0).expect("MOV X16, X0");
    let length = site("apply", 0xaa01_03f1).expect("MOV X17, X1");
    assert!(linked.calls[&id("apply")].is_empty());
    assert!(
        linked.calls[&id("apply_call")]
            .iter()
            .any(|call| call.rotate.is_none())
    );
    assert!(site("apply_call", 0xaa00_03f0).is_none());
    assert!(site("apply_call", 0xaa01_03f1).is_none());
    for argument in 0..=1 {
        let retained = linked.ranges[&id("apply_call")]
            .clone()
            .step_by(4)
            .any(|at| {
                let word = word_at(scoped.image.text, at);
                word & 0xffff_ffe0 == (0xaa00_03e0 | (argument << 16))
                    && (19..=28).contains(&(word & 31))
            });
        assert!(retained, "incoming descriptor word {argument}");
    }

    let source_bound = site("apply", 0xeb11_01bf).expect("CMP X13, X17");
    let destination_bound = site("apply", 0xeb11_027f).expect("CMP X19, X17");
    let store = site("apply", 0x3833_7a0b).expect("STRB W11, [X16, X19]");
    for guard in [source_bound, destination_bound] {
        assert_eq!(word_at(scoped.image.text, guard + 4), 0x5400_0043);
    }
    for (offset, word) in [
        (base, 0xaa01_03f0),                  // Cache the length as an address.
        (length, 0xaa02_03f1),                // Cache the source index as the length.
        (source_bound + 4, 0x1400_0002),      // Skip a source bound.
        (destination_bound + 4, 0x1400_0002), // Skip a destination bound.
        (store, 0x383f_7a0b),                 // Store every result into the first byte.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, offset, word));
        assert!(check(&altered, &package, &program, "apply").is_err());
    }
    let altered = resign(&bytes, |text| replace_word(text, store, 0x383f_7a0b));
    assert!(heap(&altered).unwrap_err().contains("typed heap access"));

    for invalid in [
        "apply(&mutable bytes, 4, 2)",
        "apply(&mutable bytes[0..1], 0, 2)",
    ] {
        let changed = source.replace("apply(&mutable bytes, 2, 2)", invalid);
        fixture.write("incoming-cache/main.truss", &changed);
        let package = fixture.package("incoming-cache");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "incoming-cache");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        let bytes = fs::read(executable).unwrap();
        check(&bytes, &package, &program, "apply").unwrap();
    }
}

const RECORD_PROBE_SOURCE: &str = r#"
record Row { key: UInt64, count: UInt64 }
function bump(rows: &mutable Slice<Row>, key: UInt64) -> Bool
    effects { read(rows), write(rows) }
{
    let capacity = rows.len
    if capacity == 0 { return false }
    let mutable position = key modulo capacity
    let mutable remaining = capacity
    while remaining > 0 {
        let row = rows[position]
        if row.count == 0 or row.key == key {
            rows[position] = Row { key: key, count: row.count + 1 }
            return true
        }
        let next = position + 1
        position = if next == capacity { 0 } else { next }
        remaining = remaining - 1
    }
    false
}
function main() -> UInt8 effects { host_io } {
    let mutable rows = match allocate<Row>(3) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(rows)
    if initialize_next(rows, Row { key: 0, count: 0 }) == false { return 6 }
    if initialize_next(rows, Row { key: 10, count: 2 }) == false { return 6 }
    if initialize_next(rows, Row { key: 5, count: 1 }) == false { return 6 }
    if bump(&mutable rows[0..0], 2) { return 1 }
    if bump(&mutable rows, 2) == false { return 2 }
    if bump(&mutable rows, 10) == false { return 3 }
    if bump(&mutable rows, 6) { return 4 }
    if bump(&mutable rows[1..2], 18446744073709551615) { return 7 }
    let first = rows[0]
    let second = rows[1]
    let third = rows[2]
    if first.key == 2 and first.count == 1 and second.key == 10 and second.count == 3
        and third.key == 5 and third.count == 1 { 0 } else { 5 }
}
"#;

#[test]
fn checks_frameless_record_updates_and_probe_wrap() {
    let fixture = Fixture::new();
    fixture.write("record-leaf/package.truss", "package \"record-leaf\" {}");
    // Keep exercising the generic guarded emitter with the equivalent loop
    // condition outside the dedicated full-probe shape.
    let source = RECORD_PROBE_SOURCE.replace("while remaining > 0", "while remaining != 0");
    fixture.write("record-leaf/main.truss", &source);
    let approved = fixture.package("record-leaf");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "record-leaf");
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            program,
            approved.lock_id,
            approved.source_id,
        )
    };
    let report = verify(&bytes, &approved, &program).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));
    let (image, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&image.image, &program, &ranges, &image.external_calls).unwrap();
    let bump = program
        .functions
        .iter()
        .position(|function| function.name == "bump")
        .unwrap();
    let range = linked.ranges[&bump].clone();
    let image = image.image;
    let words = range.clone().step_by(4).map(|at| word_at(image.text, at));
    assert!(
        words.clone().all(|word| {
            !matches!(word & !31, 0xf81f_0fe0 | 0xf841_07e0) && word != 0xa9bf_7bfd
        }),
        "the record loop should have no frame or operand stack"
    );
    let site = |word| {
        range
            .clone()
            .step_by(4)
            .find(|&at| word_at(image.text, at) == word)
            .unwrap_or_else(|| panic!("expected opcode {word:#010x}"))
    };
    let bounds_compare = 0xeb0b_01df; // CMP X14, X11.
    let row_address = 0x8b0e_110a; // ADD X10, X8, X14, LSL #4.
    assert_eq!(
        words.clone().filter(|&word| word == bounds_compare).count(),
        1
    );
    assert_eq!(words.clone().filter(|&word| word == row_address).count(), 1);
    let bounds = site(bounds_compare) + 4; // B.LO.
    let load = site(0xf940_0150); // LDR X16, [X10].
    let overflow = site(0xb100_0626) + 4; // ADDS X6, X17, #1, then B.LO.
    let wrap = site(0x9a85_03ee); // CSEL X14, XZR, X5, EQ.
    let store = site(0xf900_0546); // STR X6, [X10, #8].
    assert_eq!(word_at(image.text, bounds), 0x5400_0043);
    assert_eq!(word_at(image.text, overflow), 0x5400_0043);
    for (offset, changed) in [
        (overflow, 0x5400_0042), // Take the opposite overflow condition.
        (bounds, 0x5400_0042),   // Take the opposite bounds condition.
        (load, 0xf940_0950),     // Read past the last record.
        (wrap, 0x9a85_13ee),     // Keep the out-of-range index at the wrap.
        (store, 0xf900_0547),    // Store the key as the count.
        (store, 0xf900_0506),    // Write through the table base, bypassing the saved row address.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, offset, changed));
        assert!(
            verify(&altered, &approved, &program).is_err(),
            "mutation {changed:#010x}"
        );
    }

    fixture.write(
        "record-leaf/main.truss",
        &source.replace("key: 10, count: 2", "key: 10, count: 18446744073709551615"),
    );
    let approved = fixture.package("record-leaf");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let executable = fixture.build_image(&compiler, "record-leaf");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
}

#[test]
fn checks_symbolic_length_cyclic_record_probe() {
    let fixture = Fixture::new();
    fixture.write("cyclic-probe/package.truss", "package \"cyclic-probe\" {}");
    fixture.write("cyclic-probe/main.truss", RECORD_PROBE_SOURCE);
    let approved = fixture.package("cyclic-probe");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let executable = fixture.build_image(&compiler, "cyclic-probe");
    assert!(Command::new(&executable).status().unwrap().success());
    let bytes = fs::read(executable).unwrap();
    let report = check(&bytes, &approved, &program, "bump").unwrap();
    assert!(report.contains("scope symbolic-length cyclic probe"));
    assert!(report.contains("count-overflow trap before any write"));
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let bump = program
        .functions
        .iter()
        .position(|function| function.name == "bump")
        .unwrap();
    let range = linked.ranges[&bump].clone();
    let image = scoped.image;
    assert_eq!(range.len(), 23 * 4);
    let verify_heap = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            approved.lock_id,
            approved.source_id,
        )
    };
    let report = verify_heap(&bytes).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));

    let site = |word| {
        range
            .clone()
            .step_by(4)
            .find(|&at| word_at(image.text, at) == word)
            .unwrap_or_else(|| panic!("expected opcode {word:#010x}"))
    };
    for (offset, changed) in [
        (site(0xb400_01c1), 0xb500_01c1),     // Dereference on zero length.
        (site(0x9b01_8863), 0x9b01_8463),     // Use the length in place of the key.
        (site(0x8b03_1009), 0x8b03_1409),     // Double the row stride.
        (site(0xa940_1526), 0xa941_1526),     // Read from the following row.
        (site(0x9a83_03e3), 0x9a83_13e3),     // Keep the out-of-range index at wrap.
        (site(0xf100_0484), 0xf100_0084),     // Stop decreasing the rank.
        (site(0x54ff_fee1), 0x54ff_fee0),     // Invert the back edge.
        (site(0x5400_0043), 0x5400_0042),     // Invert the count-overflow guard.
        (site(0x5400_0043) + 4, 0x1400_0001), // Skip the shared trap.
        (site(0xf900_0525), 0xf900_0522),     // Store the key as the count.
        (site(0xf900_0122), 0xf900_0522),     // Overwrite the count instead of the key.
        (site(0xd280_0020), 0xd280_0000),     // Return false after a write.
    ] {
        let altered = resign(&bytes, |text| replace_word(text, offset, changed));
        let error = check(&altered, &approved, &program, "bump").unwrap_err();
        assert!(
            error.contains("linked cyclic record probe differs"),
            "{error}"
        );
    }
    for instruction in [0xa941_1526, 0xa940_1925] {
        let altered = resign(&bytes, |text| {
            replace_word(text, site(0xa940_1526), instruction);
        });
        assert!(verify_heap(&altered).is_err());
    }

    // A source change uses the generic emitter and cannot acquire the claim.
    let changed = RECORD_PROBE_SOURCE.replace("row.count + 1", "row.count + 2");
    fixture.write("cyclic-probe/main.truss", &changed);
    let changed = fixture.package("cyclic-probe");
    let changed_program = changed.elaborate().unwrap();
    let changed_bytes = fs::read(fixture.build_image(&compiler, "cyclic-probe")).unwrap();
    assert!(!memory::record_probe::admits(
        changed_program
            .functions
            .iter()
            .find(|function| function.name == "bump")
            .unwrap()
    ));
    assert!(check(&changed_bytes, &changed, &changed_program, "bump").is_err());

    fixture.write(
        "cyclic-probe/main.truss",
        &RECORD_PROBE_SOURCE.replace("key: 10, count: 2", "key: 10, count: 18446744073709551615"),
    );
    let executable = fixture.build_image(&compiler, "cyclic-probe");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
}

#[test]
fn checks_inlined_cyclic_record_probe_arguments_and_control() {
    use memory::record_probe::{INLINE_TARGET, INLINE_WORDS};

    let fixture = Fixture::new();
    fixture.write("inline-probe/package.truss", r#"package "inline-probe" {}"#);
    let (probe, main) = RECORD_PROBE_SOURCE.split_once("function main()").unwrap();
    let wrapper = r#"
function repeat_bump(rows: &mutable Slice<Row>, key: UInt64) -> Bool
    effects { read(rows), write(rows) }
{
    let mutable i: UInt64 = 0
    while i < 2 {
        if bump(rows, key) == false { return false }
        i = i + 1
    }
    true
}
"#;
    let main = main
        .replace("if bump(", "if repeat_bump(")
        .replace("first.count == 1", "first.count == 2")
        .replace("second.count == 3", "second.count == 4");
    let source = format!("{probe}{wrapper}function main(){main}");
    fixture.write("inline-probe/main.truss", &source);
    let package = fixture.package("inline-probe");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "inline-probe");
    let heap = |bytes: &[u8]| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            &program,
            package.lock_id,
            package.source_id,
        )
    };
    let report = heap(&bytes).unwrap();
    assert!(report.contains("verified 2 closed linked heap scenarios"));
    assert!(report.contains("checked 20 typed heap element accesses"));
    let report = check(&bytes, &package, &program, "bump").unwrap();
    assert!(report.contains("scope symbolic-length cyclic probe"));

    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let function = |name| {
        program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap()
    };
    let caller = function("repeat_bump");
    let target = function("bump");
    let range = linked.ranges[&caller].clone();
    let [site] = linked.calls[&caller].as_slice() else {
        panic!("expected one inline probe")
    };
    let probe = site
        .record_probe
        .expect("expected an inline rather than a physical call");
    let registers = probe.registers;
    let decisions = probe.decisions.expect("expected direct Boolean successors");
    assert_ne!(decisions[0], decisions[1]);
    assert_eq!(site.function, target);
    assert_ne!(registers[1], registers[2]);
    let start = range.start + site.offset;
    let end = start + INLINE_WORDS * 4;
    assert!(range.contains(&end));
    let text = scoped.image.text;
    assert_eq!(
        verify_image::branch_target(text, start + INLINE_TARGET, 0x9400_0000),
        Some(linked.ranges[&target].start)
    );
    let (_, relocations) = verify_image::normalize_body(
        text,
        range.clone(),
        &linked.calls[&caller],
        &scoped.external_calls,
    )
    .unwrap();
    assert!(relocations.contains(&(
        site.offset + INLINE_TARGET,
        verify_image::BodyTarget::Function(target)
    )));

    for (index, flip) in [
        (0, 1 << 24),  // Invert the empty-slice branch.
        (5, 1 << 15),  // Read a different row address.
        (12, 1 << 10), // Fail to consume a probe.
        (15, 1 << 5),  // Change the skipped alignment word.
        (18, 1),       // Invert the count-overflow guard.
        (21, 1),       // Store a different value for the key.
    ] {
        let altered = resign(&bytes, |text| {
            let offset = start + index * 4;
            replace_word(text, offset, word_at(text, offset) ^ flip);
        });
        let error = heap(&altered).unwrap_err();
        assert!(error.contains("inline cyclic record probe"), "{error}");
    }
    let reversed = resign(&bytes, |text| {
        for (index, next_pc) in [(14, decisions[1]), (22, decisions[0])] {
            let offset = start + index * 4;
            let target = range.start + next_pc * 4;
            let branch = if target == end {
                0xb400_001f + 32 * (INLINE_WORDS - index) as u32
            } else {
                let delta = (target as i64 - offset as i64) / 4;
                0x1400_0000 | (delta as u32 & 0x03ff_ffff)
            };
            replace_word(text, offset, branch);
        }
    });
    assert!(heap(&reversed).is_err());
    let uses_erased_result = resign(&bytes, |text| {
        replace_word(text, range.start + decisions[1] * 4, 0xb400_0020); // CBZ X0, next.
    });
    assert!(heap(&uses_erased_result).is_err());
    let wrong_target = resign(&bytes, |text| {
        let from = start + INLINE_TARGET;
        let delta = (range.start as i64 - from as i64) / 4;
        replace_word(text, from, 0x9400_0000 | (delta as u32 & 0x03ff_ffff));
    });
    assert!(heap(&wrong_target).is_err());
    let interior = resign(&bytes, |text| {
        let delta = (start + INLINE_TARGET - range.start) as u32 / 4;
        replace_word(text, range.start, 0x1400_0000 | delta);
    });
    let error = heap(&interior).unwrap_err();
    assert!(
        error.contains("inline cyclic record probe's interior"),
        "{error}"
    );

    // A consistent register substitution still decodes as the profile.
    // Closed replay must compare its actual key with the typed argument.
    let wrong_argument = resign(&bytes, |text| {
        for (index, shift) in [(1, 5), (2, 10), (7, 16), (21, 0)] {
            let at = start + index * 4;
            let word = word_at(text, at) & !(31 << shift);
            replace_word(text, at, word | (u32::from(registers[1]) << shift));
        }
    });
    let error = heap(&wrong_argument).unwrap_err();
    assert!(error.contains("passes different argument words"), "{error}");

    let overflowing = source.replace("key: 10, count: 2", "key: 10, count: 18446744073709551615");
    fixture.write("inline-probe/main.truss", &overflowing);
    let executable = fixture.build_image(&compiler, "inline-probe");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
}

#[test]
fn checks_fused_shift_and_wrapping_product_in_nested_word_loops() {
    let fixture = Fixture::new();
    fixture.write("word-mix/package.truss", r#"package "word-mix" {}"#);
    let multiplier = 6_364_136_223_846_793_005_u64;
    let addend = 1_442_695_040_888_963_407_u64;
    let start = u64::MAX - 3;
    let mixed = (0..3).fold(start, |word, _| {
        (word ^ (word >> 17))
            .wrapping_mul(multiplier)
            .wrapping_add(addend)
    });
    let source = format!(
        r#"
function mix(values: &mutable Slice<UInt64>) -> ()
    effects {{ read(values), write(values) }}
{{
    let mutable at: UInt64 = 0
    while at < values.len {{
        let mutable word = values[at]
        let mutable round: UInt64 = 0
        while round < 3 {{
            word = wrapping_add(wrapping_multiply(bitwise_xor(word, shift_right(word, 17)), {multiplier}), {addend})
            round = round + 1
        }}
        values[at] = word
        at = at + 1
    }}
}}
function main() -> UInt8 {{
    let mutable words: [UInt64; 1] = [{start}]
    mix(&mutable words)
    if words[0] != {mixed} {{ return 1 }}
    0
}}
"#
    );
    fixture.write("word-mix/main.truss", &source);
    let package = fixture.package("word-mix");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let executable = fixture.build_image(&compiler, "word-mix");
    assert!(Command::new(&executable).status().unwrap().success());
    let bytes = fs::read(executable).unwrap();
    closed_check(&bytes, &package, &program).unwrap();

    let (image, ranges) = artifact::read_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let function = program
        .functions
        .iter()
        .position(|f| f.name == "mix")
        .unwrap();
    let range = linked.ranges[&function].clone();
    for (mask, opcode, mutation) in [
        (0xffe0_0000, 0xca40_0000, 0x0000_0400),
        (0xffe0_8000, 0x9b00_0000, 0x0000_0400),
    ] {
        let site = range
            .clone()
            .step_by(4)
            .find(|&at| {
                let word = word_at(image.text, at);
                word & mask == opcode && (opcode != 0x9b00_0000 || (word >> 10) & 31 != 31)
            })
            .expect("expected instruction in the nested word loop");
        let altered = resign(&bytes, |text| {
            replace_word(text, site, word_at(image.text, site) ^ mutation);
        });
        assert!(closed_check(&altered, &package, &program).is_err());
    }
    let headers: Vec<_> = range
        .clone()
        .step_by(4)
        .filter(|&at| word_at(image.text, at) & 0xffff_fc1f == 0xf100_0c1f)
        .collect();
    let [entry, latch] = headers.as_slice() else {
        panic!("expected the same literal compare at entry and at the latch");
    };
    for (site, limit) in [(*entry, 0), (*latch, 4)] {
        let altered = resign(&bytes, |text| {
            let compare = word_at(image.text, site) & !(0xfff << 10);
            replace_word(text, site, compare | (limit << 10));
        });
        assert!(closed_check(&altered, &package, &program).is_err());
    }

    fixture.write(
        "word-mix/main.truss",
        &source.replace("shift_right(word, 17)", "shift_right(word, 64)"),
    );
    let package = fixture.package("word-mix");
    let program = package.elaborate().unwrap();
    let executable = fixture.build_image(&compiler, "word-mix");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
    closed_check(&fs::read(executable).unwrap(), &package, &program).unwrap();
}

#[test]
fn checks_native_bit_clear_at_both_register_widths() {
    let fixture = Fixture::new();
    fixture.write("bit-clear/package.truss", r#"package "bit-clear" {}"#);
    let left = 0xa0a0_1111_1234_5678_u64;
    let right = 0xf1f1_2222_f0f0_f0f0_u64;
    let wide = !left & right;
    let narrow = !(left as u32) & right as u32;
    let narrow_left = left as u32;
    let narrow_right = right as u32;
    let source = format!(
        r#"
function clear32(left: UInt32, right: UInt32) -> UInt32 {{
    let result = bitwise_and(bitwise_not(left), right)
    result
}}
function clear64(left: UInt64, right: UInt64) -> UInt64 {{
    let result = bitwise_and(bitwise_not(left), right)
    result
}}
function guarded(values: &Slice<UInt32>, index: UInt64, right: UInt32) -> UInt32
    effects {{ read(values) }}
{{
    let result = bitwise_and(bitwise_not(values[index]), right)
    result
}}
function main() -> UInt8 {{
    if clear32({narrow_left}, {narrow_right}) != {narrow} {{ return 1 }}
    if clear64({left}, {right}) != {wide} {{ return 2 }}
    let words: [UInt32; 1] = [{narrow_left}]
    if guarded(&words, 0, {narrow_right}) != {narrow} {{ return 3 }}
    0
}}
"#
    );
    fixture.write("bit-clear/main.truss", &source);
    let package = fixture.package("bit-clear");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let executable = fixture.build_image(&compiler, "bit-clear");
    assert!(Command::new(&executable).status().unwrap().success());
    let bytes = fs::read(executable).unwrap();
    closed_check(&bytes, &package, &program).unwrap();

    let (image, ranges) = artifact::read_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    for (name, opcode) in [
        ("clear32", 0x0a20_0000),
        ("clear64", 0x8a20_0000),
        ("guarded", 0x0a20_0000),
    ] {
        let function = program
            .functions
            .iter()
            .position(|f| f.name == name)
            .unwrap();
        let at = linked.ranges[&function]
            .clone()
            .step_by(4)
            .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == opcode)
            .expect("expected linked BIC");
        let instruction = word_at(image.text, at);
        let altered = resign(&bytes, |text| {
            let left = (instruction >> 5) & 31;
            let right = (instruction >> 16) & 31;
            replace_word(
                text,
                at,
                (instruction & !0x001f_03e0) | (left << 16) | (right << 5),
            );
        });
        assert!(closed_check(&altered, &package, &program).is_err());
    }

    fixture.write(
        "bit-clear/main.truss",
        &source.replace("guarded(&words, 0,", "guarded(&words, 1,"),
    );
    let package = fixture.package("bit-clear");
    let program = package.elaborate().unwrap();
    let executable = fixture.build_image(&compiler, "bit-clear");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
    let bytes = fs::read(executable).unwrap();
    closed_check(&bytes, &package, &program).unwrap();
}

#[test]
fn checks_shifted_xor_widths_and_cached_rotate_operands() {
    let fixture = Fixture::new();
    fixture.write("shifted-xor/package.truss", r#"package "shifted-xor" {}"#);
    let left32 = 0xc0b0_a090_u32;
    let right32 = 0x5768_9abc_u32;
    let left64 = 0xfedc_ba98_7654_3210_u64;
    let right64 = 0x1020_3040_5060_7081_u64;
    let mix32 = left32 ^ right32.rotate_right(9) ^ (right32 >> 5);
    let mix64 = left64 ^ right64.rotate_right(23) ^ (right64 >> 13);
    let retained = right64
        .rotate_right(17)
        .wrapping_add(right64)
        .wrapping_mul(2);
    let source = format!(
        r#"
function rotate32(word: UInt32, amount: UInt64) -> UInt32 {{
    bitwise_or(shift_right(word, amount), shift_left(word, 32 - amount))
}}
function rotate64(word: UInt64, amount: UInt64) -> UInt64 {{
    bitwise_or(shift_right(word, amount), shift_left(word, 64 - amount))
}}
function mix32(left: UInt32, right: UInt32) -> UInt32 {{
    let mixed = bitwise_xor(bitwise_xor(left, rotate32(right, 9)), shift_right(right, 5))
    mixed
}}
function mix64(left: UInt64, right: UInt64) -> UInt64 {{
    let mixed = bitwise_xor(bitwise_xor(left, rotate64(right, 23)), shift_right(right, 13))
    mixed
}}
function retain(word: UInt64, rounds: UInt64) -> UInt64 {{
    let mutable i: UInt64 = 0
    let mutable sum: UInt64 = 0
    while i < rounds {{
        sum = wrapping_add(sum, wrapping_add(rotate64(word, 17), word))
        i = i + 1
    }}
    sum
}}
function main() -> UInt8 {{
    if mix32({left32}, {right32}) != {mix32} {{ return 1 }}
    if mix64({left64}, {right64}) != {mix64} {{ return 2 }}
    if retain({right64}, 2) != {retained} {{ return 3 }}
    0
}}
"#
    );
    fixture.write("shifted-xor/main.truss", &source);
    let package = fixture.package("shifted-xor");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "shifted-xor");
    closed_check(&bytes, &package, &program).unwrap();

    let (image, ranges) = artifact::read_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let id = |name: &str| {
        program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap()
    };
    let [cached] = linked.calls[&id("retain")].as_slice() else {
        panic!("expected one inlined rotate in the framed loop");
    };
    let cached = cached.rotate.unwrap();
    assert_eq!(cached.source, 16);
    assert!(cached.xor_with.is_none());

    for (name, width, amount, xor_rotate, xor_shift) in [
        ("mix32", 32, 9, 0x4ac0_0000, 0x4a40_0000),
        ("mix64", 64, 23, 0xcac0_0000, 0xca40_0000),
    ] {
        let function = id(name);
        let range = linked.ranges[&function].clone();
        let [call] = linked.calls[&function].as_slice() else {
            panic!("expected one logical rotate call");
        };
        let rotate = call.rotate.unwrap();
        assert_eq!((rotate.width, rotate.amount), (width, amount));
        assert!(rotate.xor_with.is_some());
        let site = range.start + call.offset;
        let word = word_at(image.text, site);
        assert_eq!(word & 0xffe0_0000, xor_rotate);
        let shift = range
            .step_by(4)
            .find(|&at| word_at(image.text, at) & 0xffe0_0000 == xor_shift)
            .expect("expected XOR with an LSR operand");
        assert!(shift > site);

        let wrong_left = (word & !0x0000_03e0) | (u32::from(rotate.source) << 5);
        let altered = resign(&bytes, |text| replace_word(text, site, wrong_left));
        let (image, ranges) =
            artifact::read_image(&altered, package.lock_id, package.source_id).unwrap();
        verify_image::bind(&image, &program, &ranges).unwrap();
        assert!(closed_check(&altered, &package, &program).is_err());

        let altered = resign(&bytes, |text| {
            replace_word(text, site, word ^ 1024);
        });
        let error = closed_check(&altered, &package, &program).unwrap_err();
        assert!(
            error.contains("approved callee or admitted literal shift"),
            "{error}"
        );

        let shifted = word_at(image.text, shift) & !0x0000_fc00;
        let altered = resign(&bytes, |text| replace_word(text, shift, shifted));
        assert!(closed_check(&altered, &package, &program).is_err());
    }

    for (valid, invalid) in [
        ("shift_right(right, 5)", "shift_right(right, 32)"),
        ("rotate32(right, 9)", "rotate32(right, 32)"),
    ] {
        fixture.write("shifted-xor/main.truss", &source.replace(valid, invalid));
        let package = fixture.package("shifted-xor");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "shifted-xor");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        let bytes = fs::read(executable).unwrap();
        closed_check(&bytes, &package, &program).unwrap();
    }
}

#[test]
fn checks_literal_rotate_inlines_and_guarded_dynamic_calls() {
    let fixture = Fixture::new();
    fixture.write(
        "literal-rotate/package.truss",
        "package \"literal-rotate\" {}",
    );
    let source = format!(
        r#"
function right32(value: UInt32, amount: UInt64) -> UInt32 {{
    bitwise_or(shift_right(value, amount), shift_left(value, 32 - amount))
}}
function right64(value: UInt64, amount: UInt64) -> UInt64 {{
    bitwise_or(shift_right(value, amount), shift_left(value, 64 - amount))
}}
function repeat32(input: &Slice<UInt32>, amount: UInt64) -> UInt32 effects {{ read(input) }} {{
    let mutable i: UInt64 = 0
    let mutable value = input[0]
    while i < 2 {{
        value = right32(value, 7)
        value = right32(value, amount)
        i = i + 1
    }}
    value
}}
function repeat64(input: &Slice<UInt64>, amount: UInt64) -> UInt64 effects {{ read(input) }} {{
    let mutable i: UInt64 = 0
    let mutable value = input[0]
    while i < 2 {{
        value = right64(value, 13)
        value = right64(value, amount)
        i = i + 1
    }}
    value
}}
function mix32(input: &Slice<UInt32>) -> UInt32 effects {{ read(input) }} {{
    let value = input[0]
    let answer = bitwise_xor(right32(value, 4), right32(value, 9))
    answer
}}
function main() -> UInt8 {{
    let input32: [UInt32; 1] = [{input32}]
    let input64: [UInt64; 1] = [{input64}]
    if repeat32(&input32, 5) != {result32} {{ return 1 }}
    if repeat64(&input64, 23) != {result64} {{ return 2 }}
    if mix32(&input32) != {mixed} {{ return 3 }}
    0
}}
"#,
        input32 = 0x8123_4567_u32,
        input64 = 0x0123_4567_89ab_cdef_u64,
        result32 = 0x8123_4567_u32.rotate_right(2 * (7 + 5)),
        result64 = 0x0123_4567_89ab_cdef_u64.rotate_right(2 * (13 + 23)),
        mixed = 0x8123_4567_u32.rotate_right(4) ^ 0x8123_4567_u32.rotate_right(9),
    );
    fixture.write("literal-rotate/main.truss", &source);
    let approved = fixture.package("literal-rotate");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "literal-rotate");
    closed_check(&bytes, &approved, &program).unwrap();
    let (image, ranges) =
        artifact::read_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let id = |name| {
        program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap()
    };
    let branch = |opcode, from: usize, to: usize| {
        let delta = ((to as isize - from as isize) / 4) as u32;
        opcode | (delta & 0x03ff_ffff)
    };
    let mut first_site = 0;
    for (caller, callee, literal, opcode) in [
        ("repeat32", "right32", 7, 0x1380_0000),
        ("repeat64", "right64", 13, 0x93c0_0000),
    ] {
        let caller = id(caller);
        let callee = id(callee);
        let [inline, dynamic] = linked.calls[&caller].as_slice() else {
            panic!("expected one inline and one physical call");
        };
        assert_eq!((inline.function, dynamic.function), (callee, callee));
        assert!(inline.rotate.is_some() && dynamic.rotate.is_none());
        let range = linked.ranges[&caller].clone();
        let full = linked.ranges[&callee].start;
        let at = range.start + inline.offset;
        assert_eq!(word_at(image.text, at), opcode | (literal << 10));
        assert_eq!(
            word_at(image.text, range.start + dynamic.offset),
            branch(0x9400_0000, range.start + dynamic.offset, full)
        );
        let (normalized, relocations) = verify_image::normalize_body(
            image.text,
            range,
            &linked.calls[&caller],
            &Default::default(),
        )
        .unwrap();
        assert_eq!(
            word_at(&normalized, inline.offset),
            opcode | (literal << 10)
        );
        assert!(
            !relocations
                .iter()
                .any(|(offset, _)| *offset == inline.offset)
        );
        assert!(
            relocations.contains(&(dynamic.offset, verify_image::BodyTarget::Function(callee)))
        );
        if literal == 7 {
            first_site = at;
        }
    }
    let mix = id("mix32");
    let [first, second] = linked.calls[&mix].as_slice() else {
        panic!("expected the two rotate expression operands");
    };
    let first_rotate = first.rotate.unwrap();
    let second_rotate = second.rotate.unwrap();
    assert_eq!((first_rotate.amount, second_rotate.amount), (4, 9));
    assert!((11..=15).contains(&first_rotate.destination));
    assert!((11..=15).contains(&second_rotate.destination));
    assert!(first_rotate.xor_with.is_none());
    assert_eq!(second_rotate.xor_with, Some(first_rotate.destination));
    let fused_site = linked.ranges[&mix].start + second.offset;
    let wrong_source = u32::from(first_rotate.destination);
    let fused_change = (word_at(image.text, fused_site) & !0x001f_0000) | (wrong_source << 16);
    for (at, instruction, reason) in [
        (fused_site, fused_change, "inline rotate argument differs"),
        (
            first_site,
            0x1380_2000,
            "approved callee or admitted literal shift",
        ),
        (
            first_site,
            0x1380_0000,
            "approved callee or admitted literal shift",
        ),
        (
            first_site,
            0x1380_8000,
            "approved callee or admitted literal shift",
        ),
        (
            first_site,
            0x93c0_1c00,
            "approved callee or admitted literal shift",
        ),
        (first_site, 0x1380_1c01, "native call sites differ"),
        (
            first_site - 4,
            0xd280_0000,
            "inline rotate argument differs",
        ),
    ] {
        let changed = resign(&bytes, |text| replace_word(text, at, instruction));
        let error = closed_check(&changed, &approved, &program).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }

    fixture.write(
        "literal-rotate/main.truss",
        &source.replace(
            "value = right32(value, amount)",
            "if amount == 99 { value = right32(value, amount) }",
        ),
    );
    let dormant = fixture.package("literal-rotate");
    let dormant_program = dormant.elaborate().unwrap();
    validate_source(&dormant_program);
    let dormant_image = fixture.build_image(&compiler, "literal-rotate");
    let dormant_image = fs::read(dormant_image).unwrap();
    let report = closed_check(&dormant_image, &dormant, &dormant_program).unwrap();
    assert!(!report.contains("function right32 at __text"), "{report}");
    let (image, ranges) =
        artifact::read_image(&dormant_image, dormant.lock_id, dormant.source_id).unwrap();
    let dormant_graph = verify_image::bind(&image, &dormant_program, &ranges).unwrap();
    assert!(
        dormant_graph
            .ranges
            .keys()
            .any(|&id| dormant_program.functions[id].name == "right32")
    );

    fixture.write(
        "literal-rotate/main.truss",
        &source.replacen("bitwise_or", "bitwise_and", 1),
    );
    let altered = fixture.package("literal-rotate");
    let altered_program = altered.elaborate().unwrap();
    validate_source(&altered_program);
    let altered_image = fixture.build_image(&compiler, "literal-rotate");
    assert_eq!(
        Command::new(&altered_image).status().unwrap().code(),
        Some(1)
    );
    let altered_image = fs::read(altered_image).unwrap();
    closed_check(&altered_image, &altered, &altered_program).unwrap();
    let (image, ranges) =
        artifact::read_image(&altered_image, altered.lock_id, altered.source_id).unwrap();
    let altered_graph = verify_image::bind(&image, &altered_program, &ranges).unwrap();
    let repeat = altered_program
        .functions
        .iter()
        .position(|function| function.name == "repeat32")
        .unwrap();
    let call = altered_graph.ranges[&repeat].start + altered_graph.calls[&repeat][0].offset;
    let forged = resign(&altered_image, |text| replace_word(text, call, 0x1380_1c00));
    let error = closed_check(&forged, &altered, &altered_program).unwrap_err();
    assert!(
        error.contains("approved callee or admitted literal shift"),
        "{error}"
    );

    fixture.write(
        "literal-rotate/main.truss",
        &source.replace("right32(value, 7)", "right32(value, 0)"),
    );
    let approved = fixture.package("literal-rotate");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let executable = fixture.build_image(&compiler, "literal-rotate");
    assert_eq!(
        Command::new(&executable).status().unwrap().signal(),
        Some(5)
    );
    let bytes = fs::read(executable).unwrap();
    closed_check(&bytes, &approved, &program).unwrap();
    let (image, ranges) =
        artifact::read_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let repeat = program
        .functions
        .iter()
        .position(|function| function.name == "repeat32")
        .unwrap();
    let caller = linked.ranges[&repeat].start;
    let call = &linked.calls[&repeat][0];
    let full = linked.ranges[&call.function].start;
    assert_eq!(
        word_at(image.text, caller + call.offset),
        branch(0x9400_0000, caller + call.offset, full)
    );
}

#[test]
fn proves_symbolic_word_fill_and_rejects_changed_helper_and_progress() {
    let fixture = Fixture::new();
    fixture.write(
        "clear-words/package.truss",
        include_str!("../tests/fixtures/clear-words/package.truss"),
    );
    fixture.write(
        "clear-words/main.truss",
        include_str!("../tests/fixtures/clear-words/main.truss"),
    );
    let approved = fixture.package("clear-words");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "clear-words");
    let report = check(&bytes, &approved, &program, "clear_words").unwrap();
    assert!(
        report.contains("symbolic-length UInt64 slice fill"),
        "{report}"
    );
    let (image, _) = artifact::read_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let site = |name, word| {
        let range = function_range(&bytes, &approved, &program, name);
        let mut matches = range
            .step_by(4)
            .filter(|&at| word_at(image.text, at) == word);
        let at = matches
            .next()
            .unwrap_or_else(|| panic!("{name} lacks {word:#010x}"));
        assert!(matches.next().is_none(), "{name} repeats {word:#010x}");
        at
    };
    for (name, before, after, reason) in [
        (
            "clear_at",
            0xf823_784b,
            0xf823_7843,
            "read one cell and write zero",
        ),
        ("clear_at", 0xf85e_03a0, 0xaa1f_03e0, "return its old cell"),
        (
            "clear_words",
            0xb100_0673,
            0xb100_0a73,
            "back edge must advance one cell",
        ),
    ] {
        let at = site(name, before);
        let changed = resign(&bytes, |text| replace_word(text, at, after));
        let error = check(&changed, &approved, &program, "clear_words").unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
}

#[cfg(feature = "extended-tests")]
#[test]
fn proves_linked_word_counts_primitives_and_rejects_changed_store_and_fold() {
    let fixture = Fixture::new();
    let name = "word-counts-compositional-growth";
    fixture.write(
        "word-counts-compositional-growth/package.truss",
        include_str!(
            "../../library/collections/word-counts/tests/compositional/growth/package.truss"
        ),
    );
    fixture.write(
        "word-counts-compositional-growth/package.lock",
        include_str!(
            "../../library/collections/word-counts/tests/compositional/growth/package.lock"
        ),
    );
    fixture.write(
        "word-counts-compositional-growth/main.truss",
        include_str!("../../library/collections/word-counts/tests/compositional/growth/main.truss"),
    );
    fixture.write(
        "word-counts-compositional-growth/lookup.truss",
        include_str!("../../library/collections/word-counts/tests/compositional/lookup.truss"),
    );
    copy_dependencies(&fixture.0.join(name));
    let approved = Inputs::resolve(&fixture.0.join(name))
        .unwrap()
        .load_checked_lock()
        .unwrap();
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, name);
    let selected = "publish_vacancy";
    let report = check(&bytes, &approved, &program, selected).unwrap();
    assert!(
        report.contains("one in-bounds UInt64 write of marker to buckets[at]"),
        "{report}"
    );
    let fingerprint = "fingerprint";
    let report = check(&bytes, &approved, &program, fingerprint).unwrap();
    assert!(
        report.contains("wrapping 64-bit XOR-and-multiply fold"),
        "{report}"
    );
    let (scoped, ranges) =
        artifact::read_scoped_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked =
        verify_image::bind_scoped(&scoped.image, &program, &ranges, &scoped.external_calls)
            .unwrap();
    let range = |name| {
        let id = program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap();
        linked.ranges[&id].clone()
    };
    let mut stores = range(selected)
        .step_by(4)
        .filter(|&at| word_at(scoped.image.text, at) & 0xffe0_fc00 == 0xf820_7800);
    let at = stores
        .next()
        .expect("linked vacancy profile lacks its word store");
    assert!(
        stores.next().is_none(),
        "linked vacancy profile repeats its word store"
    );
    let store = word_at(scoped.image.text, at);
    for (word, reason) in [
        (store | (31 << 16), "targets the wrong cell"),
        (store | 31, "must write the supplied marker once"),
        (0xaa00_03e0, "must write exactly one cell"),
    ] {
        let changed = resign(&bytes, |text| replace_word(text, at, word));
        let error = check(&changed, &approved, &program, selected).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let start = range(fingerprint).start;
    let load = word_at(scoped.image.text, start + 14 * 4);
    let multiply = word_at(scoped.image.text, start + 16 * 4);
    let back_edge = word_at(scoped.image.text, start + 20 * 4);
    for (instruction, word) in [
        (14, load | (31 << 16)),
        (16, multiply | (31 << 16)),
        (20, back_edge ^ 1),
    ] {
        let changed = resign(&bytes, |text| {
            replace_word(text, start + instruction * 4, word)
        });
        let error = check(&changed, &approved, &program, fingerprint).unwrap_err();
        assert!(
            error.contains("audited byte-fold instruction differs"),
            "{error}"
        );
    }
}

fn scalar_local_destination(word: u32) -> Option<u32> {
    // A scalar assignment may move an existing result or produce it with ADD.
    (word & 0xffe0_ffe0 == 0xaa00_03e0 || word & 0xffe0_fc00 == 0x8b00_0000).then_some(word & 31)
}

#[test]
fn checks_extra_frame_registers_only_when_every_call_can_inline() {
    let fixture = Fixture::new();
    fixture.write("frame-bank/package.truss", "package \"frame-bank\" {}");
    let prelude_locals = (0..5)
        .map(|lane| {
            format!(
                "    let mutable w{lane} = wrapping_add(original, {})\n",
                100 + lane
            )
        })
        .collect::<String>();
    let prelude_updates = (0..5)
        .map(|lane| format!("        w{lane} = wrapping_add(w{lane}, {})\n", 17 + lane))
        .collect::<String>();
    let prelude_result = (1..5).fold("w0".to_owned(), |sum, lane| {
        format!("wrapping_add({sum}, w{lane})")
    });
    let locals = (0..15)
        .map(|lane| format!("    let mutable v{lane} = wrapping_add(seed, {lane})\n"))
        .collect::<String>();
    let updates = (0..14)
        .map(|lane| format!("        v{lane} = wrapping_add(v{lane}, v{})\n", lane + 1))
        .collect::<String>();
    let result = (1..15).fold("v0".to_owned(), |sum, lane| {
        format!("wrapping_add({sum}, v{lane})")
    });
    let seed = 0x1020_3040_5060_7080_u64;
    let initial = (0..5).fold(0_u64, |sum, lane| {
        sum.wrapping_add(seed + 100 + lane + 2 * (17 + lane))
    });
    let expected = |inline| {
        let mut values = std::array::from_fn::<_, 15, _>(|lane| initial.wrapping_add(lane as u64));
        for round in 0..3 {
            for lane in 0..14 {
                values[lane] = values[lane].wrapping_add(values[lane + 1]);
            }
            let x = if round == 0 {
                values[14]
            } else {
                values[14].wrapping_add(values[0])
            };
            values[14] = if inline {
                x.rotate_right(9)
            } else {
                x.wrapping_add(15)
            };
        }
        values.into_iter().fold(0, u64::wrapping_add)
    };
    let routine = |name, update| {
        format!(
            "function {name}(input: &Slice<UInt64>) -> UInt64 effects {{ read(input) }} {{\n\
             let original = input[0]\n{prelude_locals}\
             let mutable i: UInt64 = 0\n\
             while i < 2 {{\n{prelude_updates}\
                 i = i + 1\n\
             }}\n\
             let seed = {prelude_result}\n{locals}\
             i = 0\n\
             while i < 3 {{\n{updates}\
                 v14 = {update}\n\
                 i = i + 1\n\
             }}\n\
             {result}\n\
         }}\n"
        )
    };
    let argument = "if i == 0 { v14 } else { wrapping_add(v14, v0) }";
    let inline = routine("bank_rotate", format!("rotate({argument}, 9)"));
    let ordinary = routine("bank_call", format!("add_six({argument}, 1, 2, 3, 4, 5)"));
    let source = format!(
        "function rotate(word: UInt64, amount: UInt64) -> UInt64 {{\n\
             bitwise_or(shift_right(word, amount), shift_left(word, 64 - amount))\n\
         }}\n\
         function add_six(a: UInt64, b: UInt64, c: UInt64, d: UInt64, e: UInt64, f: UInt64) -> UInt64 {{\n\
             wrapping_add(wrapping_add(wrapping_add(wrapping_add(wrapping_add(a, b), c), d), e), f)\n\
         }}\n{inline}{ordinary}\
         function main() -> UInt8 {{\n\
             let input: [UInt64; 1] = [{seed}]\n\
             if bank_rotate(&input) != {} {{ return 1 }}\n\
             if bank_call(&input) != {} {{ return 2 }}\n\
             0\n\
         }}\n",
        expected(true),
        expected(false),
    );
    fixture.write("frame-bank/main.truss", &source);
    let approved = fixture.package("frame-bank");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "frame-bank");
    closed_check(&bytes, &approved, &program).unwrap();
    let (image, ranges) =
        artifact::read_image(&bytes, approved.lock_id, approved.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let find = |name| {
        program
            .functions
            .iter()
            .position(|function| function.name == name)
            .unwrap()
    };
    let rotate = find("bank_rotate");
    let ordinary = find("bank_call");
    let [site] = linked.calls[&rotate].as_slice() else {
        panic!("expected one typed rotate site");
    };
    let [physical] = linked.calls[&ordinary].as_slice() else {
        panic!("expected one ordinary call site");
    };
    assert!(site.rotate.is_some() && physical.rotate.is_none());
    let body = linked.ranges[&rotate].clone();
    let at = body.start + site.offset;
    assert_eq!(word_at(image.text, at - 8), 0xf841_07ff); // Discard the materialized amount.
    assert_eq!(word_at(image.text, at - 4), 0xf841_07e0); // Consume the evaluated argument.
    assert!(
        body.clone()
            .step_by(4)
            .all(|offset| word_at(image.text, offset) & 0xfc00_0000 != 0x9400_0000)
    );

    let first_back_edge = body
        .clone()
        .step_by(4)
        .find(|&offset| {
            let word = word_at(image.text, offset);
            word & 0xfe00_0000 == 0x1600_0000 // Backward B.
                || word & 0xff80_001f == 0x5480_0003 // Backward B.LO.
        })
        .expect("expected the first loop's back edge");
    let cached_register = |offset| {
        scalar_local_destination(word_at(image.text, offset))
            .filter(|register| (4..=8).contains(register))
    };
    let early = (body.start..first_back_edge)
        .step_by(4)
        .filter_map(cached_register)
        .collect::<std::collections::BTreeSet<_>>();
    let late = (first_back_edge..body.end)
        .step_by(4)
        .filter_map(cached_register)
        .collect::<std::collections::BTreeSet<_>>();
    assert!(
        !early.is_disjoint(&late),
        "expected one volatile register to serve both loops"
    );
    let write = body
        .step_by(4)
        .find(|&offset| cached_register(offset).is_some())
        .expect("expected a promoted volatile local assignment");
    let changed = resign(&bytes, |text| {
        replace_word(text, write, 0xaa1f_03e0 | (word_at(image.text, write) & 31));
    });
    let error = closed_check(&changed, &approved, &program).unwrap_err();
    assert!(
        error.contains("inline rotate argument differs")
            || error.contains("return or trap differs"),
        "{error}",
    );
}

#[test]
fn reuses_a_framed_register_between_two_iteration_local_values() {
    let fixture = Fixture::new();
    fixture.write(
        "iteration-locals/package.truss",
        "package \"iteration-locals\" {}",
    );
    let locals = (0..13)
        .map(|lane| format!("    let mutable v{lane} = wrapping_add(seed, {lane})\n"))
        .collect::<String>();
    let updates = (1..13)
        .map(|lane| format!("        v{lane} = wrapping_add(v{lane}, {lane})\n"))
        .collect::<String>();
    let result = (1..13).fold("v0".to_owned(), |sum, lane| {
        format!("wrapping_add({sum}, v{lane})")
    });
    let seed = 0xfedc_ba98_7654_3210_u64;
    let first_lane = (0..3).fold(seed, |value, _| {
        let after_first = value.wrapping_add(value.wrapping_add(11));
        after_first.wrapping_add(after_first.wrapping_add(29))
    });
    let expected = (1..13).fold(first_lane, |sum, lane| sum.wrapping_add(seed + 4 * lane));
    let source = format!(
        "function fold(input: &Slice<UInt64>) -> UInt64 effects {{ read(input) }} {{\n\
             let seed = input[0]\n{locals}\
             let mutable i: UInt64 = 0\n\
             while i < 3 {{\n\
                 let first = wrapping_add(v0, 11)\n\
                 v0 = wrapping_add(v0, first)\n\
                 let second = wrapping_add(v0, 29)\n\
                 v0 = wrapping_add(v0, second)\n\
{updates}        i = i + 1\n\
             }}\n\
             {result}\n\
         }}\n\
         function main() -> UInt8 {{\n\
             let input: [UInt64; 1] = [{seed}]\n\
             if fold(&input) == {expected} {{ 0 }} else {{ 1 }}\n\
         }}\n"
    );
    fixture.write("iteration-locals/main.truss", &source);
    let approved = fixture.package("iteration-locals");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&fixture.stage_one(), "iteration-locals");
    closed_check(&bytes, &approved, &program).unwrap();

    let image = linked::pure_image(&bytes).unwrap();
    let assignments = function_range(&bytes, &approved, &program, "fold")
        .step_by(4)
        .filter(|&offset| scalar_local_destination(word_at(image.text, offset)) == Some(8))
        .collect::<Vec<_>>();
    let [_, second] = assignments.as_slice() else {
        panic!("expected two writes to the shared iteration-local register");
    };
    let changed = resign(&bytes, |text| replace_word(text, *second, 0xaa1f_03e8));
    let error = closed_check(&changed, &approved, &program).unwrap_err();
    assert!(error.contains("return or trap differs"), "{error}");
}

#[test]
fn checks_direct_framed_expression_destinations_and_retained_traps() {
    let fixture = Fixture::new();
    fixture.write(
        "final-destination/package.truss",
        r#"package "final-destination" {}"#,
    );
    let expected = 22u32.wrapping_add(5 ^ 12u32.rotate_right(7) ^ 22u32.rotate_right(7));
    let source = format!(
        r#"
function rotate32(value: UInt32, amount: UInt64) -> UInt32 {{
    bitwise_or(shift_right(value, amount), shift_left(value, 32 - amount))
}}
function accumulate(values: &Slice<UInt32>, seed: UInt32, rounds: UInt64) -> UInt32
    effects {{ read(values) }}
{{
    let mutable i: UInt64 = 0
    let mutable value = seed
    let mutable mask: UInt32 = 5
    while i < rounds {{
        let item = values[i]
        value = (value + item) + item
        mask = bitwise_xor(mask, rotate32(value, 7))
        i = i + 1
    }}
    wrapping_add(value, mask)
}}
function main() -> UInt8 {{
    let input: [UInt32; 2] = [1, 5]
    if accumulate(&input, 10, 2) == {expected} {{ 0 }} else {{ 1 }}
}}
"#
    );
    fixture.write("final-destination/main.truss", &source);
    let package = fixture.package("final-destination");
    let program = package.elaborate().unwrap();
    validate_source(&program);
    let compiler = fixture.stage_one();
    let bytes = fixture.build(&compiler, "final-destination");
    closed_check(&bytes, &package, &program).unwrap();

    let (image, ranges) = artifact::read_image(&bytes, package.lock_id, package.source_id).unwrap();
    let linked = verify_image::bind(&image, &program, &ranges).unwrap();
    let function = program
        .functions
        .iter()
        .position(|function| function.name == "accumulate")
        .unwrap();
    let body = linked.ranges[&function].clone();
    let [call] = linked.calls[&function].as_slice() else {
        panic!("expected one inline rotate")
    };
    let rotate = call.rotate.expect("expected the shifted XOR");
    let promoted = |register| matches!(register, 4..=8 | 19..=28);
    assert!(promoted(rotate.destination));
    assert_eq!(rotate.xor_with, Some(rotate.destination));
    let load = body
        .clone()
        .step_by(4)
        .find(|&at| {
            let word = word_at(image.text, at);
            word & 0xffe0_fc00 == 0xb860_7800 && promoted((word & 31) as u8)
        })
        .expect("expected a checked indexed load directly into its promoted local");
    let addition = (load + 4..body.start + call.offset)
        .step_by(4)
        .find(|&at| {
            let word = word_at(image.text, at);
            word & 0xffe0_fc00 == 0xab00_0000 && word & 31 == u32::from(rotate.source)
        })
        .expect("expected a checked sum directly into its promoted local");
    assert!(addition < body.start + call.offset);
    for at in [load, addition, body.start + call.offset] {
        let changed = resign(&bytes, |text| {
            let word = word_at(text, at);
            replace_word(text, at, (word & !31) | 11);
        });
        assert!(closed_check(&changed, &package, &program).is_err());
    }
    for invalid in [
        "accumulate(&input, 10, 3)",
        "accumulate(&input, 4294967294, 2)",
    ] {
        fixture.write(
            "final-destination/main.truss",
            &source.replace("accumulate(&input, 10, 2)", invalid),
        );
        let package = fixture.package("final-destination");
        let program = package.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "final-destination");
        assert_eq!(
            Command::new(&executable).status().unwrap().signal(),
            Some(5)
        );
        closed_check(&fs::read(executable).unwrap(), &package, &program).unwrap();
    }
}

#[test]
fn checks_masked_arithmetic_bounds_and_retains_unproved_overflow() {
    let fixture = Fixture::new();
    fixture.write("masked-range/package.truss", "package \"masked-range\" {}");
    let source = r#"
function key(input: &Slice<UInt64>, seed: UInt64) -> UInt64 effects { read(input) } {
    let value = 8 * ((input[0] + seed) modulo 1024) + 1
    value
}
function plus(value: UInt64) -> UInt64 {
    let adjusted = (value modulo 1024) + 1
    adjusted
}
function displaced(input: &Slice<UInt8>) -> UInt64 effects { read(input) } {
    let offset = UInt64(input[0]) * 17
    offset
}
function main() -> UInt8 {
    let input: [UInt64; 1] = [18446744073709551612]
    let bytes: [UInt8; 1] = [8]
    if key(&input, 3) == 8185 and plus(0) == 1 and displaced(&bytes) == 136 { 0 } else { 1 }
}
"#;
    let compiler = fixture.stage_one();
    let build = |source: &str| {
        fixture.write("masked-range/main.truss", source);
        let loaded = fixture.package("masked-range");
        let program = loaded.elaborate().unwrap();
        validate_source(&program);
        let image = fixture.build_image(&compiler, "masked-range");
        let status = Command::new(&image).status().unwrap();
        (fs::read(image).unwrap(), status, loaded, program)
    };

    let (bytes, status, loaded, program) = build(source);
    assert!(status.success());
    closed_check(&bytes, &loaded, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let range = function_range(&bytes, &loaded, &program, "key");
    let at = range
        .clone()
        .step_by(4)
        .find(|&at| {
            crate::native_modulo::decode_low_mask(word_at(image.text, at))
                .is_some_and(|mask| mask.bits == 10 && mask.shift == 3)
        })
        .expect("expected the power-of-two remainder and scale in one instruction");
    assert!(
        range
            .clone()
            .step_by(4)
            .take_while(|&offset| offset < at)
            .any(|offset| word_at(image.text, offset) & 0xffe0_fc00 == 0xab00_0000)
    );
    let words = range
        .clone()
        .step_by(4)
        .filter(|&offset| offset > at)
        .map(|offset| word_at(image.text, offset))
        .collect::<Vec<_>>();
    assert!(words.iter().all(|word| word & 0xffff_fc00 != 0xd37d_f000)); // No separate LSL #3.
    assert!(words.iter().all(|word| word & 0xffe0_fc00 != 0x9b00_7c00));
    assert!(words.iter().any(|word| word & 0xffff_fc00 == 0x9100_0400));
    assert!(
        words
            .iter()
            .all(|word| word & 0xffe0_fc00 != 0x9bc0_7c00 && word & 0xff00_0000 != 0xb100_0000)
    );

    let wider = resign(&bytes, |text| {
        // Widen the remainder from ten to eleven bits.
        replace_word(text, at, word_at(text, at) + 1024);
    });
    assert!(
        closed_check(&wider, &loaded, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );
    let different_scale = resign(&bytes, |text| {
        replace_word(text, at, word_at(text, at) - 65536);
    });
    assert!(
        closed_check(&different_scale, &loaded, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );

    let plus = program
        .functions
        .iter()
        .position(|function| function.name == "plus")
        .unwrap();
    let verify_plus = |bytes: &[u8]| {
        let (image, ranges) = artifact::read_image(bytes, loaded.lock_id, loaded.source_id)?;
        let linked = verify_image::bind(&image, &program, &ranges)?;
        verify_image::verify_scalar_scope(&image, &program, &linked, |id| id == plus)
    };
    verify_plus(&bytes).unwrap();
    let symbolic_mask = function_range(&bytes, &loaded, &program, "plus")
        .step_by(4)
        .find(|&at| crate::native_modulo::decode_low_mask(word_at(image.text, at)).is_some())
        .unwrap();
    let symbolically_wrong = resign(&bytes, |text| {
        replace_word(text, symbolic_mask, word_at(text, symbolic_mask) + 1024);
    });
    closed_check(&symbolically_wrong, &loaded, &program).unwrap();
    assert!(
        verify_plus(&symbolically_wrong)
            .unwrap_err()
            .contains("native return value differs")
    );

    let displaced = program
        .functions
        .iter()
        .position(|function| function.name == "displaced")
        .unwrap();
    let shifted_add = function_range(&bytes, &loaded, &program, "displaced")
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0x8b00_1000)
        .expect("expected ADD with a four-bit left shift");
    let verify_displaced = |bytes: &[u8]| {
        let (image, ranges) = artifact::read_image(bytes, loaded.lock_id, loaded.source_id)?;
        let linked = verify_image::bind(&image, &program, &ranges)?;
        crate::native_validate::memory::verify_linked_slice(
            &image, &program, displaced, &linked, None,
        )
    };
    verify_displaced(&bytes).unwrap();
    let wrong_factor = resign(&bytes, |text| {
        replace_word(text, shifted_add, word_at(text, shifted_add) + 1024);
    });
    assert!(closed_check(&wrong_factor, &loaded, &program).is_err());
    assert!(verify_displaced(&wrong_factor).is_err());

    let overflow = source.replace("key(&input, 3)", "key(&input, 4)");
    let (bytes, status, loaded, program) = build(&overflow);
    assert_eq!(status.signal(), Some(5));
    closed_check(&bytes, &loaded, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    let range = function_range(&bytes, &loaded, &program, "key");
    let guard = range
        .step_by(4)
        .find(|&at| word_at(image.text, at) & 0xffe0_fc00 == 0xab00_0000)
        .expect("expected the input addition guard")
        + 4;
    assert_eq!(word_at(image.text, guard), 0x5400_0043);
    let skipped = resign(&bytes, |text| replace_word(text, guard, 0x1400_0002));
    assert!(
        closed_check(&skipped, &loaded, &program)
            .unwrap_err()
            .contains("return or trap differs")
    );

    let larger = source.replacen("modulo 1024", "modulo 9223372036854775808", 1);
    let (bytes, status, loaded, program) = build(&larger);
    assert_eq!(status.signal(), Some(5));
    closed_check(&bytes, &loaded, &program).unwrap();
    let image = linked::pure_image(&bytes).unwrap();
    assert!(
        function_range(&bytes, &loaded, &program, "key")
            .step_by(4)
            .any(|at| word_at(image.text, at) & 0xffe0_fc00 == 0x9bc0_7c00)
    );
}

#[test]
fn keeps_a_separate_guard_for_a_different_record_index() {
    let fixture = Fixture::new();
    fixture.write(
        "record-destination/package.truss",
        "package \"record-destination\" {}",
    );
    let source = r#"
record Row { key: UInt64, count: UInt64 }
function copy_next(rows: &mutable Slice<Row>, source_index: UInt64, destination: UInt64) -> Bool
    effects { read(rows), write(rows) }
{
    let mutable remaining: UInt64 = 1
    while remaining > 0 {
        let row = rows[source_index]
        if row.count == 0 or row.key == 7 {
            rows[destination] = Row { key: row.key, count: row.count + 1 }
            return true
        }
        remaining = remaining - 1
    }
    false
}
function main() -> UInt8 effects { host_io } {
    let mutable rows = match allocate<Row>(2) {
        Success(storage) => storage,
        Error(_) => { return 0 },
    }
    defer release_storage(rows)
    if initialize_next(rows, Row { key: 7, count: 4 }) == false { return 3 }
    if initialize_next(rows, Row { key: 9, count: 6 }) == false { return 3 }
    if copy_next(&mutable rows, 0, 1) == false { return 1 }
    if rows[0].count == 4 and rows[1].key == 7 and rows[1].count == 5 { 0 } else { 2 }
}
"#;
    let compiler = fixture.stage_one();
    let build = |source| {
        fixture.write("record-destination/main.truss", source);
        let approved = fixture.package("record-destination");
        let program = approved.elaborate().unwrap();
        validate_source(&program);
        let executable = fixture.build_image(&compiler, "record-destination");
        let status = Command::new(&executable).status().unwrap();
        (fs::read(executable).unwrap(), status, approved, program)
    };
    let verify = |bytes: &[u8], approved: &Loaded, program: &Program| {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            program,
            approved.lock_id,
            approved.source_id,
        )
    };
    let (bytes, status, approved, program) = build(source);
    assert!(status.success());
    assert!(
        verify(&bytes, &approved, &program)
            .unwrap()
            .contains("verified 2 closed linked heap scenarios")
    );
    let scope = |bytes: &[u8], approved: &Loaded, program: &Program| {
        let (image, ranges) =
            artifact::read_scoped_image(bytes, approved.lock_id, approved.source_id).unwrap();
        let linked =
            verify_image::bind_scoped(&image.image, program, &ranges, &image.external_calls)
                .unwrap();
        let id = program
            .functions
            .iter()
            .position(|function| function.name == "copy_next")
            .unwrap();
        linked.ranges[&id].clone()
    };
    let image = linked::scoped_image(&bytes).unwrap().image;
    let body = scope(&bytes, &approved, &program);
    for instruction in [0xeb0b_019f, 0xeb0b_01bf, 0x8b0c_110a, 0x8b0d_110a] {
        assert!(
            body.clone()
                .step_by(4)
                .any(|at| word_at(image.text, at) == instruction),
            "missing independent bounds or address for opcode {instruction:#010x}"
        );
    }
    let site = |word| {
        body.clone()
            .step_by(4)
            .find(|&at| word_at(image.text, at) == word)
            .unwrap()
    };
    let store_address = site(0x8b0d_110a);
    let stale = resign(&bytes, |text| {
        replace_word(text, store_address, 0x8b0c_110a)
    });
    let error = verify(&stale, &approved, &program).unwrap_err();
    assert!(error.contains("typed heap access"), "{error}");

    let guard = site(0xeb0b_01bf) + 4;
    assert_eq!(word_at(image.text, guard), 0x5400_0043);
    let reversed = resign(&bytes, |text| replace_word(text, guard, 0x5400_0042));
    assert!(verify(&reversed, &approved, &program).is_err());

    let outside = source.replace(
        "copy_next(&mutable rows, 0, 1)",
        "copy_next(&mutable rows, 0, 2)",
    );
    let (_, status, _, _) = build(&outside);
    assert_eq!(status.signal(), Some(5));
}

#[test]
fn reuses_saved_registers_for_early_incoming_slice_words() {
    let fixture = Fixture::new();
    fixture.write(
        "early-incoming/package.truss",
        "package \"early-incoming\" {}",
    );
    let locals = (0..9)
        .map(|lane| format!("    let mutable v{lane} = wrapping_add(sum, {lane})\n"))
        .collect::<String>();
    let updates = (0..9)
        .map(|lane| format!("        v{lane} = wrapping_add(v{lane}, {})\n", lane + 1))
        .collect::<String>();
    let result = (1..9).fold("v0".to_owned(), |sum, lane| {
        format!("wrapping_add({sum}, v{lane})")
    });
    let expected = (0..9_u64)
        .map(|lane| 144 + lane + 3 * (lane + 1))
        .sum::<u64>();
    let source = format!(
        "function fold(schedule: &Slice<UInt64>, block: &Slice<UInt64>) -> UInt64\n\
             effects {{ read(schedule), read(block) }} {{\n\
             let mutable sum: UInt64 = 0\n\
             let mutable i: UInt64 = 0\n\
             while i < 3 {{\n\
                 sum = wrapping_add(sum, wrapping_add(schedule[i], block[i]))\n\
                 sum = wrapping_add(sum, schedule[i])\n\
                 sum = wrapping_add(sum, block[i])\n\
                 i = i + 1\n\
             }}\n{locals}\
             i = 0\n\
             while i < 3 {{\n{updates}\
                 i = i + 1\n\
             }}\n\
             {result}\n\
         }}\n\
         function main() -> UInt8 {{\n\
             let schedule: [UInt64; 3] = [2, 3, 7]\n\
             let block: [UInt64; 3] = [11, 19, 30]\n\
             if fold(&schedule, &block) == {expected} {{ 0 }} else {{ 1 }}\n\
         }}\n"
    );
    fixture.write("early-incoming/main.truss", &source);
    let approved = fixture.package("early-incoming");
    let program = approved.elaborate().unwrap();
    validate_source(&program);
    let bytes = fixture.build(&fixture.stage_one(), "early-incoming");
    closed_check(&bytes, &approved, &program).unwrap();

    let image = linked::pure_image(&bytes).unwrap();
    let body = function_range(&bytes, &approved, &program, "fold");
    let early = body
        .clone()
        .step_by(4)
        .take(28)
        .find(|&at| {
            let word = word_at(image.text, at);
            word & !31 == 0xaa02_03e0 && (19..=28).contains(&(word & 31))
        })
        .expect("the incoming block base is retained in a saved register");
    let saved = word_at(image.text, early) & 31;
    assert!(
        (early + 4..body.end)
            .step_by(4)
            .any(|at| scalar_local_destination(word_at(image.text, at)) == Some(saved)),
        "a local later uses the same saved register"
    );
    let wrong_block = resign(&bytes, |text| {
        replace_word(text, early, 0xaa00_03e0 | saved)
    });
    assert!(closed_check(&wrong_block, &approved, &program).is_err());
}

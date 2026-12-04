#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

use truss::digest::sha256;

#[path = "support/package_lock.rs"]
mod package_lock;

const ENGINE_FILE: &str = "libtruss-tls-engine.dylib";
const ENGINE_PATH: &str = "@loader_path/libtruss-tls-engine.dylib";
const SECURITY: &str = "/System/Library/Frameworks/Security.framework/Versions/A/Security";
const FOUNDATION: &str =
    "/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation";

struct Bundle(PathBuf);

impl Bundle {
    fn empty() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "truss-native-verify-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&path).unwrap();
        let bundle = Self(path);
        fs::write(
            bundle.path("package.lock"),
            b"truss-bootstrap-lock-v2\ntarget aarch64-apple-darwin\npackage native-fixture\n",
        )
        .unwrap();
        bundle
    }

    fn new() -> Self {
        let bundle = Self::empty();
        bundle.write_image(ENGINE_FILE, Some(ENGINE_PATH), &[SECURITY, FOUNDATION]);
        bundle.write_image("candidate", None, &[ENGINE_PATH]);
        bundle.pin_engine();
        bundle
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn pin_engine(&self) {
        let hash = |name| sha256(&fs::read(self.path(name)).unwrap());
        let text = format!(
            "truss-native-tls-engine-lock-v1\ntarget aarch64-apple-darwin\nbackend rustls\n\
             package-lock {}\nlibtruss-tls-engine.dylib {}\n",
            hash("package.lock"),
            hash(ENGINE_FILE),
        );
        fs::write(self.path("package.native.lock"), text).unwrap();
    }

    fn write_image(&self, name: &str, id: Option<&str>, dependencies: &[&str]) {
        let mut commands = Vec::new();
        let mut platform = command(0x32, 24);
        platform[8..12].copy_from_slice(&1_u32.to_le_bytes());
        commands.push(platform);
        commands.push(command(0x1d, 16));
        if let Some(id) = id {
            commands.push(name_command(0xd, 24, id));
        } else {
            commands.push(name_command(0xe, 12, "/usr/lib/dyld"));
            commands.push(command(0x80000028, 24));
        }
        commands.push(name_command(0xc, 24, "/usr/lib/libSystem.B.dylib"));
        commands.extend(dependencies.iter().map(|name| name_command(0xc, 24, name)));
        let size: u32 = commands.iter().map(|command| command.len() as u32).sum();
        let mut bytes = [
            0xfeed_facf_u32,
            0x0100_000c,
            0,
            if id.is_some() { 6 } else { 2 },
            commands.len() as u32,
            size,
            0x80,
            0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        bytes.extend(commands.into_iter().flatten());
        fs::write(self.path(name), bytes).unwrap();
    }
}

impl Drop for Bundle {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn command(kind: u32, size: usize) -> Vec<u8> {
    let mut result = vec![0; size];
    result[..4].copy_from_slice(&kind.to_le_bytes());
    result[4..8].copy_from_slice(&(size as u32).to_le_bytes());
    result
}

fn name_command(kind: u32, offset: usize, name: &str) -> Vec<u8> {
    let mut result = command(kind, (offset + name.len() + 1).next_multiple_of(8));
    result[8..12].copy_from_slice(&(offset as u32).to_le_bytes());
    result[offset..offset + name.len()].copy_from_slice(name.as_bytes());
    result
}

fn verify(directory: &Path, image: Option<&str>) -> Output {
    Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("verify-native")
        .arg(directory)
        .args(image)
        .output()
        .unwrap()
}

fn rejected(bundle: &Bundle, image: Option<&str>, expected: &str) {
    let output = verify(&bundle.0, image);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8(output.stderr).unwrap(),
        format!("truss: {expected}\n")
    );
}

fn package(bundle: &Bundle, source: &str) -> PathBuf {
    let root = bundle.path("package");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("package.truss"),
        "package \"native-fixture\" {}\n",
    )
    .unwrap();
    fs::write(root.join("main.truss"), source).unwrap();
    freeze_package(&root, bundle);
    root
}

fn freeze_package(root: &Path, bundle: &Bundle) {
    let lock = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("lock")
        .arg(root)
        .arg("--offline")
        .output()
        .unwrap();
    assert!(lock.status.success(), "{lock:?}");
    fs::copy(root.join("package.lock"), bundle.path("package.lock")).unwrap();
    bundle.pin_engine();
}

fn engine_package(bundle: &Bundle) -> PathBuf {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture = checkout.join("library/network/tls-stream/engine/backend/tests/loopback");
    let root = bundle.path("package");
    fs::create_dir(&root).unwrap();
    for file in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    let fetched = Command::new(env!("CARGO_BIN_EXE_truss"))
        .env("TRUSS_LIBRARY_ROOT", &checkout)
        .args(["fetch", "--offline", "--locked"])
        .arg(&root)
        .output()
        .unwrap();
    assert!(fetched.status.success(), "{fetched:?}");
    fs::write(
        bundle.path("package.lock"),
        package_lock::project(&root, "aarch64-apple-darwin"),
    )
    .unwrap();
    bundle.pin_engine();
    root
}

fn build_native(root: &Path, bundle: &Bundle, name: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("build-native")
        .arg(root)
        .arg(&bundle.0)
        .arg(name)
        .output()
        .unwrap()
}

#[test]
fn native_build_requires_approval_and_emits_a_closed_image() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let destination = bundle.path("stock-probe");
    let ordinary = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("build")
        .arg(&root)
        .args(["--offline", "-o"])
        .arg(&destination)
        .output()
        .unwrap();
    assert_eq!(ordinary.status.code(), Some(1));
    assert!(
        String::from_utf8(ordinary.stderr)
            .unwrap()
            .contains("Rustls native import requires truss build-native")
    );
    assert!(!destination.exists());

    let opted_in = build_native(&root, &bundle, "stock-probe");
    assert!(opted_in.status.success(), "{opted_in:?}");
    assert!(destination.is_file());
    let report = String::from_utf8(opted_in.stdout).unwrap();
    assert!(report.contains(&format!(
        "native-lock-sha256 {}",
        sha256(&fs::read(bundle.path("package.native.lock")).unwrap()),
    )));
    assert!(report.contains(&format!(
        "image-sha256 {}",
        sha256(&fs::read(&destination).unwrap()),
    )));
    let verified = verify(&bundle.0, Some("stock-probe"));
    assert!(verified.status.success(), "{verified:?}");
}

#[test]
fn native_build_rejects_a_different_package_lock_and_protects_bundle_inputs() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let protected = build_native(&root, &bundle, "LIBTRUSS-TLS-ENGINE.DYLIB");
    assert_eq!(protected.status.code(), Some(1));
    assert!(
        String::from_utf8(protected.stderr)
            .unwrap()
            .contains("reserved bundle file")
    );

    fs::write(bundle.path("package.lock"), "unrelated selected graph\n").unwrap();
    bundle.pin_engine();
    let mismatch = build_native(&root, &bundle, "stock-probe");
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(
        String::from_utf8(mismatch.stderr)
            .unwrap()
            .contains("bundle package lock differs from the selected build lock")
    );
    assert!(!bundle.path("stock-probe").exists());
}

#[test]
fn native_staging_requires_the_approved_tls_provider_binding() {
    let bundle = Bundle::new();
    let root = package(&bundle, "function main() -> UInt8 { 0 }\n");
    let destination = bundle.path("published-backend");
    let output = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("stage-native")
        .arg(root)
        .arg(&bundle.0)
        .arg(&destination)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        error.contains("package must bind the approved Rustls TLS provider"),
        "{error}"
    );
    assert!(!destination.exists());
}

#[test]
fn verify_native_bound_requires_the_exact_embedded_lock_digest() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let check = |image: &str| {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .args(["verify-native", "--bound"])
            .arg(&bundle.0)
            .arg(image)
            .output()
            .unwrap()
    };
    let historical = check("candidate");
    assert_eq!(historical.status.code(), Some(1));
    let error = String::from_utf8(historical.stderr).unwrap();
    assert!(
        error.contains("executable has no embedded native lock identity"),
        "{error}"
    );

    let built = build_native(&root, &bundle, "bound-probe");
    assert!(built.status.success(), "{built:?}");
    let original = check("bound-probe");
    assert!(original.status.success(), "{original:?}");
    let lock_id = sha256(&fs::read(bundle.path("package.native.lock")).unwrap());
    assert!(
        String::from_utf8(original.stdout)
            .unwrap()
            .contains(&format!("image-native-lock-sha256 {lock_id}"))
    );

    let engine = bundle.path(ENGINE_FILE);
    let mut changed = fs::read(&engine).unwrap();
    changed.push(0);
    fs::write(engine, changed).unwrap();
    bundle.pin_engine();
    assert!(verify(&bundle.0, None).status.success());
    let mismatch = check("bound-probe");
    assert_eq!(mismatch.status.code(), Some(1));
    let error = String::from_utf8(mismatch.stderr).unwrap();
    assert!(
        error.contains("executable native lock identity differs from the staged native lock"),
        "{error}"
    );
    assert_eq!(
        verify(&bundle.0, Some("bound-probe")).status.code(),
        Some(1)
    );
}

#[test]
fn ordinary_images_have_no_native_lock_footer() {
    let bundle = Bundle::new();
    let root = package(&bundle, "function main() -> UInt8 { 0 }\n");
    let output = bundle.path("ordinary");
    let built = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("build")
        .arg(&root)
        .args(["--offline", "--locked", "-o"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let bytes = fs::read(&output).unwrap();
    assert!(!bytes.windows(8).any(|bytes| bytes == b"TRUSSN\0\x01"));
    let engine_path = ENGINE_PATH.as_bytes();
    assert!(
        !bytes
            .windows(engine_path.len())
            .any(|bytes| bytes == engine_path)
    );
    rejected(
        &bundle,
        Some("ordinary"),
        "executable loader closure differs",
    );
    let native = build_native(&root, &bundle, "unused-native");
    assert_eq!(native.status.code(), Some(1));
    let error = String::from_utf8(native.stderr).unwrap();
    assert!(
        error.contains("native build has no Rustls native imports"),
        "{error}"
    );
    assert!(!bundle.path("unused-native").exists());
}

#[test]
fn coordinated_native_build_rejects_an_unsealed_self_hosted_output() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let compiler = bundle.path("candidate-compiler");
    fs::write(&compiler, "#!/bin/sh\nprintf 'ordinary-image' > \"$3\"\n").unwrap();
    fs::set_permissions(&compiler, fs::Permissions::from_mode(0o755)).unwrap();
    let emitted = Command::new(env!("CARGO_BIN_EXE_truss"))
        .args(["build-native", "--compiler"])
        .arg(compiler)
        .arg(root)
        .arg(&bundle.0)
        .arg("published")
        .output()
        .unwrap();
    assert_eq!(emitted.status.code(), Some(1));
    let error = String::from_utf8(emitted.stderr).unwrap();
    assert!(
        error.contains("self-hosted native candidate has an invalid header"),
        "{error}"
    );
    assert!(!bundle.path("published").exists());
}

#[test]
fn package_bound_verification_rejects_a_different_package_lock() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let verify_package = || {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .args(["verify-native", "--package"])
            .arg(&root)
            .arg(&bundle.0)
            .arg("candidate")
            .output()
            .unwrap()
    };
    let verified = verify_package();
    assert!(verified.status.success(), "{verified:?}");

    fs::write(bundle.path("package.lock"), "other graph\n").unwrap();
    bundle.pin_engine();
    let mismatch = verify_package();
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(
        String::from_utf8(mismatch.stderr)
            .unwrap()
            .contains("bundle package lock differs from the selected build lock")
    );
}

#[test]
fn tls_engine_imports_are_unavailable_to_application_source_and_ordinary_assembly() {
    let bundle = Bundle::new();
    let root = package(
        &bundle,
        "external function raw_close(handle: UInt64) -> () effects { host_io } = \"truss_tls_engine_close\";\n\
         function main() -> UInt8 effects { host_io } { raw_close(0); 0 }\n",
    );
    let result = build_native(&root, &bundle, "raw-close");
    assert_eq!(result.status.code(), Some(1));
    assert!(
        String::from_utf8(result.stderr)
            .unwrap()
            .contains("truss_tls_engine_close is only available in a provider")
    );
    assert!(!bundle.path("raw-close").exists());

    let assembly = bundle.path("probe.s");
    fs::write(
        &assembly,
        ".text\n.globl _main\n_main:\n    bl _truss_tls_engine_close\n    ret\n",
    )
    .unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("assemble")
        .arg(assembly)
        .arg("-o")
        .arg(bundle.path("raw-close"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(
        String::from_utf8(result.stderr)
            .unwrap()
            .contains("Rustls native import requires truss build-native")
    );
    assert!(!bundle.path("raw-close").exists());
}

#[test]
fn rustls_engine_imports_reject_relocked_provider_sources_at_the_same_coordinates() {
    for version in ["1.0.0", "1.1.0"] {
        check_counterfeit_provider_rejected(
            "truss/network/tls-stream/engine/backend",
            "truss/network/tls-stream/engine/backend/rustls",
            version,
            "truss_tls_engine_close",
            "Rustls TLS engine imports require the approved provider definition",
        );
    }
}

fn check_counterfeit_provider_rejected(
    contract_id: &str,
    provider_id: &str,
    version: &str,
    import: &str,
    rejection: &str,
) {
    let bundle = Bundle::new();
    let root = bundle.path("package");
    let contract = root.join(format!("packages/{contract_id}/{version}"));
    let provider = root.join(format!("packages/{provider_id}/{version}"));
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        root.join("package.truss"),
        format!(
            r#"package "counterfeit-provider-check" {{
    requires TlsStream from "{contract_id}" version "{version}"
    bind TlsStream to provider "{provider_id}" version "{version}"
}}
"#
        ),
    )
    .unwrap();
    fs::write(
        root.join("main.truss"),
        "function main() -> UInt8 imports T = TlsStream effects { host_io } { T.probe() }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        format!("package \"{contract_id}\" {{}}\n"),
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        "contract TlsStream { function probe() -> UInt8 effects { host_io } }\n",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        format!("package \"{provider_id}\" {{}}\n"),
    )
    .unwrap();
    fs::write(
        provider.join("provider.truss"),
        format!(
            r#"implementation FakeTls of TlsStream {{
    external function raw_close(handle: UInt64) -> () effects {{ host_io }} = "{import}";
    function probe() -> UInt8 {{ raw_close(0); 0 }}
}}
"#
        ),
    )
    .unwrap();
    freeze_package(&root, &bundle);

    let result = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("check")
        .arg(&root)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains(rejection), "{error}");
}

#[test]
fn verify_native_rejects_retired_openssl_bundle_profile() {
    let bundle = Bundle::new();
    let lock = fs::read_to_string(bundle.path("package.native.lock")).unwrap();
    fs::write(
        bundle.path("package.native.lock"),
        lock.replace("truss-native-tls-engine-lock-v1", "truss-native-lock-v2")
            .replace("backend rustls", "backend openssl-3"),
    )
    .unwrap();
    rejected(
        &bundle,
        None,
        "native dependency lock malformed or unsupported",
    );
}

#[test]
fn installed_launcher_routes_native_commands_without_a_self_hosted_compiler() {
    let bundle = Bundle::new();
    let root = engine_package(&bundle);
    let bin = bundle.path("bin");
    fs::create_dir(&bin).unwrap();
    let launcher = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/truss-cli.sh");
    let installed_launcher = bin.join("truss");
    fs::copy(launcher, &installed_launcher).unwrap();
    fs::set_permissions(&installed_launcher, fs::Permissions::from_mode(0o755)).unwrap();
    symlink(env!("CARGO_BIN_EXE_truss"), bin.join("truss-bootstrap")).unwrap();
    let installed = Command::new(&installed_launcher)
        .arg("verify-native")
        .arg(&bundle.0)
        .arg("candidate")
        .output()
        .unwrap();
    let bootstrap = verify(&bundle.0, Some("candidate"));
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(installed.stdout, bootstrap.stdout);

    let build = Command::new(installed_launcher)
        .arg("build-native")
        .arg(&root)
        .arg(&bundle.0)
        .arg("installed-probe")
        .output()
        .unwrap();
    assert!(build.status.success(), "{build:?}");
    let installed_image = verify(&bundle.0, Some("installed-probe"));
    assert!(installed_image.status.success(), "{installed_image:?}");
}

#[test]
fn verify_native_rejects_wrong_pins_symlinks_and_loader_edges() {
    let bundle = Bundle::new();
    fs::remove_file(bundle.path("package.native.lock")).unwrap();
    rejected(
        &bundle,
        None,
        "native dependency lock missing or unreadable",
    );
    bundle.pin_engine();
    fs::write(bundle.path("package.lock"), b"changed lock").unwrap();
    rejected(&bundle, None, "ordinary package lock digest differs");
    bundle.pin_engine();
    fs::write(bundle.path(ENGINE_FILE), b"changed dylib").unwrap();
    rejected(&bundle, None, "Rustls TLS engine digest differs");
    bundle.write_image(
        ENGINE_FILE,
        Some(ENGINE_PATH),
        &["@loader_path/libother.3.dylib"],
    );
    bundle.pin_engine();
    rejected(&bundle, None, "Rustls TLS engine loader closure differs");
    fs::rename(bundle.path(ENGINE_FILE), bundle.path("redirected")).unwrap();
    symlink("redirected", bundle.path(ENGINE_FILE)).unwrap();
    rejected(&bundle, None, "Rustls TLS engine missing or unreadable");
}

#[test]
fn rustls_engine_bundle_requires_the_exact_engine_closure() {
    let bundle = Bundle::new();
    let output = verify(&bundle.0, Some("candidate"));
    assert!(output.status.success(), "{output:?}");
    assert!(
        String::from_utf8(output.stdout)
            .unwrap()
            .contains("verified rustls native dependency closure")
    );

    let openssl = "@loader_path/libcrypto.3.dylib";
    bundle.write_image("candidate", None, &[ENGINE_PATH, openssl]);
    rejected(
        &bundle,
        Some("candidate"),
        "executable loader closure differs",
    );

    bundle.write_image(
        ENGINE_FILE,
        Some(ENGINE_PATH),
        &[SECURITY, FOUNDATION, openssl],
    );
    rejected(&bundle, None, "Rustls TLS engine digest differs");
    bundle.pin_engine();
    rejected(&bundle, None, "Rustls TLS engine loader closure differs");

    bundle.write_image(ENGINE_FILE, Some(ENGINE_PATH), &[SECURITY]);
    bundle.pin_engine();
    rejected(&bundle, None, "Rustls TLS engine loader closure differs");
}

#[test]
fn verify_native_rejects_an_executable_with_a_different_loader_graph() {
    let bundle = Bundle::new();
    bundle.write_image("candidate", None, &["@loader_path/libcrypto.3.dylib"]);
    rejected(
        &bundle,
        Some("candidate"),
        "executable loader closure differs",
    );
    rejected(
        &bundle,
        Some("../candidate"),
        "invalid executable file name",
    );
}

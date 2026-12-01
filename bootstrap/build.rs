// Copyright Bret Taylor

use std::{env, fs, io, path::Path};

#[allow(dead_code)]
#[path = "src/digest.rs"]
mod digest;

#[allow(dead_code)]
#[path = "src/target.rs"]
mod target;

fn main() -> io::Result<()> {
    let mut input = b"truss-bootstrap-source-build-v1\0".to_vec();
    for path in ["build.rs", "Cargo.toml", "Cargo.lock", "src"] {
        println!("cargo:rerun-if-changed={path}");
        fingerprint(Path::new(path), &mut input)?;
    }
    let cargo_target = env::var("TARGET").expect("Cargo target");
    input.extend_from_slice(cargo_target.as_bytes());
    if let Some(target) = target::Target::parse(cargo_target.as_ref()) {
        println!("cargo:rustc-env=TRUSS_NATIVE_TEST_TARGET={}", target.name());
    }
    println!(
        "cargo:rustc-env=TRUSS_BOOTSTRAP_FINGERPRINT={}",
        digest::sha256(&input)
    );
    Ok(())
}

fn fingerprint(path: &Path, input: &mut Vec<u8>) -> io::Result<()> {
    if path.is_dir() {
        let mut entries = fs::read_dir(path)?
            .map(|entry| entry.map(|entry| entry.path()))
            .collect::<io::Result<Vec<_>>>()?;
        entries.sort_unstable();
        for entry in entries {
            fingerprint(&entry, input)?;
        }
    } else {
        for bytes in [path.as_os_str().as_encoded_bytes(), &fs::read(path)?] {
            input.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            input.extend_from_slice(bytes);
        }
    }
    Ok(())
}

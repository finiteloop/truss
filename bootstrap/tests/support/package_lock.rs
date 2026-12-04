use std::{path::Path, process::Command};

pub(crate) fn project(package: &Path, target: &str) -> Vec<u8> {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let output = Command::new("awk")
        .args(["-v", &format!("target={target}"), "-f"])
        .arg(checkout.join("tools/project-target-lock.awk"))
        .arg(package.join("package.lock"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    output.stdout
}

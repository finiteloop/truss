use std::{fs, path::Path};

#[path = "compiler_package.rs"]
mod compiler_package;

const LINUX_ARM64: &str = "aarch64-unknown-linux-gnu";

pub(crate) const OPEN_THUNK_WORDS: usize = 75;
pub(crate) const OPEN_THUNK_DIGEST: &str =
    "b6dc88a8fcc71502757827f76d072792b0cfdb25eb19b29f23cf907995e7776b";
pub(crate) const PIPE_OPEN_THUNK_BYTES: usize = 5 * 4;
pub(crate) const PIPE_THUNK_BYTES: usize = PIPE_OPEN_THUNK_BYTES + 43 * 4;
pub(crate) const WORKER_THUNK_OFFSETS: [usize; 8] = [0, 32, 48, 60, 72, 84, 128, 168];
pub(crate) const WORKER_THUNK_BYTES: usize = 220;
pub(crate) const ROOTED_THUNK_OFFSETS: [usize; 3] = [0, 108, 144];
pub(crate) const ROOTED_THUNK_BYTES: usize = 176;
pub(crate) const POLL_BATCH_THUNK_BYTES: usize = 24 * 4;

pub(crate) fn stage_clock(destination: &Path) {
    stage_linux(destination, "linux-clock");
}

pub(crate) fn stage_regions(destination: &Path) {
    stage_linux(destination, "linux-regions");
}

pub(crate) fn stage_positioned_io(destination: &Path) {
    let fixture = fixture("linux-positioned-io");
    stage_entry(&fixture, destination);
    for (path, definition) in [
        ("packages/test/positioned-io/1.0.0", "positioned.truss"),
        ("packages/test/positioned-io/host/1.0.0", "host.truss"),
    ] {
        stage_release(&fixture.join(path), &destination.join(path), definition);
    }
}

pub(crate) fn stage_file_metadata(destination: &Path) {
    let fixture = fixture("linux-file-metadata");
    stage_entry(&fixture, destination);
    for (path, definition) in [
        ("packages/test/file-metadata/1.0.0", "metadata.truss"),
        ("packages/test/file-metadata/host/1.0.0", "host.truss"),
    ] {
        stage_release(&fixture.join(path), &destination.join(path), definition);
    }
    compiler_package::copy_dependencies_for_target(destination, LINUX_ARM64);
}

pub(crate) fn stage_file_publication(destination: &Path) {
    stage_linux(destination, "linux-file-publication");
}

pub(crate) fn stage_process_run(destination: &Path) {
    stage_linux(destination, "linux-process-run");
}

pub(crate) fn stage_compiler_files(destination: &Path) {
    stage_entry(&fixture("linux-compiler-files"), destination);
}

pub(crate) fn stage_image_identity(destination: &Path) {
    stage_entry(&fixture("linux-image-identity"), destination);
}

pub(crate) fn stage_files(destination: &Path) {
    stage_linux(destination, "linux-files");
}

pub(crate) fn stage_tcp(destination: &Path) {
    stage_linux(destination, "linux-tcp");
}

pub(crate) fn stage_entropy(destination: &Path) {
    fs::copy(
        fixture("linux-entropy").join("package.truss"),
        destination.join("package.truss"),
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    fs::copy(
        library.join("crypto/random/tests/entropy/main.truss"),
        destination.join("main.truss"),
    )
    .unwrap();
    compiler_package::copy_dependencies_for_target(destination, LINUX_ARM64);
}

pub(crate) fn stage_pipe(destination: &Path) {
    stage_linux(destination, "linux-pipe");
}

pub(crate) fn stage_process_workers(destination: &Path) {
    stage_linux(destination, "linux-process-workers");
}

pub(crate) fn stage_rooted_files(destination: &Path) {
    stage_linux(destination, "linux-rooted-files");
}

pub(crate) fn stage_poll_batch(destination: &Path, linux: bool) {
    let source = fixture("poll-batch");
    stage_entry(&source, destination);
    let store = destination.join("packages/test/poll-batch");
    stage_release(
        &source.join("contract"),
        &store.join("1.0.0"),
        "poll_batch.truss",
    );

    let provider = store.join("host/1.0.0");
    let host = source.join("host");
    fs::create_dir_all(&provider).unwrap();
    fs::copy(host.join("package.truss"), provider.join("package.truss")).unwrap();
    let proof = if linux {
        "package.linux.proof"
    } else {
        "package.darwin.proof"
    };
    fs::copy(host.join(proof), provider.join("package.proof")).unwrap();
    let mut body = fs::read_to_string(host.join("poll_batch_host.truss")).unwrap();
    if linux {
        body = body.replace("\"darwin_poll_batch\"", "\"linux_poll_batch\"");
    }
    fs::write(provider.join("poll_batch_host.truss"), body).unwrap();
}

pub(crate) fn stage_tcp_reactor(destination: &Path, linux: bool) {
    stage_entry(&fixture("tcp-reactor"), destination);
    let target = if linux {
        LINUX_ARM64
    } else {
        "aarch64-apple-darwin"
    };
    compiler_package::copy_dependencies_for_target(destination, target);
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_rooted_files(executable: &Path, parent: &Path) {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let root = parent.join("fixture-root");
    let child = root.join("child");
    fs::create_dir_all(child.join("directory")).unwrap();
    fs::write(child.join("input"), [65, 0, 128, 255]).unwrap();
    fs::write(child.join("published"), b"old").unwrap();
    symlink("child", root.join("dir-link")).unwrap();
    symlink("input", child.join("file-link")).unwrap();

    let output = std::process::Command::new(executable)
        .arg(root)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let published = child.join("published");
    assert_eq!(fs::read(&published).unwrap(), b"root\0ed");
    assert_eq!(
        fs::metadata(published).unwrap().permissions().mode() & 0o777,
        0o600
    );
    for name in ["pending", "input", "file-link"] {
        let error = child.join(name).symlink_metadata().unwrap_err();
        assert_eq!(
            error.kind(),
            std::io::ErrorKind::NotFound,
            "{name}: {error}"
        );
    }
}

pub(crate) fn stage_raw_stable_pread(destination: &Path) {
    let store = destination.join("packages/truss");
    let provider = store.join("io/files/local/1.0.0");
    let source = provider.join("linux/linux_files.truss");
    let body = fs::read_to_string(&source).unwrap();
    fs::write(
        source,
        body.replace("\"linux_stable_read_at\"", "\"file_read_at\""),
    )
    .unwrap();
    fs::remove_file(provider.join("linux/package.proof")).unwrap();

    // Author fresh evidence for the altered provider. Check must fail at the
    // target boundary rather than reject its pin or old proof as stale.
    for (path, definition) in [
        ("io/files/1.0.0", "files.truss"),
        ("memory/bytes/1.0.0", "bytes.truss"),
        ("memory/bytes/inline/1.0.0", "inline_bytes.truss"),
    ] {
        stage_release(
            &store.join(path),
            &provider.join("packages/truss").join(path),
            definition,
        );
    }
    for args in [&["lock", "--offline"][..], &["proof", "update"]] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&provider)
            .args(args)
            .args(["--target", LINUX_ARM64])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_files(executable: &Path, directory: &Path) {
    use std::os::unix::fs::PermissionsExt;

    let run = std::process::Command::new(executable)
        .current_dir(directory)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(42), "{run:?}");
    let result = directory.join("files-fixture/result");
    assert_eq!(fs::read(&result).unwrap(), b"sou");
    assert_eq!(
        fs::metadata(result).unwrap().permissions().mode() & 0o777,
        0o755
    );
    assert!(!directory.join("files-fixture/stage-000001").exists());
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_image_identity(executable: &Path) {
    let bytes = fs::read(executable).unwrap();
    let run = std::process::Command::new(executable).output().unwrap();
    assert_eq!(run.status.code(), Some(42), "{run:?}");
    assert_eq!(run.stdout, bytes[bytes.len() - 16..]);
    assert!(run.stderr.is_empty());
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_compiler_files(executable: &Path, directory: &Path) {
    use std::io::Read;
    use std::process::{Command, Stdio};

    let target = directory.join("canonical-target");
    fs::create_dir(&target).unwrap();
    fs::write(target.join("child"), []).unwrap();
    fs::create_dir(directory.join("ambiguous (deleted)")).unwrap();
    std::os::unix::fs::symlink("canonical-target", directory.join("canonical-alias")).unwrap();

    let held = fs::File::open(target).unwrap();
    held.lock().unwrap();
    let mut child = Command::new(executable)
        .current_dir(directory)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut ready = [0];
    child
        .stdout
        .as_mut()
        .unwrap()
        .read_exact(&mut ready)
        .unwrap();
    assert_eq!(ready, *b"R");
    std::thread::sleep(std::time::Duration::from_millis(40));
    assert!(child.try_wait().unwrap().is_none());
    held.unlock().unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(42));
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_process_run(executable: &Path, directory: &Path) {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let mut child = Command::new(executable)
        .current_dir(directory)
        .env("TRUSS_LINUX_RUN_TOKEN", "inherited")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(b"input\n").unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(42), "{output:?}");
    assert_eq!(output.stdout, b"out");
    assert_eq!(output.stderr, b"err");
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn check_file_publication(destination: &Path) {
    use std::os::unix::fs::PermissionsExt;
    for (name, content, mode) in [
        ("result", b'y', 0o755),
        ("data", b'd', 0o644),
        (".truss-tmp-01", b'p', 0o600),
        (".truss-tmp-00", b'z', 0o600),
    ] {
        let path = destination.join("publication").join(name);
        assert_eq!(fs::read(&path).unwrap(), [content]);
        let actual = fs::metadata(path).unwrap().permissions().mode() & 0o777;
        if mode == 0o600 {
            assert_eq!(actual & !mode, 0);
        } else {
            assert_eq!(actual, mode);
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub(crate) fn prepare_file_metadata(destination: &Path) {
    fs::write(destination.join("metadata.bin"), [11, 22, 33, 44, 55, 66]).unwrap();
    fs::write(destination.join("metadata-empty"), []).unwrap();
    fs::create_dir(destination.join("metadata-dir")).unwrap();
    fs::write(destination.join("metadata-dir/file"), []).unwrap();
    std::os::unix::fs::symlink("metadata.bin", destination.join("metadata-link")).unwrap();
}

fn fixture(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

fn stage_linux(destination: &Path, name: &str) {
    stage_entry(&fixture(name), destination);
    compiler_package::copy_dependencies_for_target(destination, LINUX_ARM64);
}

fn stage_entry(source: &Path, destination: &Path) {
    for name in ["package.truss", "main.truss"] {
        fs::copy(source.join(name), destination.join(name)).unwrap();
    }
}

fn stage_release(source: &Path, release: &Path, definition: &str) {
    fs::create_dir_all(release).unwrap();
    for name in ["package.truss", "package.proof", definition] {
        fs::copy(source.join(name), release.join(name)).unwrap();
    }
}

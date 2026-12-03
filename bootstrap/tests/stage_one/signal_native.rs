use super::*;
use std::{
    io::{BufRead, BufReader},
    process::{Child, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

#[test]
fn both_compilers_observe_and_restore_shutdown_signals() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/signal");
    let compilers = [bootstrap, stage.as_path()];
    for (platform, target, test_path, lock) in [
        ("darwin", "aarch64-apple-darwin", "child", "package.lock"),
        (
            "linux",
            "aarch64-unknown-linux-gnu",
            "linux-child",
            "package.aarch64-unknown-linux-gnu.lock",
        ),
    ] {
        let package = fixture.0.join(platform);
        fs::create_dir(&package).unwrap();
        let test = source.join("tests").join(test_path);
        for item in ["package.truss", lock] {
            fs::copy(test.join(item), package.join(item)).unwrap();
        }
        fs::copy(
            source.join("tests/child/main.truss"),
            package.join("main.truss"),
        )
        .unwrap();
        compiler_package::copy_dependencies_for_target(&package, target);
        for (name, compiler) in ["bootstrap", "self-hosted"].into_iter().zip(compilers) {
            let image = package.join(name);
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["build", "--offline", "--locked", "--target", target, "-o"])
                    .arg(&image),
            ));
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["check", "--replay-only", "--target", target]),
            ));
            if platform == "darwin" {
                exercise_child(&image);
            }
        }
        if platform == "darwin" {
            let image = package.join("self-hosted");
            let audit = succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            ));
            let audit = String::from_utf8(audit).unwrap();
            for assumption in [
                "darwin.libSystem.pthread_sigmask.selected-thread-mask.v1",
                "darwin.libSystem.sigwait.selected-pending-signal.v1",
            ] {
                assert!(audit.contains(assumption), "{audit}");
            }
        } else {
            audit_linux_signals(&package, target);
        }
    }
}

struct SignalChild(Child);

impl Drop for SignalChild {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn exercise_child(image: &Path) {
    let child = Command::new(image)
        .env_clear()
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut child = SignalChild(child);
    let stdout = child.0.stdout.take().unwrap();
    let (send, events) = mpsc::channel();
    let reader = thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            if send.send(line).is_err() {
                break;
            }
        }
    });
    let timeout = Duration::from_secs(5);
    let expect = |message| {
        assert_eq!(
            events.recv_timeout(timeout).unwrap().unwrap(),
            message,
            "{}",
            image.display()
        );
    };
    expect("ready");
    let pid = child.0.id().to_string();
    for (signal, response) in [
        ("-INT", "interrupt"),
        ("-INT", "interrupt"),
        ("-TERM", "termination"),
    ] {
        succeed(bounded_output_for(
            Command::new("/bin/kill").args([signal, &pid]),
            timeout,
        ));
        expect(response);
    }
    expect("restored");
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.0.try_wait().unwrap() {
            assert!(status.success(), "{status}");
            break;
        }
        assert!(Instant::now() < deadline, "signal fixture did not exit");
        thread::sleep(Duration::from_millis(5));
    }
    reader.join().unwrap();
    assert!(events.try_recv().is_err());
}

fn audit_linux_signals(package: &Path, target: &str) {
    let verify = |image: &Path| {
        provider_cli(
            package,
            "verify",
            &[
                "--target".as_ref(),
                target.as_ref(),
                "--image".as_ref(),
                image.as_os_str(),
            ],
        )
    };
    let image = package.join("bootstrap");
    let audit = String::from_utf8(succeed(verify(&image))).unwrap();
    assert!(
        audit.contains("checked signal mask and selection links and thunks"),
        "{audit}"
    );

    let mut bytes = fs::read(&image).unwrap();
    let prefix = [
        0xaa01_03e9_u32, // Save the output address.
        0xa9bf_7fff,     // Push the zero timeout.
        0xd280_0001,     // Omit siginfo.
        0x9100_03e2,     // Pass the timeout address.
        0xd280_0103,     // Use the kernel sigset size.
        0xd280_1128,     // Call rt_sigtimedwait.
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let mut sites = bytes
        .windows(prefix.len())
        .enumerate()
        .filter_map(|(index, window)| (window == prefix).then_some(index));
    let at = sites.next().unwrap();
    assert!(sites.next().is_none());
    bytes[at + prefix.len() - 4] ^= 1;
    let altered = package.join("altered-signal-thunk");
    fs::write(&altered, bytes).unwrap();
    assert_rejected(
        &verify(&altered),
        &["signal mask and selection thunk changed"],
    );
}

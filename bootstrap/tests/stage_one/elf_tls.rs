use super::*;
use std::os::unix::fs::PermissionsExt;
use truss::digest::sha256;

#[test]
fn self_hosted_amd64_rustls_candidate_binds_only_the_engine() {
    rustls_candidate_binds_only_the_engine("x86_64-unknown-linux-gnu", 62, 6);
}

#[test]
fn self_hosted_arm64_rustls_candidate_binds_only_the_engine() {
    rustls_candidate_binds_only_the_engine("aarch64-unknown-linux-gnu", 183, 1025);
}

fn rustls_candidate_binds_only_the_engine(target: &str, machine: u16, glob_dat: u64) {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("library/network/tls-stream/engine/backend/tests/loopback");
    let package = fixture.0.join("engine");
    let lock_name = format!("package.{target}.lock");
    fs::create_dir_all(&package).unwrap();
    for file in ["package.truss", "main.truss", &lock_name] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies_for_target(&package, target);
    let output = fixture.0.join("engine-candidate");
    let candidate = |engine, replay| {
        let mut command = Command::new(&compiler);
        if machine == 62 {
            command.args([
                "linux-amd64-native-candidate",
                if engine { "tls-engine" } else { "tls13" },
            ]);
        } else {
            command.arg(if engine {
                "linux-tls-engine-candidate"
            } else {
                "linux-tls13-candidate"
            });
        };
        command.arg(&package).arg(&output);
        if replay {
            command.arg("--replay-only");
        }
        bounded_output(&mut command)
    };
    succeed(candidate(true, false));
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o111,
        0
    );

    let image = fs::read(&output).unwrap();
    assert_eq!(&image[18..20], &machine.to_le_bytes());
    let double = |at| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    let data = double(64 + 3 * 56 + 8) as usize;
    let imports = b"\0truss_tls_engine_open\0truss_tls_engine_call\0truss_tls_engine_close\0$ORIGIN/libtruss_tls_engine.so.1\0$ORIGIN\0";
    assert_eq!(&image[data + 0x100..data + 0x100 + imports.len()], imports);
    assert_eq!(double(data + 16 * 8 + 8), 3 * 24);
    for index in 0..3 {
        let at = data + 0x660 + index * 24;
        assert_eq!(
            double(at),
            0x400000 + data as u64 + 0x800 + 8 * index as u64
        );
        assert_eq!(double(at + 8), (((index + 1) as u64) << 32) | glob_dat);
    }
    assert_eq!(&image[data + 0x900..data + 0x920], &[0; 32]);
    assert_eq!(&image[data + 0x940..data + 0x960], &[0; 32]);
    let lock = fs::read(package.join(lock_name)).unwrap();
    assert_eq!(&image[data + 0x920..data + 0x940], sha256(&lock).as_bytes());

    succeed(candidate(true, true));
    assert_eq!(fs::read(&output).unwrap(), image);
    let rejected = candidate(false, false);
    assert!(!rejected.status.success());
    assert_eq!(fs::read(&output).unwrap(), image);
}

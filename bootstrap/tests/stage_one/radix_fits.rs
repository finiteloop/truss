use super::*;

const QUOTIENT: &str = include_str!("../fixtures/radix-fits/quotient.truss");
const CUTOFFS: &str = include_str!("../fixtures/radix-fits/cutoffs.truss");
const GUARDED: &str = include_str!("../fixtures/radix-fits/guarded.truss");

fn run(compiler: &Path, package: &Path, args: &[&str]) -> Output {
    bounded_output(
        Command::new(compiler)
            .current_dir(package)
            .env("PATH", "/nonexistent")
            .args(args),
    )
}

fn offline_source(compiler: &Path, package: &Path, source: &str) {
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(run(compiler, package, &["lock"]));
}

fn accept_source(compiler: &Path, package: &Path, source: &str) {
    offline_source(compiler, package, source);
    succeed(run(compiler, package, &["build"]));
    succeed(run(compiler, package, &["check", "--replay-only"]));
    succeed(bounded_output(&mut Command::new(
        package.join("build/aarch64-apple-darwin/radix-fits"),
    )));
}

fn reject_source(compiler: &Path, package: &Path, source: &str) {
    offline_source(compiler, package, source);
    let output = run(compiler, package, &["check"]);
    assert_rejected(&output, &["source verification failed"]);
    assert!(!String::from_utf8_lossy(&output.stderr).contains("budget"));
}

#[test]
fn radix_fits_checks_quotient_transport_and_concrete_cutoffs() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("radix-fits");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"radix-fits\" {}\n").unwrap();

    for compiler in [c0, c1.as_path()] {
        accept_source(compiler, &package, QUOTIENT);
        accept_source(compiler, &package, CUTOFFS);
        accept_source(compiler, &package, GUARDED);

        for source in [
            QUOTIENT
                .replace("requires rank > 0", "requires rank > 1")
                .replace("rank - 1, 10)", "rank - 2, 10)"),
            QUOTIENT.replacen("    value / 10", "    value / 9", 1),
            QUOTIENT.replacen(
                "radix_fits(value, rank, 10)",
                "radix_fits(value, rank, 16)",
                1,
            ),
            CUTOFFS.replace("radix_fits(0, 0, 10)", "radix_fits(1, 0, 10)"),
            CUTOFFS.replace("radix_fits(999, 3, 10)", "radix_fits(1000, 3, 10)"),
            CUTOFFS.replace("9223372036854775807, 63, 2", "9223372036854775808, 63, 2"),
            CUTOFFS.replace(
                "18446744073709551614, 1, 18446744073709551615",
                "18446744073709551615, 1, 18446744073709551615",
            ),
            CUTOFFS.replace(
                "radix_fits(value, 20, 10)",
                "radix_fits(to_natural(18446744073709551615) + 1, 20, 10)",
            ),
            GUARDED.replace(
                "ensures if enabled { radix_fits(result, rank - 1, 10) } else { true }",
                "ensures radix_fits(result, rank - 1, 10)",
            ),
        ] {
            reject_source(compiler, &package, &source);
        }
    }
}

#[test]
fn radix_fits_replays_prior_radix_fold_receipts() {
    let fixture = Fixture::new();
    let package = &fixture.0;
    fs::write(package.join("package.truss"), "package \"fold-steps\" {}\n").unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    offline_source(
        c0,
        package,
        include_str!("../fixtures/radix-fold/steps.truss"),
    );
    let build = package.join("build/aarch64-apple-darwin");
    fs::create_dir_all(&build).unwrap();

    // Both receipts were issued by their own stage at b1af78b, before radix_fits.
    for (compiler, receipt, pin) in [
        (
            c0,
            &include_bytes!("../fixtures/radix-fits/prior-fold-c0.affine")[..],
            "50f2db7d1e93058015689552794d243340a52a1732d5c3c3c83ffb0db770a1aa",
        ),
        (
            c1.as_path(),
            &include_bytes!("../fixtures/radix-fits/prior-fold-c1.affine")[..],
            "13f6cdf436a65aea7189d02f88238c383bd13278f5fe9b7122d3809808c20248",
        ),
    ] {
        assert_eq!(truss::digest::sha256(receipt).to_string(), pin);
        let cache = build.join(".proof-cache");
        fs::write(&cache, receipt).unwrap();
        succeed(run(compiler, package, &["check", "--replay-only"]));
        assert_eq!(fs::read(cache).unwrap(), receipt);
    }
}

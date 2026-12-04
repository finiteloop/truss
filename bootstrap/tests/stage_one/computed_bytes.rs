use super::*;
use truss::digest::sha256;

const MANIFEST: &str =
    include_str!("../../../library/crypto/sha256/tests/authentic-digest/package.truss");
const CLIENT: &str =
    include_str!("../../../library/crypto/sha256/tests/authentic-digest/main.truss");
const SHA256_PROVIDER_SOURCE: &str = "inline_sha256.truss";
const SHA256_REFERENCE_SOURCE: &str = "inline_sha256_definition.truss";

fn author_provider_proof(root: &Path, staged: &Path, source: &str) {
    let author = root.join("packages/.proof-author");
    fs::create_dir(&author).unwrap();
    for file in ["package.truss", source] {
        fs::copy(staged.join(file), author.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&author);
    succeed(provider_cli(&author, "lock", &["--offline".as_ref()]));
    succeed(provider_cli(&author, "proof", &["update".as_ref()]));
    for file in ["package.lock", "package.proof"] {
        fs::copy(author.join(file), staged.join(file)).unwrap();
    }
    fs::remove_dir_all(author).unwrap();
}

fn prepare(root: &Path, alternate: bool) {
    fs::create_dir(root).unwrap();
    let manifest = if alternate {
        MANIFEST.replace("truss/crypto/sha256/inline", "truss/alternate-sha256")
    } else {
        MANIFEST.to_owned()
    };
    fs::write(root.join("package.truss"), manifest).unwrap();
    fs::write(root.join("main.truss"), CLIENT).unwrap();
}

fn stage(root: &Path, alternate: bool) {
    if alternate {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/sha256/inline");
        let provider = root.join("packages/truss/alternate-sha256/1.0.0");
        fs::create_dir_all(&provider).unwrap();
        let manifest = fs::read_to_string(source.join("package.truss")).unwrap();
        fs::write(
            provider.join("package.truss"),
            manifest.replace("truss/crypto/sha256/inline", "truss/alternate-sha256"),
        )
        .unwrap();
        let original = fs::read_to_string(source.join(SHA256_PROVIDER_SOURCE)).unwrap();
        let copy = "output[at] = source[at]\n            at = at + 1";
        assert_eq!(original.matches(copy).count(), 1);
        let alternate = original
            .replace(
                "implementation InlineSha256",
                "implementation AlternateSha256",
            )
            .replacen(copy, "output[at] = source[at]\n            at = 1 + at", 1);
        fs::write(provider.join(SHA256_PROVIDER_SOURCE), alternate).unwrap();
        author_provider_proof(root, &provider, SHA256_PROVIDER_SOURCE);
    }
    compiler_package::copy_dependencies(root);
    succeed(provider_cli(root, "lock", &[]));
}

fn run(compiler: &Path, root: &Path, action: &str, args: &[&OsStr]) -> Output {
    bounded_output(
        Command::new(compiler)
            .env_clear()
            .env("PATH", "/nonexistent")
            .current_dir(root)
            .arg(action)
            .args(args),
    )
}

fn reject_relocked(root: &Path, compilers: [&Path; 2], expected: [&str; 2]) {
    succeed(provider_cli(root, "lock", &[]));
    for (compiler, cause) in compilers.into_iter().zip(expected) {
        assert_rejected(
            &run(
                compiler,
                root,
                "check",
                &["--diagnostic-format=json".as_ref()],
            ),
            &[cause],
        );
    }
}

#[test]
fn canonical_digest_survives_relink_and_rejects_invalid_definitions() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let caller = fixture.0.join("caller.evidence");
    let default = fixture.0.join("default-source");
    prepare(&default, false);
    stage(&default, false);
    succeed(provider_cli(
        &default,
        "prove-caller",
        &["-o".as_ref(), caller.as_os_str()],
    ));
    let caller_pin = sha256(&fs::read(&caller).unwrap()).to_string();
    let caller_args = [
        "--caller-evidence".as_ref(),
        caller.as_os_str(),
        "--caller-pin".as_ref(),
        caller_pin.as_ref(),
    ];

    for alternate in [false, true] {
        let tag = if alternate { "alternate" } else { "default" };
        let publisher = fixture.0.join(format!("{tag}-source"));
        if alternate {
            prepare(&publisher, true);
            stage(&publisher, true);
        }
        let probe = publisher.join("probe");
        succeed(run(
            &stage_one,
            &publisher,
            "build",
            &["-o".as_ref(), probe.as_os_str()],
        ));
        succeed(bounded_output(&mut Command::new(&probe)));
        let archive = fixture.0.join(format!("{tag}.release"));
        succeed(provider_cli(
            &publisher,
            "publish-provider",
            &[
                "--image".as_ref(),
                probe.as_os_str(),
                "-o".as_ref(),
                archive.as_os_str(),
            ],
        ));
        let provider_pin = sha256(&fs::read(&archive).unwrap()).to_string();
        fs::remove_dir_all(publisher).unwrap();

        let consumer = fixture.0.join(format!("{tag}-linked"));
        prepare(&consumer, alternate);
        let artifact = ["--artifact".as_ref(), archive.as_os_str()];
        succeed(provider_cli(
            &consumer,
            "lock-providers",
            &[
                artifact[0],
                artifact[1],
                "--pin".as_ref(),
                provider_pin.as_ref(),
            ],
        ));
        let image = consumer.join("image");
        let link = [
            "--compiler".as_ref(),
            stage_one.as_os_str(),
            "-o".as_ref(),
            image.as_os_str(),
        ];
        succeed(provider_cli(
            &consumer,
            "link-providers",
            &[artifact.as_slice(), &caller_args, &link].concat(),
        ));
        let verify = ["--image".as_ref(), image.as_os_str()];
        succeed(provider_cli(
            &consumer,
            "check-linked-providers",
            &[artifact.as_slice(), &caller_args, &verify].concat(),
        ));
        succeed(bounded_output(&mut Command::new(image)));
        assert!(!consumer.join("packages").exists());
    }

    let invalid = fixture.0.join("invalid-source");
    prepare(&invalid, false);
    stage(&invalid, false);
    let store = invalid.join("packages/truss");
    let reference = store.join("crypto/sha256-definition/inline/1.0.0");
    let production = store.join("crypto/sha256/inline/1.0.0");
    let spec = store.join("crypto/sha256/1.0.0/sha256.truss");
    let source = fs::read_to_string(&spec).unwrap();
    let predicate = source
        .split_once("    model predicate digest_prefix")
        .unwrap()
        .1;
    let declaration = predicate.split_once("\n    }\n").unwrap().0;
    let unused = format!(
        "    model predicate unused{}\n    }}\n\n    model predicate digest_prefix",
        declaration.replace(
            "Sha256VerifiedDefinition.emit_reference",
            "Sha256VerifiedDefinition.missing"
        )
    );
    let controls = [
        (
            reference.join(SHA256_REFERENCE_SOURCE),
            "1116352408,",
            "1116352407,",
            [
                "computed_bytes reference definition differs from the public pin",
                "\"code\":\"source.",
            ],
        ),
        (
            production.join("package.truss"),
            "    requires Sha256VerifiedDefinition from \"truss/crypto/sha256-definition\" version \"1.0.0\"\n    bind Sha256VerifiedDefinition to provider \"truss/crypto/sha256-definition/inline\" version \"1.0.0\"\n",
            "",
            ["\"code\":\"source.", "\"code\":\"source."],
        ),
        (
            spec,
            "    model predicate digest_prefix",
            unused.as_str(),
            [
                "computed_bytes requires a named concrete contract operation",
                "\"code\":\"source.",
            ],
        ),
        (
            production.join(SHA256_PROVIDER_SOURCE),
            "copy_digest(&initial, &mutable output[0..DIGEST_BYTES])",
            "copy_digest(&initial, &mutable output[0..DIGEST_BYTES])\n        output[0] = 9",
            [
                "\"code\":\"proof.invalid-evidence\"",
                "stale package.proof or incomplete coverage",
            ],
        ),
    ];
    for (path, from, to, cause) in controls {
        let original = fs::read_to_string(&path).unwrap();
        assert!(
            original.contains(from),
            "test must change {}",
            path.display()
        );
        fs::write(&path, original.replacen(from, to, 1)).unwrap();
        reject_relocked(&invalid, [c0, &stage_one], cause);
        fs::write(path, original).unwrap();
    }

    // The public recipe is unchanged. The runtime's explicitly permitted
    // recipe with a different identity cannot establish that public relation.
    let different = store.join("another-sha256-definition/1.0.0");
    fs::create_dir_all(&different).unwrap();
    let original_id = "truss/crypto/sha256-definition/inline";
    let different_id = "truss/another-sha256-definition";
    let manifest = fs::read_to_string(reference.join("package.truss")).unwrap();
    fs::write(
        different.join("package.truss"),
        manifest.replace(original_id, different_id),
    )
    .unwrap();
    let body = fs::read_to_string(reference.join(SHA256_REFERENCE_SOURCE)).unwrap();
    fs::write(
        different.join(SHA256_REFERENCE_SOURCE),
        body.replacen("1116352408,", "1116352407,", 1),
    )
    .unwrap();
    author_provider_proof(&invalid, &different, SHA256_REFERENCE_SOURCE);
    let manifest = production.join("package.truss");
    let binding = fs::read_to_string(&manifest).unwrap();
    fs::write(manifest, binding.replace(original_id, different_id)).unwrap();
    reject_relocked(
        &invalid,
        [c0, &stage_one],
        [
            "\"code\":\"proof.invalid-evidence\"",
            r#""code":"source.11","message":"malformed or unsupported proof expression","primary":{"file":"packages/truss/crypto/sha256/inline/1.0.0/inline_sha256.truss""#,
        ],
    );
}

fn witnessed_reference_pin(root: &Path) -> (String, String) {
    let lock = fs::read_to_string(root.join("package.lock")).unwrap();
    let version = lock
        .lines()
        .find_map(|line| {
            line.strip_prefix("contract Sha256 truss/crypto/sha256 ")?
                .split_ascii_whitespace()
                .next()
        })
        .expect("witnessed-stream lock must select a SHA-256 contract");
    let mut identity = Vec::new();
    for line in lock.lines() {
        let words = line.split_ascii_whitespace().collect::<Vec<_>>();
        if words.first() == Some(&"dependency")
            && words.get(1) == Some(&"truss/crypto/sha256")
            && words.get(2) == Some(&version)
            && words.get(4) == Some(&"Sha256VerifiedDefinition")
        {
            for digest in &words[words.len() - 2..] {
                assert_eq!(digest.len(), 64);
                identity.extend(
                    (0..64)
                        .step_by(2)
                        .map(|at| u8::from_str_radix(&digest[at..at + 2], 16).unwrap()),
                );
            }
        }
    }
    assert_eq!(identity.len(), 128);
    (version.to_owned(), sha256(&identity).to_string())
}

#[test]
fn witnessed_sha256_rejects_a_repinned_changed_reference() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let root = fixture.0.join("witnessed-source");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("package.truss"),
        include_str!("../../../library/crypto/sha256/tests/witnessed-stream/package.truss"),
    )
    .unwrap();
    fs::write(
        root.join("main.truss"),
        include_str!("../../../library/crypto/sha256/tests/witnessed-stream/main.truss"),
    )
    .unwrap();
    stage(&root, false);
    for compiler in [c0, &stage_one] {
        succeed(run(compiler, &root, "check", &[]));
    }

    let (contract_version, original_pin) = witnessed_reference_pin(&root);
    let store = root.join("packages/truss");
    let reference = store
        .join("crypto/sha256-definition/inline/1.0.0")
        .join(SHA256_REFERENCE_SOURCE);
    let source = fs::read_to_string(&reference).unwrap();
    let operation = "(UnsignedWord(left) + UnsignedWord(right)) modulo WORD_MODULUS";
    assert_eq!(source.matches(operation).count(), 1);
    fs::write(
        reference,
        source.replace(
            operation,
            "(UnsignedWord(left) + UnsignedWord(right) + 1) modulo WORD_MODULUS",
        ),
    )
    .unwrap();
    succeed(provider_cli(&root, "lock", &[]));
    let (changed_version, changed_pin) = witnessed_reference_pin(&root);
    assert_eq!(contract_version, changed_version);
    assert_ne!(original_pin, changed_pin);
    let contract = store
        .join("crypto/sha256")
        .join(contract_version)
        .join("sha256.truss");
    let source = fs::read_to_string(&contract).unwrap();
    assert!(source.contains(&original_pin));
    fs::write(contract, source.replace(&original_pin, &changed_pin)).unwrap();
    let provider = store
        .join("crypto/sha256/inline/1.0.0")
        .join(SHA256_PROVIDER_SOURCE);
    let source = fs::read_to_string(&provider).unwrap();
    assert!(source.contains(&original_pin));
    fs::write(provider, source.replace(&original_pin, &changed_pin)).unwrap();
    reject_relocked(
        &root,
        [c0, &stage_one],
        [
            "\"code\":\"proof.invalid-evidence\"",
            "stale package.proof or incomplete coverage",
        ],
    );
}

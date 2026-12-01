use super::*;

#[test]
fn both_compilers_bound_unsigned_products_of_current_operands() {
    const SOURCE: &str = r#"
function widened(a: UInt8, b: UInt8) -> UInt16
    ensures result <= 65025
    terminates
{
    let left = UInt16(a)
    let right = UInt16(b)
    left * right
}
function limited(a: UInt16, b: UInt16, spare: UInt16) -> UInt16
    requires a <= 20 and b <= 30
    ensures result <= 600
    terminates
{
    let mutable left = a
    if b == 0 { left = spare }
    left * b
}
function wide(a: UInt32, b: UInt32) -> UInt64
    ensures result <= 18446744065119617025
    terminates
{
    UInt64(a) * UInt64(b)
}
function partial_signed(a: Int16, b: Int16) -> Int16
    ensures result <= 32767
{
    a * b
}
function main() -> UInt8 {
    if widened(255, 255) == 65025 and widened(0, 255) == 0
        and limited(20, 30, 65535) == 600 and limited(20, 0, 65535) == 0
        and wide(4294967295, 4294967295) == 18446744065119617025 and partial_signed(-3, 7) == -21 {
        0
    } else { 1 }
}
"#;
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    for (stage, compiler) in [
        ("bootstrap", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("self-host", stage_one.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(package.join("package.truss"), "package \"product\" {}\n").unwrap();
        let entry = package.join("main.truss");
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&package).args(args));
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/product"),
        )));

        for (before, after) in [
            ("ensures result <= 65025", "ensures result <= 65024"),
            ("if b == 0 { left = spare }", "if b == 1 { left = spare }"),
            ("requires a <= 20 and", "requires a <= 21 and"),
            ("wide(a: UInt32, b: UInt32)", "wide(a: UInt64, b: UInt64)"),
            (
                "let left = UInt16(a)\n    let right = UInt16(b)\n    left * right",
                "UInt16(a * b)",
            ),
        ] {
            assert_eq!(SOURCE.matches(before).count(), 1);
            fs::write(&entry, SOURCE.replace(before, after)).unwrap();
            for args in [vec!["check"], vec!["check", "--replay-only"]] {
                let output = run(&args);
                assert_rejected(
                    &output,
                    &["verification", "proof", "evidence", "certificate"],
                );
            }
        }
    }
}

#[test]
fn both_compilers_keep_full_width_enum_tags_in_source_proofs() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("wide-enum-tags");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"wide-enum-tags\" {}\n",
    )
    .unwrap();
    let mut source = String::from("enum Wide {\n");
    for tag in 0..512 {
        source.push_str(&format!("Case{tag},\n"));
    }
    source.push_str(
        "}\nfunction is_high(value: Wide) -> Bool terminates { value == Wide.Case511 }\n\
         function main() -> UInt8 {\n\
         if is_high(Wide.Case511) == false { return 1 }\n\
         if is_high(Wide.Case0) { return 2 }\n0\n}\n",
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        fs::write(&entry, &source).unwrap();
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/wide-enum-tags"),
        )));
        fs::write(
            &entry,
            source.replace(
                "function is_high(value: Wide) -> Bool",
                "function is_high(value: Wide) -> Bool ensures result == false",
            ),
        )
        .unwrap();
        let rejected = bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("check"),
        );
        assert_rejected(&rejected, &["verification"]);
    }
}

#[test]
fn both_compilers_prove_result_matches_beyond_ten_variants() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("wide-proof-matches");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"wide-proof-matches\" {}\n",
    )
    .unwrap();
    let mut source = String::from("enum Wide {\n");
    for tag in 0..16 {
        source.push_str(&format!("Case{tag},\n"));
    }
    source.push_str("}\nfunction last() -> Wide\nensures match result {\n");
    for tag in 0..16 {
        if tag == 15 {
            source.push_str("Case15 => match result {\n");
            for nested in 0..16 {
                source.push_str(&format!("Case{nested} => {},\n", nested == 15));
            }
            source.push_str("},\n");
        } else {
            source.push_str(&format!("Case{tag} => false,\n"));
        }
    }
    source
        .push_str("}\nterminates\n{ Case15 }\nfunction first() -> Wide\nensures match result {\n");
    for tag in 0..16 {
        source.push_str(&format!("Case{tag} => {},\n", tag == 0));
    }
    source.push_str("}\nterminates\n{ Case0 }\nfunction main() -> UInt8 {\nmatch last() {\n");
    for tag in 0..16 {
        source.push_str(&format!(
            "Case{tag} => {},\n",
            if tag == 15 { 0 } else { 1 }
        ));
    }
    source.push_str("}\n}\n");
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        fs::write(&entry, &source).unwrap();
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/wide-proof-matches"),
        )));
        for rejected in [
            source.replace("{ Case15 }", "{ Case14 }"),
            source.replace("Case15 => true", "Case14 => true"),
        ] {
            fs::write(&entry, rejected).unwrap();
            let output = bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg("check"),
            );
            assert_rejected(
                &output,
                &["verification", "match", "arm", "proof expression"],
            );
        }
    }
}

#[test]
fn both_compilers_scale_proof_frames_facts_stacks_and_nested_control_flow() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("proof-workspaces");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"proof-workspaces\" {}\n",
    )
    .unwrap();

    let mut source = String::from(
        "function wide() -> UnsignedWord ensures result == 1536 terminates {\n\
         let values: [UInt64; 1536] = [0; 1536]\nvalues.len\n}\n\
         function facts() -> UInt8 ensures result == 0 terminates {\n",
    );
    for _ in 0..400 {
        source.push_str("proof { assert true }\n");
    }
    source.push_str("0\n}\nfunction stacked() -> UnsignedWord ensures result == 300 terminates {\nlet values: [UInt64; 300] = [");
    for _ in 0..300 {
        source.push_str("1,");
    }
    source.push_str("]\nvalues.len\n}\nfunction branches(value: UInt8) -> UInt8 ensures result == 0 terminates {\n");
    for value in 0..32 {
        source.push_str(&format!("if value <= {value} {{ 0 }} else {{\n"));
    }
    source.push('0');
    for _ in 0..32 {
        source.push_str("\n}");
    }
    source.push_str("\n}\nfunction nested(flag: Bool) -> UInt8 ensures result == 0 {\n");
    // Partial correctness permits this intentionally nonterminating branch.
    // Its abstract execution reaches every nested loop; the program calls
    // only nested(false), which returns immediately.
    for _ in 0..20 {
        source.push_str("while flag invariant true {\n");
    }
    source.push_str("()\n");
    for _ in 0..20 {
        source.push_str("}\n");
    }
    source.push_str(
        "0\n}\nfunction main() -> UInt8 {\n\
         if wide() != 1536 or stacked() != 300 { return 1 }\n\
         if facts() != 0 or branches(31) != 0 or nested(false) != 0 { return 2 }\n\
         0\n}\n",
    );
    fs::write(package.join("main.truss"), &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/proof-workspaces"),
        )));
    }
}

#[test]
fn both_compilers_prove_equal_unsigned_remainders() {
    let fixture = Fixture::new();
    let package = fixture.0.join("equal-unsigned-remainders");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"equal-unsigned-remainders\" {}\n",
    )
    .unwrap();
    let source = r#"
record Residues { left: UInt64, right: UInt64 }

function same_residue(left: UInt64, right: UInt64, a: UInt64, b: UInt64) -> Residues
    requires left == right and a == b and a > 0
    ensures result.left == result.right
    terminates
{
    let r = left modulo a
    let s = right modulo b
    proof { assert r == s }
    Residues { left: r, right: s }
}

function main() -> UInt8 {
    let residues = same_residue(31, 31, 7, 7)
    if residues.left == 3 and residues.right == 3 { 0 } else { 1 }
}
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/equal-unsigned-remainders"),
        )));
        let original = "let s = right modulo b";
        assert_eq!(source.matches(original).count(), 1);
        for (changed, diagnostic) in [
            ("let s = right modulo 8", "assertion"),
            ("let s = wrapping_add(right, 1) modulo b", "assertion"),
            ("let s = right modulo 0", "source verification failed"),
        ] {
            fs::write(&entry, source.replace(original, changed)).unwrap();
            let rejected = invoke(&["check"]);
            assert_rejected(&rejected, &[diagnostic]);
            assert!(!String::from_utf8_lossy(&rejected.stderr).contains("budget"));
        }
    }
}

#[test]
fn framed_literal_division_reuses_the_quotient_only_for_the_same_dividend() {
    let fixture = Fixture::new();
    let package = fixture.0.join("paired-divmod");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"paired-divmod\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
record Split { quotient: UInt64, remainder: UInt64 }
function split(n: UInt64) -> Split {
    let q = n / 1000000000
    let r = n modulo 1000000000
    Split { quotient: q, remainder: r }
}
function overwritten(input: UInt64) -> UInt64 {
    let mutable n = input
    n = n / 10
    let r = n modulo 10
    r
}
function different(n: UInt64, other: UInt64) -> UInt64 {
    let q = n / 10
    let r = other modulo 10
    q + r
}
function different_literal(n: UInt64) -> UInt64 {
    let q = n / 10
    let r = n modulo 11
    q + r
}
function main() -> UInt8 {
    let zero = split(0)
    let exact = split(1000000000)
    let last = split(18446744073709551615)
    if zero.quotient != 0 or zero.remainder != 0 { return 1 }
    if exact.quotient != 1 or exact.remainder != 0 { return 2 }
    if last.quotient != 18446744073 or last.remainder != 709551615 { return 3 }
    if overwritten(73) != 7 or different(73, 18) != 15 or different_literal(73) != 14 { return 4 }
    0
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let native = package.join("build/aarch64-apple-darwin/paired-divmod");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(&native)));
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
    }
    let image = fs::read(native).unwrap();
    let code = &image[machine_text_range(&image)];
    let words = code.as_chunks::<4>().0;
    // UDIV X11, X9, X0 followed by MSUB X0, X11, X0, X9.
    let pair = [0x9ac0_092bu32.to_le_bytes(), 0x9b00_a560u32.to_le_bytes()];
    assert_eq!(words.windows(2).filter(|w| *w == pair).count(), 1);
}

#[test]
fn both_compilers_check_literal_unsigned_quotient_and_remainder() {
    let fixture = Fixture::new();
    let package = fixture.0.join("unsigned-remainder-proof");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"unsigned-remainder-proof\" {}\n",
    )
    .unwrap();
    let source = r#"
record Blocks { complete: UInt64, pending: UInt64 }

function split_blocks(length: UInt64) -> Blocks
    ensures result.pending < 64 and length == 64 * to_natural(result.complete) + result.pending
    terminates
{
    let whole = length / 64
    let tail = length modulo 64
    proof { assert tail == to_natural(length) - 64 * to_natural(whole) }
    Blocks { complete: whole, pending: tail }
}

function decimal_digit(value: UInt32) -> UInt32
    ensures result < 10
    terminates
{
    let quotient = value / 10
    let remainder = value modulo 10
    proof { assert to_natural(value) - 10 * to_natural(quotient) == remainder }
    remainder
}

function main() -> UInt8 {
    let cap = split_blocks(2305843009213693951)
    if cap.complete != 36028797018963967 or cap.pending != 63 { return 1 }
    let last = split_blocks(18446744073709551615)
    if last.complete != 288230376151711743 or last.pending != 63 { return 2 }
    if decimal_digit(4294967295) != 5 { return 3 }
    0
}
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let candidate = "to_natural(length) - 64 * to_natural(whole)";
    assert_eq!(source.matches(candidate).count(), 1);
    let dynamic_divisor = source
        .replace(
            "split_blocks(length: UInt64)",
            "split_blocks(length: UInt64, divisor: UInt64)",
        )
        .replace(
            "    ensures result.pending < 64",
            "    requires divisor == 64\n    ensures result.pending < 64",
        )
        .replace(
            "let tail = length modulo 64",
            "let tail = length modulo divisor",
        )
        .replace(
            "split_blocks(2305843009213693951)",
            "split_blocks(2305843009213693951, 64)",
        )
        .replace(
            "split_blocks(18446744073709551615)",
            "split_blocks(18446744073709551615, 64)",
        );
    let wrong_dividend = source.replace(
        "let whole = length / 64",
        "let whole = wrapping_add(length, 1) / 64",
    );
    let signed = r#"
function signed_shape(value: Int64) -> Int64 terminates {
    let whole = value / 64
    let tail = value modulo 64
    proof { assert tail == value - 64 * whole }
    tail
}
"#;
    let mutations = [
        source.replace(candidate, "to_natural(length) - 63 * to_natural(whole)"),
        source.replace(candidate, &format!("{candidate} + 64")),
        wrong_dividend,
        dynamic_divisor,
        format!("{source}{signed}"),
    ];

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/unsigned-remainder-proof"),
        )));
        for changed in &mutations {
            fs::write(&entry, changed).unwrap();
            let rejected = invoke(&["check"]);
            assert_rejected(&rejected, &["assertion"]);
            assert!(!String::from_utf8_lossy(&rejected.stderr).contains("budget"));
        }
    }
}

#[test]
fn self_hosted_modulo_candidates_scale_with_the_checked_core() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("many-modulos");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"many-modulos\" {}\n",
    )
    .unwrap();
    let mut source = String::from(
        "function masks() -> UInt8 ensures result == 1 terminates {\nlet mutable value: UInt8 = 1\n",
    );
    for _ in 0..130 {
        source.push_str("value = 3 modulo 2\n");
    }
    source.push_str("value\n}\nfunction main() -> UInt8 { if masks() == 1 { 0 } else { 1 } }\n");
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for args in [vec!["build"], vec!["check", "--replay-only"]] {
        succeed(bounded_output(
            Command::new(&stage_one)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        ));
    }
    let executable = package.join("build/aarch64-apple-darwin/many-modulos");
    succeed(bounded_output(&mut Command::new(&executable)));
    let image = fs::read(&executable).unwrap();
    let code = &image[machine_text_range(&image)];
    let mask = 0x9240_0120_u32.to_le_bytes(); // AND X0, X9, #1
    assert_eq!(
        code.as_chunks::<4>()
            .0
            .iter()
            .filter(|instruction| **instruction == mask)
            .count(),
        130,
        "each proved modulo retains its optimization beyond the old 128-slot table",
    );
}

#[test]
fn both_compilers_forget_signed_loop_values_and_reject_false_postconditions() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("signed-loop-proofs");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"signed-loop-proofs\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");

    // Both directions cross zero. A loop's exit must be checked at an
    // arbitrary invariant-satisfying head, not at the counter's entry value.
    // Retaining that value incorrectly makes every return unreachable.
    for ty in ["Int8", "Int16", "Int32", "Int64", "SignedWord"] {
        let source = format!(
            r#"
function increment(value: {ty}) -> {ty}
    requires value < 10
    ensures result == value + 1
    terminates
{{ value + 1 }}

function ascending() -> {ty}
    ensures result == 10
    terminates
{{
    let mutable counter: {ty} = -10
    while counter < 10
        invariant counter >= -10 and counter <= 10
        decreases 10 - counter
    {{
        counter = increment(counter)
    }}
    counter
}}

function descending() -> {ty}
    ensures result == -10
    terminates
{{
    let mutable counter: {ty} = 10
    while counter > -10
        invariant counter >= -10 and counter <= 10
        decreases counter + 10
    {{
        counter = counter - 1
    }}
    counter
}}

function main() -> UInt8 {{
    if ascending() == 10 and descending() == -10 {{ 0 }} else {{ 1 }}
}}
"#
        );
        fs::write(&entry, &source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));

        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
            fs::write(&entry, &source).unwrap();
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg("build"),
            ));
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["check", "--replay-only"]),
            ));
            succeed(bounded_output(&mut Command::new(
                package.join("build/aarch64-apple-darwin/signed-loop-proofs"),
            )));

            for false_source in [
                source.replace("ensures result == 10", "ensures result == -10"),
                source.replace("ensures result == -10", "ensures result == 10"),
            ] {
                fs::write(&entry, &false_source).unwrap();
                for replay in [false, true] {
                    let mut command = Command::new(compiler);
                    command
                        .env("PATH", "/nonexistent")
                        .current_dir(&package)
                        .arg("check");
                    if replay {
                        command.arg("--replay-only");
                    }
                    let rejected = bounded_output(&mut command);
                    assert_proof_rejected(&rejected, "verification", replay);
                }
            }
        }
    }
}

#[test]
fn both_compilers_agree_on_checked_int8_for_every_operand_pair() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("signed-numbers");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"signed-numbers\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function emit(result_value: Result<Int8, ArithmeticError>) -> () effects { write_stdout } {
    match result_value {
        Success(value) => {
            write_byte(0);
            write_byte(reinterpret_bits<UInt8>(value));
        },
        Error(reason) => {
            let tag: UInt8 = match reason { Overflow => 1, DivisionByZero => 2, ConversionOutOfRange => 3 }
            write_byte(tag);
            write_byte(0);
        },
    }
}

function exact() -> Result<Int8, ArithmeticError>
    ensures match result { Success(value) => value == -5, Error(_) => false }
    terminates
{ checked_add(Int8(-7), Int8(2)) }

function failed() -> Result<Int8, ArithmeticError>
    ensures match result { Success(_) => false, Error(_) => true }
    terminates
{ checked_add(Int8(127), Int8(1)) }

function wrapped() -> Int8 ensures result == -128 terminates { wrapping_add(Int8(127), Int8(1)) }

function main() -> UInt8 effects { read_stdin, write_stdout } {
    emit(exact());
    emit(failed());
    emit(checked_convert<Int8>(UInt64(18446744073709551615)));
    emit(checked_convert<Int8>(Int64(-128)));
    if wrapped() != -128 or wrapping_negate(UInt8(1)) != 255 { return 1 }
    if wrapping_multiply(Int8(64), Int8(2)) != -128 or wrapping_subtract(UInt8(0), UInt8(2)) != 254 { return 2 }
    while true {
        let left_bits = read_byte()
        if left_bits == 256 { return 0 }
        let right_bits = read_byte()
        if right_bits == 256 { return 3 }
        let left = reinterpret_bits<Int8>(UInt8(left_bits))
        let right = reinterpret_bits<Int8>(UInt8(right_bits))
        emit(checked_add(left, right));
        emit(checked_subtract(left, right));
        emit(checked_multiply(left, right));
        emit(checked_divide(left, right));
        emit(checked_modulo(left, right));
        write_byte(reinterpret_bits<UInt8>(wrapping_add(left, right)));
        write_byte(reinterpret_bits<UInt8>(wrapping_subtract(left, right)));
        write_byte(reinterpret_bits<UInt8>(wrapping_multiply(left, right)));
        write_byte(if left < right { 1 } else { 0 });
    }
    0
}
"#,
    )
    .unwrap();
    let mut input = Vec::with_capacity(2 * 256 * 256);
    let mut expected = vec![0, 251, 1, 0, 3, 0, 0, 128];
    let encode = |value: Option<i16>| match value {
        None => [2, 0],
        Some(value) => match i8::try_from(value) {
            Ok(value) => [0, value as u8],
            Err(_) => [1, 0],
        },
    };
    for left in i8::MIN..=i8::MAX {
        for right in i8::MIN..=i8::MAX {
            input.extend([left as u8, right as u8]);
            let a = i16::from(left);
            let b = i16::from(right);
            for result in [
                Some(a + b),
                Some(a - b),
                Some(a * b),
                a.checked_div_euclid(b),
                a.checked_rem_euclid(b),
            ] {
                expected.extend(encode(result));
            }
            expected.extend([
                left.wrapping_add(right) as u8,
                left.wrapping_sub(right) as u8,
                left.wrapping_mul(right) as u8,
                u8::from(left < right),
            ]);
        }
    }

    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("build"),
        ));
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
        let image = package.join("build/aarch64-apple-darwin/signed-numbers");
        let actual = succeed(fixture.compile(&image, &input));
        assert_eq!(actual.len(), expected.len(), "{}", compiler.display());
        if let Some((offset, (actual, expected))) = actual
            .iter()
            .zip(&expected)
            .enumerate()
            .find(|(_, (actual, expected))| actual != expected)
        {
            panic!(
                "{} differed at byte {offset}: {actual} != {expected}",
                compiler.display()
            );
        }
    }
}

#[test]
fn independent_verifier_checks_self_hosted_signed_linked_code() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("signed-verified");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"signed-verified\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function less(left: Int8, right: Int8) -> Bool { left < right }
function narrow(value: Int16) -> Int8 { Int8(value) }
function sum(left: Int64, right: Int64) -> Int64 { left + right }
function quotient(value: Int8) -> Int8 { value / -3 }
function residue(value: Int8) -> Int8 { value modulo 3 }
function wrap(left: Int8, right: Int8) -> Int8 { wrapping_add(left, right) }

function main() -> UInt8 {
    if less(-2, 1) == false { return 1 }
    if narrow(-128) != -128 { return 2 }
    if sum(-5, 2) != -3 { return 3 }
    if quotient(-7) != 3 { return 4 }
    if residue(-7) != 2 { return 5 }
    if wrap(127, 1) != -128 { return 6 }
    0
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(bounded_output(
        Command::new(stage_one)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg("build"),
    ));
    let image = package.join("build/aarch64-apple-darwin/signed-verified");
    succeed(fixture.compile(&image, &[]));
    for function in ["less", "narrow", "sum", "quotient", "residue", "wrap"] {
        let output = String::from_utf8(succeed(provider_cli(
            &package,
            "verify",
            &[
                "--image".as_ref(),
                image.as_os_str(),
                "--function".as_ref(),
                function.as_ref(),
            ],
        )))
        .unwrap();
        assert!(
            output.contains(&format!("verified linked ARM64 body of {function}")),
            "{output}"
        );
    }
}

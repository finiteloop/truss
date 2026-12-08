#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

#[path = "support/compiler_package.rs"]
mod compiler_package;

use std::{
    fs::{self, File},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[track_caller]
fn succeed(command: &mut Command) -> Vec<u8> {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {output:?}");
    output.stdout
}

fn native_symbols(image: &Path, flags: &[&str]) -> String {
    String::from_utf8(succeed(Command::new("/usr/bin/nm").args(flags).arg(image))).unwrap()
}

const EXAMPLE: &str = r#"
function increment(value: UInt8) -> UInt8 { value + 1 }
function identity<Value>(value: Value) -> Value { value }
function unused() -> UInt8 { 42 }
record Span { low: UInt64, high: UInt64, step: UInt64 }
function span(value: UInt64) -> Span requires value < 1000 { Span { low: value, high: value + 1, step: 1 } }
function reach(span: Span, extra: UInt64) -> UInt64 requires span.high < 1000 and extra < 1000 { span.high + extra }
function length(bytes: &Slice<UInt8>) -> UnsignedWord effects { read(bytes) } { bytes.len }
function widen(span: &mutable Span, by: UInt64) -> UInt64 requires span.high < 1000 and by < 1000
    effects { read(span), write(span) } {
    span.high = span.high + by
    span.low
}
function main() -> UInt8 effects { read_stdin, write_stdout } {
    let input = UInt8(read_byte())
    write_byte(increment(identity<UInt8>(input)))
    0
}
"#;

#[test]
fn bootstrap_build_retains_local_names_at_native_call_targets() {
    let root =
        Fixture(std::env::temp_dir().join(format!("truss-native-symbols-{}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::write(
        root.0.join("package.truss"),
        "package \"native-symbols\" {}\n",
    )
    .unwrap();
    fs::write(root.0.join("main.truss"), EXAMPLE).unwrap();
    let image = root.0.join("program");
    let cli = |action| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_truss"));
        command
            .current_dir(&root.0)
            .env("PATH", "/nonexistent")
            .arg(action);
        command
    };
    succeed(&mut cli("lock"));
    succeed(cli("build").arg("-o").arg(&image));

    succeed(
        Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&image),
    );
    let symbols = native_symbols(&image, &["-m"]);
    let increment = symbols
        .lines()
        .find(|line| line.ends_with("_truss$increment"))
        .unwrap_or_else(|| panic!("{symbols}"));
    assert!(
        increment.contains("(__TEXT,__text) non-external"),
        "{increment}"
    );
    assert!(
        symbols.contains("non-external _truss$identity<UInt8>$"),
        "{symbols}"
    );
    assert!(symbols.contains("non-external _truss$unused"), "{symbols}");
    assert!(!native_symbols(&image, &["-g"]).contains("_truss$"));
    let disassembly = String::from_utf8(succeed(
        Command::new("/usr/bin/otool").arg("-tvV").arg(&image),
    ))
    .unwrap();
    assert!(
        disassembly.contains("_truss$increment:") && disassembly.contains("\tbl\t_truss$increment"),
        "{disassembly}"
    );
    let increment_code = disassembly.split_once("_truss$increment:\n").unwrap().1;
    assert!(
        increment_code
            .lines()
            .take_while(|line| !line.ends_with(':'))
            .any(|line| line.contains("\tbrk\t")),
        "{disassembly}"
    );

    let run = |input| -> Output {
        let stdin = root.0.join("stdin");
        fs::write(&stdin, [input]).unwrap();
        Command::new(&image)
            .stdin(File::open(stdin).unwrap())
            .output()
            .unwrap()
    };
    let status = run(b'@');
    assert!(status.status.success(), "{status:?}");
    assert_eq!(status.stdout, b"A");
    let trapped = run(255);
    assert_eq!(trapped.status.signal(), Some(5), "{trapped:?}"); // Darwin SIGTRAP
    assert!(trapped.stdout.is_empty());
}

#[test]
fn self_hosted_builds_emit_names_libraries_and_keep_legacy_caller_objects() {
    let fixture = Fixture(
        std::env::temp_dir().join(format!("truss-selfhosted-symbols-{}", std::process::id())),
    );
    fs::create_dir(&fixture.0).unwrap();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compiler_package = fixture.0.join("compiler");
    let compiler = fixture.0.join("c1");
    let cli = |compiler: &Path, root: &Path, action: &str| {
        let mut command = Command::new(compiler);
        command
            .current_dir(root)
            .env("PATH", "/nonexistent")
            .arg(action);
        command
    };
    compiler_package::copy_to(&compiler_package);
    succeed(&mut cli(bootstrap, &compiler_package, "lock"));
    succeed(
        cli(bootstrap, &compiler_package, "build")
            .arg("-o")
            .arg(&compiler),
    );

    let package = fixture.0.join("example");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"native-symbols\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), EXAMPLE).unwrap();
    succeed(&mut cli(&compiler, &package, "lock"));
    let image = fixture.0.join("program");
    succeed(cli(&compiler, &package, "build").arg("-o").arg(&image));
    succeed(
        Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&image),
    );
    let symbols = native_symbols(&image, &["-m"]);
    let increment = symbols
        .lines()
        .find(|line| line.ends_with("_truss$increment"))
        .unwrap_or_else(|| panic!("{symbols}"));
    assert!(
        increment.contains("(__TEXT,__text) non-external"),
        "{increment}"
    );
    assert!(
        symbols.contains("non-external _truss$identity$"),
        "{symbols}"
    );
    assert!(symbols.contains("non-external _truss$unused"), "{symbols}");
    assert!(!native_symbols(&image, &["-g"]).contains("_truss$"));

    let address =
        u64::from_str_radix(increment.split_ascii_whitespace().next().unwrap(), 16).unwrap();
    let offset = address - 0x1_0000_1000; // Canonical Mach-O __text base.
    let report = String::from_utf8(succeed(
        cli(bootstrap, &package, "verify")
            .arg("--image")
            .arg(&image)
            .args(["--function", "increment"]),
    ))
    .unwrap();
    assert!(
        report.contains(&format!(
            "verified linked ARM64 body of increment at __text+{offset:#x}.."
        )),
        "{report}"
    );
    let lookup = String::from_utf8(succeed(
        cli(bootstrap, &package, "symbolize")
            .arg("--image")
            .arg(&image)
            .args(["--text-offset", &offset.to_string()]),
    ))
    .unwrap();
    assert!(lookup.contains("\"name\":\"increment\""), "{lookup}");

    let input = package.join("stdin");
    fs::write(&input, b"@").unwrap();
    assert_eq!(
        succeed(Command::new(&image).stdin(File::open(input).unwrap())),
        b"A"
    );

    let caller = fixture.0.join("caller-object");
    succeed(
        cli(&compiler, &package, "caller-object")
            .arg("-o")
            .arg(&caller),
    );
    assert!(!native_symbols(&caller, &["-m"]).contains("_truss$"));

    // `--emit object`: functions are external, host calls are left to the system linker,
    // the evidence is kept, and C calls a Truss function through it.
    let object = fixture.0.join("example.o");
    succeed(
        cli(&compiler, &package, "build")
            .args(["--emit", "object", "-o"])
            .arg(&object),
    );
    let symbols = native_symbols(&object, &["-m"]);
    assert!(
        symbols.contains("(__TEXT,__text) external _truss$increment"),
        "{symbols}"
    );
    assert!(
        symbols.contains("(undefined) external _putchar"),
        "{symbols}"
    );
    let sections = String::from_utf8(succeed(
        Command::new("/usr/bin/otool").arg("-l").arg(&object),
    ))
    .unwrap();
    assert!(sections.contains("sectname __trussproof"), "{sections}");
    // C names come from the output's: `example_<function>`. C returns a
    // three-word record through x8 and passes one by address, so `example_span`
    // and `example_reach` are shims; a slice is a pointer and a length in both.
    // Truss lays a referenced record out downwards, so `example_widen` gets a
    // reversed copy that is copied back.
    // `--emit header` declares them; the caller uses nothing else.
    succeed(
        cli(&compiler, &package, "build")
            .args(["--emit", "header", "-o"])
            .arg(fixture.0.join("libexample.h")),
    );
    let caller = fixture.0.join("caller.c");
    fs::write(
        &caller,
        "#include \"libexample.h\"\n\
         int main(void) {\n\
           example_Span s = example_span(41);\n\
           const uint8_t bytes[3] = {1, 2, 3};\n\
           return example_increment(41) == 42 && s.low == 41 && s.high == 42 && s.step == 1\n\
             && example_reach(s, 5) == 47 && example_length((example_slice_u8){bytes, 3}) == 3\n\
             && example_widen(&s, 8) == 41 && s.low == 41 && s.high == 50 && s.step == 1 ? 0 : 1;\n\
         }\n",
    )
    .unwrap();
    let linked = fixture.0.join("linked");
    succeed(
        Command::new("/usr/bin/cc")
            .arg(&caller)
            .arg(&object)
            .arg("-o")
            .arg(&linked),
    );
    succeed(&mut Command::new(&linked));

    // `--emit staticlib` and `--emit dylib`: the compiler writes the library itself,
    // and the same C caller links against each.
    for (kind, file) in [("staticlib", "libexample.a"), ("dylib", "libexample.dylib")] {
        let directory = fixture.0.join(kind);
        fs::create_dir(&directory).unwrap();
        let library = directory.join(file);
        succeed(
            cli(&compiler, &package, "build")
                .args(["--emit", kind, "-o"])
                .arg(&library),
        );
        let linked = directory.join("linked");
        succeed(
            Command::new("/usr/bin/cc")
                .args(["-Werror", "-Wall", "-Wextra", "-pedantic", "-std=c11"])
                .arg(&caller)
                .arg("-L")
                .arg(&directory)
                .args(["-lexample", "-Wl,-rpath,@executable_path"])
                .arg("-o")
                .arg(&linked),
        );
        succeed(&mut Command::new(&linked));
    }
    let dylib = fixture.0.join("dylib/libexample.dylib");
    let exports = String::from_utf8(succeed(
        Command::new("/usr/bin/dyld_info")
            .arg("-exports")
            .arg(&dylib),
    ))
    .unwrap();
    for name in [
        "_truss$increment",
        "_truss$identity$",
        "_truss$unused",
        "_example_increment",
        "_example_span",
    ] {
        assert!(exports.contains(name), "{exports}");
    }
    assert!(!exports.contains("_main"), "{exports}");
    succeed(
        Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&dylib),
    );

    // A library exports only its own package's functions: frame-check's
    // provider stays inside, and its slice-taking function is callable from C.
    let frame = fixture.0.join("frame-check");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/frame-check"),
        &frame,
    );
    let frame_library = fixture.0.join("frame/libframe.dylib");
    fs::create_dir(frame_library.parent().unwrap()).unwrap();
    for (kind, output) in [("dylib", frame_library.clone()), ("header", fixture.0.join("frame/libframe.h"))] {
        succeed(
            cli(&compiler, &frame, "build")
                .args(["--offline", "--locked", "--emit", kind, "-o"])
                .arg(output),
        );
    }
    let exports = String::from_utf8(succeed(
        Command::new("/usr/bin/dyld_info")
            .arg("-exports")
            .arg(&frame_library),
    ))
    .unwrap();
    assert!(exports.contains("_frame_payload_fits"), "{exports}");
    assert!(!exports.contains("_truss$read"), "{exports}");
    let frame_caller = fixture.0.join("frame/caller.c");
    fs::write(
        &frame_caller,
        "#include \"libframe.h\"\n\
         int main(void) {\n\
           const uint8_t fits[5] = {0, 3, 10, 20, 30}, short_frame[4] = {0, 3, 10, 20};\n\
           return frame_payload_fits((frame_slice_u8){fits, 5}) && !frame_payload_fits((frame_slice_u8){short_frame, 4}) ? 0 : 1;\n\
         }\n",
    )
    .unwrap();
    link_and_run(&frame_caller, frame_library.parent().unwrap(), "frame");

    // A library needs no `main`; an executable still does.
    let bare = fixture.0.join("bare");
    fs::create_dir(&bare).unwrap();
    fs::write(bare.join("package.truss"), "package \"bare\" {}\n").unwrap();
    fs::write(
        bare.join("main.truss"),
        "function twice(value: UInt64) -> UInt64 requires value < 1000 { value * 2 }\n",
    )
    .unwrap();
    succeed(&mut cli(&compiler, &bare, "lock"));
    for (kind, file) in [("staticlib", "libbare.a"), ("header", "libbare.h")] {
        succeed(
            cli(&compiler, &bare, "build")
                .args(["--emit", kind, "-o"])
                .arg(bare.join(file)),
        );
    }
    assert!(!cli(&compiler, &bare, "build")
        .arg("-o")
        .arg(bare.join("program"))
        .output()
        .unwrap()
        .status
        .success());
    let bare_caller = bare.join("caller.c");
    fs::write(
        &bare_caller,
        "#include \"libbare.h\"\nint main(void) { return bare_twice(21) == 42 ? 0 : 1; }\n",
    )
    .unwrap();
    link_and_run(&bare_caller, &bare, "bare");
}

fn link_and_run(caller: &Path, directory: &Path, library: &str) {
    let linked = directory.join("linked");
    succeed(
        Command::new("/usr/bin/cc")
            .args(["-Werror", "-Wall", "-Wextra", "-pedantic", "-std=c11"])
            .arg(caller)
            .arg("-L")
            .arg(directory)
            .arg(format!("-l{library}"))
            .arg(format!("-Wl,-rpath,{}", directory.display()))
            .arg("-o")
            .arg(&linked),
    );
    succeed(&mut Command::new(&linked));
}

fn copy_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let target = destination.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

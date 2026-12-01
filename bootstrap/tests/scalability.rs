//! Ordinary source size is limited by available storage, not bootstrap tables.

#[path = "support/process.rs"]
mod process_support;
use process_support::{assert_rejected, bounded_output};

use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_PACKAGE: AtomicUsize = AtomicUsize::new(0);

struct Package {
    root: PathBuf,
    target: Option<&'static str>,
}

impl Package {
    fn new(source: &str) -> Self {
        Self::with_target(source, None)
    }

    fn with_target(source: &str, target: Option<&'static str>) -> Self {
        let root = std::env::temp_dir().join(format!(
            "truss-bootstrap-scale-{}-{}",
            std::process::id(),
            NEXT_PACKAGE.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("package.truss"), "package \"scalability\" {}\n").unwrap();
        fs::write(root.join("main.truss"), source).unwrap();
        let package = Self { root, target };
        package.succeed(&["lock"]);
        package
    }

    fn command(&self, args: &[&str]) -> Output {
        let mut command = Command::new(env!("CARGO_BIN_EXE_truss"));
        command
            .env("PATH", "/nonexistent")
            .current_dir(&self.root)
            .args(args);
        if let Some(target) = self.target {
            command.args(["--target", target]);
        }
        bounded_output(&mut command)
    }

    fn succeed(&self, args: &[&str]) {
        let output = self.command(args);
        assert!(
            output.status.success(),
            "{args:?}: {}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn generic_declarations_and_instances_exceed_former_tables() {
    let mut source = String::new();
    for index in 0..80 {
        source.push_str(&format!(
            "function item{index}<Element>(value: Element) -> UInt8 {{ 1 }}\n"
        ));
    }
    source.push_str("function main() -> UInt8 {\n");
    for index in 0..80 {
        for (instance, ty) in ["UInt8", "UInt16", "UInt32", "UInt64", "Int8"]
            .into_iter()
            .enumerate()
        {
            source.push_str(&format!(
                "let value{index}_{instance} = item{index}<{ty}>(1)\n"
            ));
        }
    }
    source.push_str("if value79_4 == 1 { 0 } else { 1 }\n}\n");
    let package = Package::new(&source);
    package.succeed(&["check"]);
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    package.succeed(&["run"]);
}

#[test]
fn constant_dependencies_use_an_explicit_work_stack() {
    let mut source = String::new();
    for index in 0..4096 {
        source.push_str(&format!(
            "const VALUE{index}: UInt64 = VALUE{} + 1\n",
            index + 1,
        ));
    }
    source.push_str("const VALUE4096: UInt64 = 0\n");
    source.push_str("function main() -> UInt8 { if VALUE0 == 4096 { 0 } else { 1 } }\n");
    let package = Package::new(&source);
    package.succeed(&["check"]);
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    package.succeed(&["run"]);
}

#[test]
fn named_record_dependencies_do_not_consume_the_native_call_stack() {
    let mut source = String::new();
    for index in 0..4096 {
        source.push_str(&format!(
            "record Record{index} {{ next: Record{} }}\n",
            index + 1,
        ));
    }
    source.push_str("record Record4096 { value: UInt8 }\nfunction main() -> UInt8 { 0 }\n");
    let package = Package::new(&source);
    package.succeed(&["check"]);
}

#[test]
fn ordinary_source_depth_uses_continuations_through_native_generation() {
    let depth = 1_200;
    let parentheses = format!("{}37{}", "(".repeat(depth), ")".repeat(depth));
    let left = format!("{}37", "0 + ".repeat(depth));
    let right = format!("{}0{}", "1 + (".repeat(depth), ")".repeat(depth));
    let calls = format!("{}37{}", "same(".repeat(depth), ")".repeat(depth));
    let generic = format!("{}37{}", "keep<UInt64>(".repeat(depth), ")".repeat(depth));
    let branches = format!(
        "{}37{}",
        "if true { ".repeat(depth),
        " } else { 0 }".repeat(depth),
    );
    let loops = format!("{}{}", "while false { ".repeat(depth), " }".repeat(depth),);
    let box_type = format!("{}UInt8{}", "Box<".repeat(depth), ">".repeat(depth));
    let boxed = format!("{}37{}", "Box { value: ".repeat(depth), " }".repeat(depth));
    let projected = format!("boxed{}", ".value".repeat(depth));
    let source = format!(
        "record Box<Element> {{ value: Element }}\n\
         function same(value: UInt64) -> UInt64 {{ value }}\n\
         function keep<Element>(value: Element) -> Element {{ value }}\n\
         function main() -> UInt8 {{\n\
         let parentheses: UInt64 = {parentheses}\n\
         let left: UInt64 = {left}\n\
         let right: UInt64 = {right}\n\
         let calls: UInt64 = {calls}\n\
         let generic: UInt64 = {generic}\n\
         let branches: UInt64 = {branches}\n\
         let boxed: {box_type} = {boxed}\n\
         {loops}\n\
         if parentheses != 37 or left != 37 or right != 1200 or calls != 37\n\
            or generic != 37 or branches != 37 or {projected} != 37 {{ return 1 }}\n\
         0\n}}\n"
    );
    let target = if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else {
        "aarch64-apple-darwin"
    };
    let package = Package::with_target(&source, Some(target));
    package.succeed(&["check"]);
    package.succeed(&["build"]);
    #[cfg(any(
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "macos", target_arch = "aarch64"),
    ))]
    {
        let image = package.root.join("build").join(target).join("scalability");
        let output = bounded_output(&mut Command::new(&image));
        assert!(
            output.status.success(),
            "{}: {}\n{}",
            image.display(),
            output.status,
            String::from_utf8_lossy(&output.stderr),
        );
    }

    for invalid in [
        source.replace(&parentheses, &parentheses[..parentheses.len() - 1]),
        source.replace(&box_type, &box_type[..box_type.len() - 1]),
        source.replace(&projected, &format!("{projected}.")),
    ] {
        fs::write(package.root.join("main.truss"), invalid).unwrap();
        let output = package.command(&["check"]);
        assert_rejected(&output, &[]);
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains("expected"), "{diagnostic}");
        assert!(!diagnostic.contains("nesting exceeds"), "{diagnostic}");
    }
}

#[test]
fn finite_polymorphic_cycles_and_constant_resets_remain_accepted() {
    let package = Package::new(
        r#"
record Wrapped<Value> { tag: UInt8 }
function rotate<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { rotate<Second, First>(count - 1) }
}

function settle<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { settle<Wrapped<UInt8>, First>(count - 1) }
}
function main() -> UInt8 { rotate<UInt8, Bool>(4) + settle<UInt8, Bool>(4) }
"#,
    );
    package.succeed(&["check"]);
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    package.succeed(&["run"]);
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn deferred_storage_lends_elements_without_moving_the_owner() {
    let package = Package::new(
        r#"
function main() -> UInt8 effects { host_io } {
    let mutable values = match allocate<UInt64>(2) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    defer release_storage(values)
    if initialize_next(values, UInt64(19)) == false or initialize_next(values, UInt64(23)) == false {
        return 2
    }
    values[1] = values[0] + values[1]
    if values[0] == 19 and values[1] == 42 { 0 } else { 3 }
}
"#,
    );
    package.succeed(&["run"]);
}

#[test]
fn indexing_captures_storage_across_index_evaluation() {
    for expression in [
        "values[release_index(values)]",
        "first(&values[release_index(values)..1])",
        "first(&values[0..release_index(values)])",
    ] {
        let package = Package::new(&format!(
            r#"
function release_index(values: Storage<UInt8>) -> UnsignedWord effects {{ host_io }} {{
    release_storage(values)
    0
}}
function first(values: &Slice<UInt8>) -> UInt8 effects {{ read(values) }} {{
    if values.len == 0 {{ 0 }} else {{ values[0] }}
}}
function invalid() -> UInt8 effects {{ host_io }} {{
    let mutable values = match allocate<UInt8>(1) {{
        Success(owner) => owner, Error(_) => {{ return 1 }},
    }}
    initialize_next(values, UInt8(19));
    {expression}
}}
function main() -> UInt8 {{ 0 }}
"#,
        ));
        let output = package.command(&["check"]);
        assert_rejected(&output, &["while its storage is captured"]);
    }
}

#[test]
fn expanding_polymorphic_cycles_are_rejected_without_a_count_cutoff() {
    for functions in [
        "function expand<Value>(input: UInt8) -> UInt8 { expand<Wrapped<Value>>(input) }",
        "function expand<Value>(input: UInt8) -> UInt8 { next<Wrapped<Value>>(input) }\n\
         function next<Value>(input: UInt8) -> UInt8 { expand<Value>(input) }",
    ] {
        let package = Package::new(&format!(
            "record Wrapped<Value> {{ tag: UInt8 }}\n{functions}\n\
             function main() -> UInt8 {{ expand<UInt8>(1) }}\n"
        ));
        let output = package.command(&["check"]);
        assert_rejected(&output, &[]);
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .contains("generic recursion expands type arguments without bound"),
            "{}",
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn native_frames_can_exceed_the_former_four_megabyte_limit() {
    let package = Package::new(
        "function main() -> UInt8 {\n\
             let bytes: [UInt8; 4194320] = [3; 4194320]\n\
             if bytes[4194319] == 3 { 0 } else { 1 }\n\
         }\n",
    );
    package.succeed(&["run"]);
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn native_function_counts_can_exceed_the_former_shared_evidence_table() {
    let mut source = String::new();
    for index in 0..2048 {
        source.push_str(&format!("function item{index}() -> UInt8 {{ 7 }}\n"));
    }
    source.push_str("function main() -> UInt8 { if item2047() == 7 { 0 } else { 1 } }\n");
    let package = Package::new(&source);
    package.succeed(&["run"]);
}

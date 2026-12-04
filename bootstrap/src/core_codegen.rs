// Copyright Bret Taylor

//! Direct Darwin AArch64 lowering for the typed executable core.
//! Recursive executable structure is lowered by a heap-backed continuation stack.

use std::fmt::{Arguments, Write};

#[cfg(test)]
mod deep_tests;
mod lowering;

use crate::{
    host::{Import, Projection},
    ir::{
        AllocationError, ArithmeticError, Binary, Block, CALL_PARAMETER_LIMIT, CALL_WORD_LIMIT,
        CHANNEL_HEADER_BYTES, Callee, ChannelOperation, CheckedOperation, Element, Expr, ExprKind,
        Function, Program, Stmt, TagArm, Ty,
    },
    proof::Predicate,
    target::Target,
};

// The live mapping contains a host thread ID, reserved scheduler word, and
// disjoint machine-word views for the worker input and output.
const MUTEX_CONTEXT_BYTES: u64 = 88;
const MUTEX_STATE_OFFSET: usize = 24;
const TASK_INPUT_OFFSET: usize = 16;
const TASK_OUTPUT_OFFSET: usize = TASK_INPUT_OFFSET + 8 * 8;
const TASK_CONTEXT_BYTES: u64 = (TASK_OUTPUT_OFFSET + 8 * 8) as u64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum LinuxNative {
    Static,
    Sqlite,
    Tls,
}

impl LinuxNative {
    fn allows(self, import: Import) -> bool {
        use crate::host::Library;
        matches!(
            (self, import.library()),
            (Self::Sqlite, Library::LibSqlite3) | (Self::Tls, Library::LibTlsEngine)
        )
    }
}

#[cfg(test)]
pub(crate) fn generate(program: &Program) -> Result<String, String> {
    generate_for_target(program, false, Target::DarwinArm64)
}

pub(crate) fn generate_for_target(
    program: &Program,
    debug_traps: bool,
    target: Target,
) -> Result<String, String> {
    generate_image(program, debug_traps, target, LinuxNative::Static, false)
}

pub(crate) fn generate_linux_sqlite(
    program: &Program,
    reachable_only: bool,
) -> Result<String, String> {
    generate_image(
        program,
        false,
        Target::LinuxArm64,
        LinuxNative::Sqlite,
        reachable_only,
    )
}

pub(crate) fn generate_linux_tls(program: &Program) -> Result<String, String> {
    generate_image(program, false, Target::LinuxArm64, LinuxNative::Tls, true)
}

fn generate_image(
    program: &Program,
    debug_traps: bool,
    target: Target,
    linux_native: LinuxNative,
    reachable_only: bool,
) -> Result<String, String> {
    let entry_id = program.executable_entry()?;
    let entry = program
        .functions
        .get(entry_id)
        .ok_or("missing entry point")?;
    if entry.parameters != 0 || !matches!(entry.result, Ty::Unsigned(8) | Ty::Unit) {
        return Err("the native entry point requires no arguments and returns UInt8 or ()".into());
    }

    let included = if reachable_only {
        let mut included = vec![false; program.functions.len()];
        let mut remaining = vec![entry_id];
        while let Some(function) = remaining.pop() {
            if !included[function] {
                included[function] = true;
                remaining.extend(program.functions[function].calls.iter().copied());
            }
        }
        Some(included)
    } else {
        None
    };
    generate_functions(
        program,
        debug_traps,
        target,
        linux_native,
        included.as_deref(),
        String::from(".text\n.globl _main\n"),
    )
}

pub(crate) fn check_linux_operations(program: &Program) -> Result<(), String> {
    generate_functions(
        program,
        false,
        Target::LinuxArm64,
        LinuxNative::Static,
        None,
        String::new(),
    )
    .map(|_| ())
}

fn generate_functions(
    program: &Program,
    debug_traps: bool,
    target: Target,
    linux_native: LinuxNative,
    included: Option<&[bool]>,
    mut assembly: String,
) -> Result<String, String> {
    let mut next_label = 0;
    for (id, function) in program.functions.iter().enumerate() {
        if included.is_some_and(|defined| !defined[id]) {
            continue;
        }
        let code = Generator::new(program, &mut next_label, debug_traps, target, linux_native)
            .function(id, function)
            .map_err(|error| format!("lowering {}: {error}", function.name))?;
        assembly.push_str(&code);
    }
    Ok(assembly)
}

const LINUX_HOST_SCOPE: &str = "Linux packages do not support host I/O beyond byte I/O, memory allocation, clocks, checked file and process operations, TCP, entropy, and pipes";

pub fn symbol(program: &Program, id: usize) -> String {
    if Some(id) == program.entry {
        "_main".into()
    } else {
        format!("_truss_function_{id}")
    }
}

fn width(bits: u8) -> Result<usize, String> {
    match bits {
        8 | 16 | 32 | 64 => Ok(usize::from(bits) / 8),
        _ => Err(format!("unsupported native integer width {bits}")),
    }
}

fn memory_instruction(load: bool, bits: u8) -> Result<(&'static str, &'static str), String> {
    match (load, bits) {
        (true, 8) => Ok(("ldrb", "w")),
        (true, 16) => Ok(("ldrh", "w")),
        (true, 32) => Ok(("ldr", "w")),
        (true, 64) => Ok(("ldr", "x")),
        (false, 8) => Ok(("strb", "w")),
        (false, 16) => Ok(("strh", "w")),
        (false, 32) => Ok(("str", "w")),
        (false, 64) => Ok(("str", "x")),
        _ => Err(format!("unsupported native memory access width {bits}")),
    }
}

#[derive(Clone, Copy)]
struct Slot {
    offset: usize,
    words: usize,
    borrowed_record: bool,
}

impl Slot {
    fn range(self, offset: usize, words: usize) -> Result<Self, String> {
        if offset > self.words || words > self.words - offset {
            return Err("core field exceeds aggregate layout".into());
        }
        Ok(Self {
            offset: self.offset + offset * 8,
            words,
            borrowed_record: false,
        })
    }
}

struct Generator<'a> {
    program: &'a Program,
    next_label: &'a mut usize,
    locals: Vec<Slot>,
    stack_bytes: usize,
    code: String,
    exit: usize,
    trap: Option<usize>,
    debug_traps: bool,
    target: Target,
    linux_native: LinuxNative,
    stable_file: bool,
    trap_span: Option<(u32, u32)>,
}

impl<'a> Generator<'a> {
    fn new(
        program: &'a Program,
        next_label: &'a mut usize,
        debug_traps: bool,
        target: Target,
        linux_native: LinuxNative,
    ) -> Self {
        let exit = *next_label;
        *next_label += 1;
        Self {
            program,
            next_label,
            locals: Vec::new(),
            stack_bytes: 0,
            code: String::new(),
            exit,
            trap: None,
            debug_traps,
            target,
            linux_native,
            stable_file: false,
            trap_span: None,
        }
    }

    fn function(mut self, id: usize, function: &Function) -> Result<String, String> {
        self.stable_file = matches!(
            function.proof.requires.first(),
            Some(Predicate::StableFile(_))
        );
        if function.parameters > function.locals.len() || function.parameters > CALL_PARAMETER_LIMIT
        {
            return Err("invalid native parameter count".into());
        }
        for ty in &function.locals {
            let slot = self.slot(*ty)?;
            self.locals.push(slot);
        }
        let result_words = function.result.words();
        let result_address = if result_words > CALL_WORD_LIMIT {
            let slot = self.slot(Ty::Unsigned(64))?;
            self.save(slot, 8);
            Some(slot)
        } else {
            None
        };
        let mut argument = 0;
        for i in 0..function.parameters {
            let slot = self.locals[i];
            for word in 0..slot.words {
                let register = if argument < CALL_WORD_LIMIT {
                    argument
                } else {
                    // x29 points at the callee's saved frame and link words.
                    let offset = 16 + (argument - CALL_WORD_LIMIT) * 8;
                    self.emit(format_args!("ldr x11, [x29, #{offset}]"));
                    11
                };
                self.stack_access("str", &format!("x{register}"), slot.offset + word * 8, 8);
                argument += 1;
            }
        }
        self.block(&function.body)?;
        self.place(self.exit);
        if let Some(slot) = result_address {
            self.load(slot, 9);
            self.copy_wide_value(result_words);
        }

        let mut assembly = format!(
            ".p2align 2\n{}:\n    stp x29, x30, [sp, #-16]!\n    mov x29, sp\n",
            symbol(self.program, id)
        );
        self.frame_setup(&mut assembly)?;
        assembly.push_str(&self.code);
        if Some(id) == self.program.entry && function.result == Ty::Unit {
            assembly.push_str("    mov w0, #0\n");
        }
        assembly.push_str("    mov sp, x29\n    ldp x29, x30, [sp], #16\n    ret\n");
        if let Some(trap) = self.trap {
            writeln!(assembly, "Ltruss{trap}:\n    brk #0").unwrap();
        }
        Ok(assembly)
    }

    fn frame_setup(&mut self, assembly: &mut String) -> Result<(), String> {
        let size = self
            .stack_bytes
            .checked_next_multiple_of(16)
            .ok_or("native stack frame alignment exceeds the address space")?;
        let pages = size / 4096;
        let remainder = size % 4096;
        if pages != 0 {
            let probe = self.label();
            // Touch each intervening page before moving further down the stack.
            writeln!(assembly, "    movz x9, #{}", pages & 0xffff).unwrap();
            for shift in [16, 32, 48] {
                let part = (pages >> shift) & 0xffff;
                if part != 0 {
                    writeln!(assembly, "    movk x9, #{part}, lsl #{shift}").unwrap();
                }
            }
            writeln!(assembly,
                "Ltruss{probe}:\n    sub sp, sp, #1, lsl #12\n    str xzr, [sp]\n    subs x9, x9, #1\n    b.ne Ltruss{probe}"
            ).unwrap();
        }
        if remainder != 0 {
            writeln!(assembly, "    sub sp, sp, #{remainder}").unwrap();
        }
        Ok(())
    }

    fn emit(&mut self, args: Arguments<'_>) {
        writeln!(self.code, "    {args}").unwrap();
    }

    fn label(&mut self) -> usize {
        let label = *self.next_label;
        *self.next_label += 1;
        label
    }

    fn place(&mut self, label: usize) {
        writeln!(self.code, "Ltruss{label}:").unwrap();
    }

    fn branch(&mut self, label: usize) {
        self.emit(format_args!("b Ltruss{label}"));
    }

    // The unconditional branch can reach a larger block than a conditional branch.
    fn branch_if(&mut self, inverse: &str, label: usize) {
        let skip = self.label();
        self.emit(format_args!("{inverse} Ltruss{skip}"));
        self.branch(label);
        self.place(skip);
    }

    fn trap_unless(&mut self, condition: &str) {
        if let Some((start, end)) = self.trap_span {
            let skip = self.label();
            self.emit(format_args!("{condition} Ltruss{skip}"));
            for part in [
                crate::source_map::TRAP_SOURCE_TAG,
                start & 65535,
                start >> 16,
                end & 65535,
                end >> 16,
            ] {
                self.emit(format_args!("movz xzr, #{part}"));
            }
            self.emit(format_args!("brk #0"));
            self.place(skip);
            return;
        }

        let trap = match self.trap {
            Some(label) => label,
            None => {
                let label = self.label();
                self.trap = Some(label);
                label
            }
        };
        self.branch_if(condition, trap);
    }

    fn reserve(&mut self, bytes: usize) -> Result<usize, String> {
        let offset = self
            .stack_bytes
            .checked_next_multiple_of(8)
            .ok_or("native stack frame alignment exceeds the address space")?;
        self.stack_bytes = offset
            .checked_add(bytes)
            .filter(|end| *end <= isize::MAX as usize)
            .ok_or("native stack frame exceeds the address space")?;
        Ok(offset)
    }

    fn slot(&mut self, ty: Ty) -> Result<Slot, String> {
        let words = ty.words();
        Ok(Slot {
            offset: self.reserve(words * 8)?,
            words,
            borrowed_record: ty.record_pointee().is_some(),
        })
    }

    fn local(&self, id: usize) -> Result<Slot, String> {
        self.locals
            .get(id)
            .copied()
            .ok_or_else(|| format!("unknown core local {id}"))
    }

    fn address(&mut self, register: &str, offset: usize) {
        if offset < 4096 {
            self.emit(format_args!("add {register}, sp, #{offset}"));
        } else {
            self.number("x12", offset as u64);
            self.emit(format_args!("add {register}, sp, x12"));
        }
    }

    fn stack_access(&mut self, instruction: &str, register: &str, offset: usize, bytes: usize) {
        if offset / bytes < 4096 && offset.is_multiple_of(bytes) {
            self.emit(format_args!("{instruction} {register}, [sp, #{offset}]"));
        } else {
            self.address("x12", offset);
            self.emit(format_args!("{instruction} {register}, [x12]"));
        }
    }

    fn save(&mut self, slot: Slot, register: usize) {
        if slot.words > CALL_WORD_LIMIT {
            debug_assert_eq!(register, 0);
            self.address("x9", slot.offset);
            self.copy_wide_value(slot.words);
            return;
        }
        for word in 0..slot.words {
            self.stack_access(
                "str",
                &format!("x{}", register + word),
                slot.offset + 8 * word,
                8,
            );
        }
    }

    fn load(&mut self, slot: Slot, register: usize) {
        if slot.words > CALL_WORD_LIMIT {
            debug_assert_eq!(register, 0);
            self.address("x0", slot.offset);
            return;
        }
        for word in 0..slot.words {
            self.stack_access(
                "ldr",
                &format!("x{}", register + word),
                slot.offset + 8 * word,
                8,
            );
        }
    }

    // Wide expression values are addressed by x0. Copy them without placing
    // their words in the argument registers or clobbering the source pointer.
    fn copy_wide_value(&mut self, words: usize) {
        for word in 0..words {
            let offset = word * 8;
            self.emit(format_args!("ldr x11, [x0, #{offset}]"));
            self.emit(format_args!("str x11, [x9, #{offset}]"));
        }
    }

    fn temp(&mut self, ty: Ty) -> Result<Slot, String> {
        let slot = self.slot(ty)?;
        self.save(slot, 0);
        Ok(slot)
    }

    fn number(&mut self, register: &str, value: u64) {
        self.emit(format_args!("movz {register}, #{}", value & 0xffff));
        for shift in [16, 32, 48] {
            let part = (value >> shift) & 0xffff;
            if part != 0 {
                self.emit(format_args!("movk {register}, #{part}, lsl #{shift}"));
            }
        }
    }

    fn set_record_field(&mut self, local: usize, offset: usize, value: Ty) -> Result<(), String> {
        let slot = self.local(local)?;
        if let Ty::Array { element, len } = value {
            self.record_address(local, offset, 9)?;
            self.copy_inline_array(element, len)?;
        } else if slot.borrowed_record {
            self.record_address(local, offset, 9)?;
            if value.words() > CALL_WORD_LIMIT {
                self.copy_wide_value(value.words());
            } else {
                for word in 0..value.words() {
                    self.emit(format_args!("str x{word}, [x9, #{}]", word * 8));
                }
            }
        } else {
            self.save(slot.range(offset, value.words())?, 0);
        }
        Ok(())
    }

    // x0 points at the initialized source array and x9 at the inline field.
    fn copy_inline_array(&mut self, element: Element, len: usize) -> Result<(), String> {
        if len == 0 {
            return Ok(());
        }
        let Some(element) = element.ty().integer_bits() else {
            return Err("inline arrays require integer elements".into());
        };
        let bytes = width(element)?;
        let (load, register) = memory_instruction(true, element)?;
        let (store, _) = memory_instruction(false, element)?;
        let next = self.label();
        self.number("x10", len as u64);
        self.place(next);
        self.emit(format_args!("{load} {register}11, [x0], #{bytes}"));
        self.emit(format_args!("{store} {register}11, [x9], #{bytes}"));
        self.emit(format_args!("subs x10, x10, #1"));
        self.emit(format_args!("b.ne Ltruss{next}"));
        Ok(())
    }

    fn record_address(
        &mut self,
        local: usize,
        offset: usize,
        register: usize,
    ) -> Result<(), String> {
        let slot = self.local(local)?;
        let bytes = offset * 8;
        if slot.borrowed_record {
            self.load(slot, register);
            if bytes != 0 {
                self.emit(format_args!("add x{register}, x{register}, #{bytes}"));
            }
        } else {
            self.address(&format!("x{register}"), slot.offset + bytes);
        }
        Ok(())
    }

    // x9 holds the base and the caller has checked the index in element units.
    fn element_address(
        &mut self,
        result: &str,
        index: &str,
        element: Element,
    ) -> Result<(), String> {
        let bytes = element.bytes().ok_or("invalid native sequence element")?;
        if bytes.is_power_of_two() {
            let shift = bytes.trailing_zeros();
            self.emit(format_args!("add {result}, x9, {index}, lsl #{shift}"));
        } else {
            self.number("x12", bytes as u64);
            self.emit(format_args!("mul x12, {index}, x12"));
            self.emit(format_args!("add {result}, x9, x12"));
        }
        Ok(())
    }

    // x9 holds the destination, and the copied value occupies x0 through x7.
    fn write_element(&mut self, element: Element) -> Result<(), String> {
        match element {
            Element::Unsigned(bits) | Element::Signed(bits) => {
                let (store, register) = memory_instruction(false, bits)?;
                self.emit(format_args!("{store} {register}0, [x9]"));
            }
            _ => {
                for word in 0..element.ty().words() {
                    self.emit(format_args!("str x{word}, [x9, #{}]", word * 8));
                }
            }
        }
        Ok(())
    }

    fn read_element(&mut self, element: Element, destination: usize) -> Result<(), String> {
        match element {
            Element::Unsigned(bits) | Element::Signed(bits) => {
                let (load, register) = memory_instruction(true, bits)?;
                self.emit(format_args!("{load} {register}{destination}, [x9]"));
            }
            _ => {
                for word in 0..element.ty().words() {
                    self.emit(format_args!(
                        "ldr x{}, [x9, #{}]",
                        destination + word,
                        word * 8
                    ));
                }
            }
        }
        Ok(())
    }

    fn extend_sign(&mut self, result: &str, source: &str, bits: u8) {
        if bits < 64 {
            self.emit(format_args!("sbfm {result}, {source}, #0, #{}", bits - 1));
        } else if result != source {
            self.emit(format_args!("mov {result}, {source}"));
        }
    }

    fn truncate(&mut self, bits: u8) {
        if bits < 64 {
            self.emit(format_args!("and x0, x0, #{}", (1_u64 << bits) - 1));
        }
    }

    fn require_signed_fit(&mut self, bits: u8) {
        if bits < 64 {
            let boundary = 1_u64 << (bits - 1);
            self.number("x10", 0_u64.wrapping_sub(boundary));
            self.emit(format_args!("cmp x0, x10"));
            self.trap_unless("b.ge");
            self.number("x10", boundary - 1);
            self.emit(format_args!("cmp x0, x10"));
            self.trap_unless("b.le");
        }
    }

    fn cast(&mut self, source: Ty, target: Ty, checked: bool) -> Result<(), String> {
        let source_bits = source.integer_bits().ok_or("invalid conversion source")?;
        let target_bits = target.integer_bits().ok_or("invalid conversion target")?;
        if let Ty::Signed(_) = source {
            self.extend_sign("x0", "x0", source_bits);
            if checked {
                if matches!(target, Ty::Signed(_)) {
                    self.require_signed_fit(target_bits);
                } else {
                    self.emit(format_args!("cmp x0, #0"));
                    self.trap_unless("b.ge");
                    self.check_fit(target)?;
                }
            }
        } else if checked {
            if matches!(target, Ty::Signed(_)) {
                self.emit(format_args!("lsr x10, x0, #{}", target_bits - 1));
                self.trap_unless("cbz x10,");
            } else {
                self.check_fit(target)?;
            }
        }
        if !matches!((source, target), (Ty::Unsigned(_), Ty::Unsigned(_))) {
            self.truncate(target_bits);
        }
        Ok(())
    }

    fn checked_integer(
        &mut self,
        operation: CheckedOperation,
        target: Ty,
        source: Ty,
    ) -> Result<(), String> {
        let zero = if let CheckedOperation::Binary(op) = operation {
            if matches!(op, Binary::Divide | Binary::Modulo) {
                let label = self.label();
                self.branch_if("cbnz x0,", label);
                Some(label)
            } else {
                None
            }
        } else {
            None
        };

        // Only guards inside the operation become checked error outcomes.
        // The argument expressions have already run with the normal trap.
        let failed = self.label();
        let previous_trap = self.trap.replace(failed);
        let result = match operation {
            CheckedOperation::Binary(op) => self.arithmetic(op, target, true),
            CheckedOperation::Convert => self.cast(source, target, true),
        };
        self.trap = previous_trap;
        result?;

        let end = self.label();
        self.emit(format_args!("mov x1, x0"));
        self.emit(format_args!("mov x0, #0"));
        self.branch(end);

        if let Some(zero) = zero {
            self.place(zero);
            self.emit(format_args!("mov x0, #1"));
            self.number("x1", ArithmeticError::DivisionByZero as u64);
            self.branch(end);
        }

        self.place(failed);
        self.emit(format_args!("mov x0, #1"));
        let error = match operation {
            CheckedOperation::Binary(_) => ArithmeticError::Overflow,
            CheckedOperation::Convert => ArithmeticError::ConversionOutOfRange,
        };
        self.number("x1", error as u64);
        self.place(end);
        Ok(())
    }

    fn signed_arithmetic(&mut self, op: Binary, bits: u8, checked: bool) -> Result<(), String> {
        self.extend_sign("x9", "x9", bits);
        self.extend_sign("x0", "x0", bits);
        match op {
            Binary::Add | Binary::Subtract => {
                let guard = checked && bits == 64;
                let instruction = match (op, guard) {
                    (Binary::Add, true) => "adds",
                    (Binary::Add, false) => "add",
                    (_, true) => "subs",
                    (_, false) => "sub",
                };
                self.emit(format_args!("{instruction} x0, x9, x0"));
                if guard {
                    self.trap_unless("b.vc");
                }
            }
            Binary::Multiply => {
                let guard = checked && bits == 64;
                if guard {
                    self.emit(format_args!("smulh x10, x9, x0"));
                }
                self.emit(format_args!("mul x0, x9, x0"));
                if guard {
                    self.emit(format_args!("sbfm x9, x0, #63, #63"));
                    self.emit(format_args!("cmp x10, x9"));
                    self.trap_unless("b.eq");
                }
            }
            Binary::Divide | Binary::Modulo => self.signed_division(op, bits, checked),
            _ => return Err("invalid signed integer operation".into()),
        }
        if checked {
            self.require_signed_fit(bits);
        }
        self.truncate(bits);
        Ok(())
    }

    // SDIV truncates toward zero. Adjust the quotient and remainder together
    // when the initial remainder is negative. The divisor can be INT64_MIN.
    fn signed_division(&mut self, op: Binary, bits: u8, checked: bool) {
        self.trap_unless("cbnz x0,");
        if checked && op == Binary::Divide && bits == 64 {
            let safe = self.label();
            self.number("x10", u64::MAX);
            self.emit(format_args!("cmp x0, x10"));
            self.emit(format_args!("b.ne Ltruss{safe}"));
            self.number("x10", 1_u64 << 63);
            self.emit(format_args!("cmp x9, x10"));
            self.trap_unless("b.ne");
            self.place(safe);
        }
        self.emit(format_args!("sdiv x10, x9, x0"));
        self.emit(format_args!("msub x11, x10, x0, x9"));
        let finish = self.label();
        let negative_divisor = self.label();
        self.emit(format_args!("cmp x11, #0"));
        self.emit(format_args!("b.ge Ltruss{finish}"));
        self.emit(format_args!("cmp x0, #0"));
        self.emit(format_args!("b.lt Ltruss{negative_divisor}"));
        self.emit(format_args!("add x11, x11, x0"));
        self.emit(format_args!("sub x10, x10, #1"));
        self.branch(finish);
        self.place(negative_divisor);
        self.emit(format_args!("sub x11, x11, x0"));
        self.emit(format_args!("add x10, x10, #1"));
        self.place(finish);
        let result = if op == Binary::Divide { "x10" } else { "x11" };
        self.emit(format_args!("mov x0, {result}"));
    }

    fn check_fit(&mut self, ty: Ty) -> Result<(), String> {
        let Ty::Unsigned(bits) = ty else {
            return Err("checked arithmetic requires an unsigned core type".into());
        };
        width(bits)?;
        if bits < 64 {
            self.emit(format_args!("lsr x10, x0, #{bits}"));
            self.trap_unless("cbz x10,");
        }
        Ok(())
    }

    fn finish_binary(&mut self, op: Binary, ty: Ty, checked: bool) -> Result<(), String> {
        let signed = matches!(ty, Ty::Signed(_));
        let condition = match op {
            Binary::Equal => "eq",
            Binary::NotEqual => "ne",
            Binary::Less => {
                if signed {
                    "lt"
                } else {
                    "lo"
                }
            }
            Binary::LessEqual => {
                if signed {
                    "le"
                } else {
                    "ls"
                }
            }
            Binary::Greater => {
                if signed {
                    "gt"
                } else {
                    "hi"
                }
            }
            Binary::GreaterEqual => {
                if signed {
                    "ge"
                } else {
                    "hs"
                }
            }
            _ => return self.arithmetic(op, ty, checked),
        };
        if let Ty::Signed(bits) = ty
            && !matches!(op, Binary::Equal | Binary::NotEqual)
        {
            self.extend_sign("x9", "x9", bits);
            self.extend_sign("x0", "x0", bits);
        }
        self.emit(format_args!("cmp x9, x0"));
        self.emit(format_args!("cset x0, {condition}"));
        Ok(())
    }

    fn arithmetic(&mut self, op: Binary, ty: Ty, checked: bool) -> Result<(), String> {
        if op.bitwise() {
            let bits = ty
                .integer_bits()
                .ok_or("bit operation requires an integer")?;
            let signed = matches!(ty, Ty::Signed(_));
            if op.shifts() {
                self.emit(format_args!("cmp x0, #{bits}"));
                self.trap_unless("b.lo");
            }
            let instruction = match op {
                Binary::BitAnd => "and",
                Binary::BitOr => "orr",
                Binary::BitXor => "eor",
                Binary::ShiftLeft => "lslv",
                Binary::ShiftRight if signed => {
                    self.extend_sign("x9", "x9", bits);
                    "asrv"
                }
                Binary::ShiftRight => "lsrv",
                _ => unreachable!(),
            };
            self.emit(format_args!("{instruction} x0, x9, x0"));
            if op == Binary::ShiftLeft || signed && op == Binary::ShiftRight {
                self.truncate(bits);
            }
            return Ok(());
        }
        if let Ty::Signed(bits) = ty {
            self.signed_arithmetic(op, bits, checked)?;
            return Ok(());
        }
        match op {
            Binary::Add if checked => {
                self.emit(format_args!("adds x0, x9, x0"));
                self.trap_unless("b.lo");
            }
            Binary::Add => self.emit(format_args!("add x0, x9, x0")),
            Binary::Subtract if checked => {
                self.emit(format_args!("subs x0, x9, x0"));
                self.trap_unless("b.hs");
            }
            Binary::Subtract => self.emit(format_args!("sub x0, x9, x0")),
            Binary::Multiply => {
                if checked && ty == Ty::Unsigned(64) {
                    self.emit(format_args!("umulh x10, x9, x0"));
                    self.trap_unless("cbz x10,");
                }
                self.emit(format_args!("mul x0, x9, x0"));
            }
            Binary::Divide | Binary::Modulo => {
                self.trap_unless("cbnz x0,");
                if op == Binary::Divide {
                    self.emit(format_args!("udiv x0, x9, x0"));
                } else {
                    self.emit(format_args!("udiv x10, x9, x0"));
                    self.emit(format_args!("msub x0, x10, x0, x9"));
                }
            }
            _ => return Err("unsupported core arithmetic operation".into()),
        }
        if checked {
            self.check_fit(ty)?;
        }
        Ok(())
    }

    fn finish_call(&mut self, callee: &Callee, slots: Vec<Slot>) -> Result<(), String> {
        if self.target == Target::LinuxArm64
            && self.stable_file
            && matches!(callee, Callee::External(Import::FileReadAt))
        {
            return Err("a stable Linux file read requires linux_stable_read_at".into());
        }
        if self.linux_native == LinuxNative::Tls
            && let Callee::External(import) = *callee
            && !self.linux_native.allows(import)
            && !crate::elf_tls::allows_local(import)
        {
            return Err(format!(
                "Linux TLS image rejected host operation {}",
                import.name()
            ));
        }
        let static_concurrency = self.linux_native == LinuxNative::Static
            && matches!(
                callee,
                Callee::ParallelEach(_)
                    | Callee::Spawn { .. }
                    | Callee::Join { .. }
                    | Callee::RequestCancellation { .. }
                    | Callee::CancellationRequested
                    | Callee::Mutex(_)
            );
        if self.target == Target::LinuxArm64
            && !static_concurrency
            && !matches!(
                callee,
                Callee::Function(_)
                    | Callee::ReadByte
                    | Callee::WriteByte
                    | Callee::WriteErrorByte
                    | Callee::External(
                        Import::MemoryMap
                            | Import::MemoryUnmap
                            | Import::ClockMonotonic
                            | Import::WallClockSeconds
                            | Import::Read
                            | Import::Write
                            | Import::OpenChecked
                            | Import::RenameChecked
                            | Import::UnlinkChecked
                            | Import::MkdirChecked
                            | Import::Fchmod
                            | Import::Close
                            | Import::FileReadAt
                            | Import::LinuxStableReadAt
                            | Import::FileWriteAt
                            | Import::FileSync
                            | Import::FileResize
                            | Import::RegularFileLength
                            | Import::LinuxGetdents64
                            | Import::ProcessArgc
                            | Import::ProcessCopyArg
                            | Import::LinuxProcessRun
                            | Import::StoreDescriptorPath
                            | Import::ProcessImageUuid
                            | Import::Socket
                            | Import::BindIpv4
                            | Import::BindIpv6
                            | Import::Listen
                            | Import::Accept
                            | Import::SocketConnect
                            | Import::SocketConnectIpv6
                            | Import::BindUnix
                            | Import::SocketConnectUnix
                            | Import::LinuxUnixSocket
                            | Import::GetSocketNameIpv4
                            | Import::GetSocketNameIpv6
                            | Import::Recv
                            | Import::SendNoSignal
                            | Import::SetSocketReuse
                            | Import::SetIpv6Only
                            | Import::SocketPendingError
                            | Import::SocketShutdownWrite
                            | Import::SocketPoll
                            | Import::Entropy
                            | Import::PipeCreate
                            | Import::LinuxPipeWrite
                            | Import::ProcessFork
                            | Import::ProcessWait
                            | Import::ProcessTerminate
                            | Import::ProcessIdentity
                            | Import::ProcessParent
                            | Import::ProcessBlockTermination
                            | Import::ProcessTerminationPending
                            | Import::LinuxProcessPause
                            | Import::StoreOpenAt
                            | Import::StoreRenameAt
                            | Import::StoreUnlinkAt
                            | Import::LinuxPollBatch
                            | Import::LinuxSqliteVersion
                            | Import::LinuxEnvFind
                            | Import::EnvValueByte
                            | Import::LinuxSubprocessReplace
                            | Import::LinuxSubprocessSpawnStdio
                            | Import::LinuxUdpSocket
                            | Import::LinuxUdpSendTo
                            | Import::LinuxUdpRecvMsg
                            | Import::SignalMask
                            | Import::SignalTakePending
                    )
            )
            && !matches!(callee, Callee::External(import) if self.linux_native.allows(*import))
        {
            return Err(LINUX_HOST_SCOPE.into());
        }
        if let Callee::External(import) = *callee {
            return self.external_call(import, &slots);
        }
        if let Callee::Mutex(operation) = *callee {
            let [argument] = slots.as_slice() else {
                return Err("invalid mutex ABI arguments".into());
            };
            return self.mutex(operation, *argument);
        }
        if let Callee::Spawn { worker, .. } = *callee {
            let [input] = slots.as_slice() else {
                return Err("spawn must have one task input".into());
            };
            return self.spawn_task(worker, *input);
        }
        if let Callee::Join { result, .. } = *callee {
            let [context] = slots.as_slice() else {
                return Err("join must have one task handle".into());
            };
            return self.join_task(*context, result);
        }
        if let Callee::ParallelEach(worker) = *callee {
            let (left, right, shared) = match slots.as_slice() {
                [left, right] => (*left, *right, None),
                [left, right, shared] => (*left, *right, Some(*shared)),
                _ => return Err("invalid parallel_each ABI views".into()),
            };
            return self.parallel_each(worker, left, right, shared);
        }
        if let Callee::Function(id) = *callee {
            return self.call_function(id, &slots);
        }
        let mut register = 0;
        for slot in slots {
            self.load(slot, register);
            register += slot.words;
        }
        match *callee {
            Callee::Function(_)
            | Callee::External(_)
            | Callee::ParallelEach(_)
            | Callee::Spawn { .. }
            | Callee::Join { .. }
            | Callee::Mutex(_) => unreachable!(),
            Callee::CancellationRequested => {
                self.emit(format_args!("ldar x0, [x0]"));
            }
            Callee::RequestCancellation { .. } => {
                self.emit(format_args!("ldr x9, [x0]"));
                self.emit(format_args!("add x9, x9, #8"));
                self.number("x0", 1);
                self.emit(format_args!("stlr x0, [x9]"));
            }
            Callee::ReadByte => {
                self.emit(format_args!("bl _getchar"));
                self.emit(format_args!("cmp w0, #0"));
                self.emit(format_args!("mov w9, #256"));
                self.emit(format_args!("csel w0, w0, w9, ge"));
            }
            Callee::WriteByte => {
                self.emit(format_args!("bl _putchar"));
                self.emit(format_args!("cmp w0, #0"));
                self.trap_unless("b.ge");
            }
            Callee::WriteErrorByte => {
                let byte = self.temp(Ty::Unsigned(8))?;
                self.address("x1", byte.offset);
                self.emit(format_args!("mov x0, #2"));
                self.emit(format_args!("mov x2, #1"));
                self.emit(format_args!("bl _write"));
                self.emit(format_args!("cmp x0, #1"));
                self.trap_unless("b.eq");
            }
        }
        Ok(())
    }

    fn call_function(&mut self, id: usize, slots: &[Slot]) -> Result<(), String> {
        let result = self
            .program
            .functions
            .get(id)
            .ok_or_else(|| format!("unknown core function {id}"))?
            .result;
        let indirect_result = if result.words() > CALL_WORD_LIMIT {
            Some(self.slot(result)?)
        } else {
            None
        };
        let target = symbol(self.program, id);
        let spill_words = slots
            .iter()
            .map(|slot| slot.words)
            .sum::<usize>()
            .saturating_sub(CALL_WORD_LIMIT);
        let outgoing = (spill_words * 8).next_multiple_of(16);
        if outgoing != 0 {
            self.emit(format_args!("sub sp, sp, #{outgoing}"));
        }
        let mut argument = 0;
        for slot in slots {
            for word in 0..slot.words {
                // The outgoing area is below the caller's frame. The
                // argument expressions have all been evaluated into that frame.
                let offset = outgoing + slot.offset + word * 8;
                if argument < CALL_WORD_LIMIT {
                    self.stack_access("ldr", &format!("x{argument}"), offset, 8);
                } else {
                    self.stack_access("ldr", "x11", offset, 8);
                    self.stack_access("str", "x11", (argument - CALL_WORD_LIMIT) * 8, 8);
                }
                argument += 1;
            }
        }
        if let Some(slot) = indirect_result {
            self.address("x8", outgoing + slot.offset);
        }
        self.emit(format_args!("bl {target}"));
        if outgoing != 0 {
            self.emit(format_args!("add sp, sp, #{outgoing}"));
        }
        if let Some(slot) = indirect_result {
            self.load(slot, 0);
        }
        Ok(())
    }

    fn mutex(
        &mut self,
        operation: crate::ir::MutexOperation,
        argument: Slot,
    ) -> Result<(), String> {
        use crate::ir::MutexOperation::*;
        let Ty::Aggregate { id, words: 1 } = operation.handle() else {
            return Err("unknown mutex handle ABI".into());
        };
        let state = *self
            .program
            .mutex_states
            .get(&id)
            .ok_or("unknown mutex state ABI")?;
        if let Create { invariant, .. } = operation {
            return self.create_mutex(argument, invariant);
        }
        self.load(argument, 0);
        if !matches!(operation, Release { .. }) {
            self.emit(format_args!("ldr x0, [x0]"));
        }
        let context = self.temp(Ty::Unsigned(64))?;
        if matches!(operation, Release { .. }) {
            return self.release_mutex(context);
        }

        let busy = self.label();
        let done = self.label();
        self.emit(format_args!("bl _os_unfair_lock_trylock"));
        self.emit(format_args!("and x0, x0, #1"));
        self.emit(format_args!("cbz x0, Ltruss{busy}"));
        let (busy_tag, spare_words) = match operation {
            Share { .. } => {
                self.share_mutex(context, done);
                (0, 1)
            }
            Snapshot { .. } => {
                let saved = self.copy_mutex_state(context, state)?;
                self.unlock_mutex(context);
                self.load(saved, 1);
                self.number("x0", 1);
                (0, state.words())
            }
            Update { callback, .. } => {
                self.update_mutex(context, state, callback, done)?;
                (1, 0)
            }
            Create { .. } | Release { .. } => unreachable!(),
        };
        self.branch(done);
        self.place(busy);
        self.number("x0", busy_tag);
        for word in 1..=spare_words {
            self.number(&format!("x{word}"), 0);
        }
        self.place(done);
        Ok(())
    }

    fn create_mutex(&mut self, initial: Slot, invariant: usize) -> Result<(), String> {
        let invalid = self.label();
        let exhausted = self.label();
        let predicate = self.label();
        let done = self.label();
        let function = symbol(self.program, invariant);
        self.address("x0", initial.offset);
        self.emit(format_args!("bl {function}"));
        self.emit(format_args!("cbz x0, Ltruss{invalid}"));
        self.number("x0", MUTEX_CONTEXT_BYTES);
        let extent = self.temp(Ty::Unsigned(64))?;
        self.map_byte_region(extent);
        self.emit(format_args!("cbz x0, Ltruss{exhausted}"));
        self.emit(format_args!("mov x9, x0"));
        self.number("x10", 1);
        self.emit(format_args!("str x10, [x9, #8]"));
        self.emit(format_args!("adr x10, Ltruss{predicate}"));
        self.emit(format_args!("str x10, [x9, #16]"));
        self.load(initial, 0);
        self.write_mutex_state(initial.words);
        self.emit(format_args!("mov x1, x9"));
        self.number("x0", 0);
        self.branch(done);
        self.place(invalid);
        self.number("x0", 1);
        self.number("x1", 0);
        self.branch(done);
        self.place(exhausted);
        self.number("x0", 1);
        self.number("x1", 1);
        self.branch(done);
        self.place(predicate);
        self.emit(format_args!("stp x29, x30, [sp, #-16]!"));
        self.emit(format_args!("mov x29, sp"));
        self.emit(format_args!("bl {function}"));
        self.emit(format_args!("ldp x29, x30, [sp], #16"));
        self.emit(format_args!("ret"));
        self.place(done);
        Ok(())
    }

    fn copy_mutex_state(&mut self, context: Slot, state: Ty) -> Result<Slot, String> {
        self.load(context, 9);
        for word in 0..state.words() {
            self.emit(format_args!(
                "ldr x{word}, [x9, #{}]",
                MUTEX_STATE_OFFSET + 8 * word
            ));
        }
        self.temp(state)
    }

    fn write_mutex_state(&mut self, words: usize) {
        for word in 0..words {
            self.emit(format_args!(
                "str x{word}, [x9, #{}]",
                MUTEX_STATE_OFFSET + 8 * word
            ));
        }
    }

    fn unlock_mutex(&mut self, context: Slot) {
        self.load(context, 0);
        self.emit(format_args!("bl _os_unfair_lock_unlock"));
    }

    fn share_mutex(&mut self, context: Slot, done: usize) {
        let full = self.label();
        self.load(context, 9);
        self.emit(format_args!("ldr x10, [x9, #8]"));
        self.emit(format_args!("adds x10, x10, #1"));
        self.emit(format_args!("b.hs Ltruss{full}"));
        self.emit(format_args!("str x10, [x9, #8]"));
        self.unlock_mutex(context);
        self.load(context, 1);
        self.number("x0", 1);
        self.branch(done);
        self.place(full);
        self.unlock_mutex(context);
        self.number("x0", 0);
        self.number("x1", 0);
    }

    fn update_mutex(
        &mut self,
        context: Slot,
        state: Ty,
        callback: usize,
        done: usize,
    ) -> Result<(), String> {
        let rejected = self.label();
        let candidate = self.copy_mutex_state(context, state)?;
        self.address("x0", candidate.offset);
        let function = symbol(self.program, callback);
        self.emit(format_args!("bl {function}"));
        self.address("x0", candidate.offset);
        self.load(context, 9);
        self.emit(format_args!("ldr x8, [x9, #16]"));
        self.emit(format_args!("blr x8"));
        self.emit(format_args!("cbz x0, Ltruss{rejected}"));
        self.load(candidate, 0);
        self.load(context, 9);
        self.write_mutex_state(candidate.words);
        self.unlock_mutex(context);
        self.number("x0", 0);
        self.branch(done);
        self.place(rejected);
        self.unlock_mutex(context);
        self.number("x0", 2);
        Ok(())
    }

    fn release_mutex(&mut self, context: Slot) -> Result<(), String> {
        let last = self.label();
        let done = self.label();
        self.emit(format_args!("bl _os_unfair_lock_lock"));
        self.load(context, 9);
        self.emit(format_args!("ldr x10, [x9, #8]"));
        self.trap_unless("cbnz x10,");
        self.emit(format_args!("subs x10, x10, #1"));
        self.emit(format_args!("str x10, [x9, #8]"));
        self.emit(format_args!("b.eq Ltruss{last}"));
        self.unlock_mutex(context);
        self.branch(done);
        self.place(last);
        self.unlock_mutex(context);
        self.load(context, 0);
        self.number("x1", MUTEX_CONTEXT_BYTES);
        self.emit(format_args!("bl _munmap"));
        self.trap_unless("cbz w0,");
        self.place(done);
        Ok(())
    }

    fn spawn_task(&mut self, worker: usize, input: Slot) -> Result<(), String> {
        let worker_function = self
            .program
            .functions
            .get(worker)
            .ok_or("unknown task worker")?;
        let output_words = worker_function.result.words();
        let cancellable = worker_function.parameters == 2;
        if input.words == 0 || input.words > 7 || output_words > 8 {
            return Err("task exceeds the native value ABI".into());
        }
        let failure = self.label();
        let ready = self.label();
        let thunk = self.label();
        let done = self.label();
        self.number("x0", TASK_CONTEXT_BYTES);
        let extent = self.temp(Ty::Unsigned(64))?;
        self.map_byte_region(extent);
        self.emit(format_args!("cbz x0, Ltruss{failure}"));
        let context = self.temp(Ty::Unsigned(64))?;
        self.load(input, 0);
        self.load(context, 9);
        for word in 0..input.words {
            self.emit(format_args!(
                "str x{word}, [x9, #{}]",
                TASK_INPUT_OFFSET + 8 * word
            ));
        }
        self.emit(format_args!("mov x0, x9"));
        self.emit(format_args!("movz x1, #0"));
        self.emit(format_args!("adr x2, Ltruss{thunk}"));
        self.emit(format_args!("mov x3, x9"));
        self.emit(format_args!("bl _pthread_create"));
        self.emit(format_args!("cbz w0, Ltruss{ready}"));
        self.release_task_context(context);
        self.place(failure);
        self.number("x0", 1);
        self.load(input, 1);
        self.branch(done);
        self.place(ready);
        self.number("x0", 0);
        self.load(context, 1);
        for word in 2..input.words + 1 {
            self.number(&format!("x{word}"), 0);
        }
        self.branch(done);

        self.place(thunk);
        self.emit(format_args!("stp x29, x30, [sp, #-16]!"));
        self.emit(format_args!("mov x29, sp"));
        self.emit(format_args!("stp x19, x20, [sp, #-16]!"));
        self.emit(format_args!("mov x19, x0"));
        for word in 0..input.words {
            self.emit(format_args!(
                "ldr x{word}, [x19, #{}]",
                TASK_INPUT_OFFSET + 8 * word
            ));
        }
        if cancellable {
            self.emit(format_args!("add x{}, x19, #8", input.words));
        }
        let target = symbol(self.program, worker);
        self.emit(format_args!("bl {target}"));
        for word in 0..output_words {
            self.emit(format_args!(
                "str x{word}, [x19, #{}]",
                TASK_OUTPUT_OFFSET + 8 * word
            ));
        }
        self.emit(format_args!("movz x0, #0"));
        self.emit(format_args!("ldp x19, x20, [sp], #16"));
        self.emit(format_args!("ldp x29, x30, [sp], #16"));
        self.emit(format_args!("ret"));
        self.place(done);
        Ok(())
    }

    fn join_task(&mut self, context: Slot, result: Ty) -> Result<(), String> {
        if context.words != 1 || result.words() > 8 {
            return Err("invalid native join ABI".into());
        }
        self.load(context, 9);
        self.emit(format_args!("ldr x0, [x9]"));
        self.emit(format_args!("movz x1, #0"));
        self.emit(format_args!("bl _pthread_join"));
        self.trap_unless("cbz w0,");
        let saved = if result.words() == 0 {
            None
        } else {
            self.load(context, 9);
            for word in 0..result.words() {
                self.emit(format_args!(
                    "ldr x{word}, [x9, #{}]",
                    TASK_OUTPUT_OFFSET + 8 * word
                ));
            }
            Some(self.temp(result)?)
        };
        self.release_task_context(context);
        if let Some(saved) = saved {
            self.load(saved, 0);
        }
        Ok(())
    }

    fn release_task_context(&mut self, context: Slot) {
        self.load(context, 0);
        self.number("x1", TASK_CONTEXT_BYTES);
        self.emit(format_args!("bl _munmap"));
        self.trap_unless("cbz w0,");
    }

    fn parallel_each(
        &mut self,
        worker: usize,
        left: Slot,
        right: Slot,
        shared: Option<Slot>,
    ) -> Result<(), String> {
        if [Some(left), Some(right), shared]
            .into_iter()
            .flatten()
            .any(|slot| slot.words != 2)
            || self.program.functions.get(worker).is_none()
        {
            return Err("invalid parallel_each ABI".into());
        }
        let thunk = self.label();
        let failure = self.label();
        let done = self.label();
        let target = symbol(self.program, worker);
        // Thread handle, context pointer data, and alignment padding all
        // remain in the caller frame until the unique join completes.
        self.load(left, 0);
        self.load(right, 2);
        let size = if let Some(view) = shared {
            self.load(view, 4);
            64
        } else {
            48
        };
        self.emit(format_args!("sub sp, sp, #{size}"));
        self.emit(format_args!("stp x0, x1, [sp, #16]"));
        self.emit(format_args!("stp x2, x3, [sp, #32]"));
        if shared.is_some() {
            self.emit(format_args!("stp x4, x5, [sp, #48]"));
        }
        self.emit(format_args!("add x0, sp, #0"));
        self.emit(format_args!("movz x1, #0"));
        self.emit(format_args!("adr x2, Ltruss{thunk}"));
        self.emit(format_args!("add x3, sp, #16"));
        self.emit(format_args!("bl _pthread_create"));
        self.emit(format_args!("cbnz w0, Ltruss{failure}"));
        self.emit(format_args!("ldp x0, x1, [sp, #32]"));
        if shared.is_some() {
            self.emit(format_args!("ldp x2, x3, [sp, #48]"));
        }
        self.emit(format_args!("bl {target}"));
        self.emit(format_args!("ldr x0, [sp]"));
        self.emit(format_args!("movz x1, #0"));
        self.emit(format_args!("bl _pthread_join"));
        // A failure to join the admitted handle invalidates the host
        // premise. Returning would release a potentially still-live loan.
        self.trap_unless("cbz w0,");
        self.emit(format_args!("add sp, sp, #{size}"));
        self.emit(format_args!("movz x0, #1"));
        self.branch(done);
        self.place(failure);
        self.emit(format_args!("add sp, sp, #{size}"));
        self.emit(format_args!("movz x0, #0"));
        self.branch(done);
        self.place(thunk);
        self.emit(format_args!("stp x29, x30, [sp, #-16]!"));
        self.emit(format_args!("mov x29, sp"));
        if shared.is_some() {
            self.emit(format_args!("ldp x2, x3, [x0, #32]"));
        }
        self.emit(format_args!("ldp x0, x1, [x0]"));
        self.emit(format_args!("bl {target}"));
        self.emit(format_args!("movz x0, #0"));
        self.emit(format_args!("ldp x29, x30, [sp], #16"));
        self.emit(format_args!("ret"));
        self.place(done);
        Ok(())
    }

    fn external_call(&mut self, import: Import, slots: &[Slot]) -> Result<(), String> {
        if import == Import::MemoryMap {
            self.map_byte_region(slots[0]);
            return Ok(());
        }
        if import == Import::MemoryUnmap {
            self.unmap_byte_region(slots[0]);
            return Ok(());
        }
        let abi = import
            .external_abi()
            .ok_or("invalid native external import")?;
        let checked_path = import
            .checked_path()
            .map(|(operation, status)| (operation, status, self.label(), self.label()));
        let operation = checked_path.map_or(import, |(operation, ..)| operation);
        let mut register = 0;
        let mut stack_word = false;
        for (index, &slot) in slots.iter().enumerate() {
            let projection = abi
                .projections
                .iter()
                .find_map(|&(parameter, projection)| (index == parameter).then_some(projection));
            match projection {
                Some(Projection::CString) => {
                    self.load(slot, register);
                    let length = register + 1;
                    if let Some((_, _, invalid, _)) = checked_path {
                        self.emit(format_args!("cbz x{length}, Ltruss{invalid}"));
                    } else {
                        self.trap_unless(&format!("cbnz x{length},"));
                    }
                    self.emit(format_args!("sub x9, x{length}, #1"));
                    self.emit(format_args!("ldrb w9, [x{register}, x9]"));
                    if let Some((_, _, invalid, _)) = checked_path {
                        self.emit(format_args!("cbnz w9, Ltruss{invalid}"));
                    } else {
                        self.trap_unless("cbz w9,");
                    }
                    register += 1;
                }
                Some(Projection::FixedSlice(count)) => {
                    self.load(slot, register);
                    self.emit(format_args!("cmp x{}, #{count}", register + 1));
                    self.trap_unless("b.eq");
                    register += 1;
                }
                Some(Projection::ExactSliceExtent(count)) => {
                    self.load(slot, register);
                    self.emit(format_args!("cmp x{}, #{count}", register + 1));
                    self.trap_unless("b.eq");
                    register += slot.words;
                }
                Some(Projection::VariadicWord) => {
                    if stack_word {
                        return Err("audited ABI supports one variadic argument".into());
                    }
                    self.load(slot, 11);
                    stack_word = true;
                }
                None => {
                    self.load(slot, register);
                    register += slot.words;
                }
            }
        }
        if stack_word {
            self.emit(format_args!("sub sp, sp, #16"));
            self.emit(format_args!("str w11, [sp]"));
        }
        if let Some(family) = operation.dns_family() {
            self.dns_lookup(family);
        } else if crate::host::emit_security_projection(&mut self.code, operation)
            || crate::host::emit_sqlite_projection(&mut self.code, operation)
            || crate::host::emit_pipe_projection(&mut self.code, operation)
        {
            // The adapter has emitted the platform-specific ABI projection.
        } else if operation == Import::SetIpv6Only && self.target == Target::LinuxArm64 {
            self.emit(format_args!("bl _truss_ipv6_only"));
        } else if let Some(adapter) = socket_external_assembly(operation) {
            self.code.push_str(adapter);
        } else if let Some(adapter) = worker_external_assembly(operation) {
            self.code.push_str(adapter);
        } else if operation == Import::SignalMask {
            self.code.push_str(include_str!("darwin_signal_mask.s"));
        } else if operation == Import::SignalTakePending {
            self.code.push_str(include_str!("darwin_signal_take.s"));
        } else if operation == Import::RegularFileLength {
            self.code.push_str(
                "    sub sp, sp, #144\n    add x1, sp, #0\n    bl _fstat\n    cmp w0, #0\n    b.ne 1f\n\
                 ldrh w9, [sp, #4]\n    movz x10, #61440\n    and x9, x9, x10\n\
                 movz x10, #32768\n    cmp x9, x10\n    b.ne 1f\n    ldr x0, [sp, #96]\n\
                 cmp x0, #0\n    b.ge 2f\n1:\n    movz x0, #65535\n\
                 movk x0, #65535, lsl #16\n    movk x0, #65535, lsl #32\n    movk x0, #65535, lsl #48\n\
                 2:\n    add sp, sp, #144\n",
            );
        } else if operation == Import::LinuxGetdents64 {
            if self.target != Target::LinuxArm64 {
                return Err("linux_getdents64 requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _getdents64\n");
        } else if operation == Import::LinuxProcessRun {
            if self.target != Target::LinuxArm64 {
                return Err("linux_process_run requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_process_run\n");
        } else if operation == Import::LinuxStableReadAt {
            if self.target != Target::LinuxArm64 {
                return Err("linux_stable_read_at requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_stable_read_at\n");
        } else if operation == Import::LinuxPipeWrite {
            if self.target != Target::LinuxArm64 {
                return Err("linux_pipe_write requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_pipe_write\n");
        } else if operation == Import::LinuxProcessPause {
            if self.target != Target::LinuxArm64 {
                return Err("linux_process_pause requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_process_pause\n");
        } else if operation == Import::LinuxSqliteVersion {
            if self.linux_native != LinuxNative::Sqlite {
                return Err(
                    "linux_sqlite_version requires the approved Linux SQLite probe mode".into(),
                );
            }
            self.code.push_str("    bl _sqlite3_libversion_number\n");
        } else if operation == Import::DarwinPollBatch {
            self.code.push_str(include_str!("darwin_poll_batch.s"));
        } else if operation == Import::DarwinUdpSendTo {
            if self.target != Target::DarwinArm64 {
                return Err("darwin_udp_sendto requires the ARM64 Darwin target".into());
            }
            self.code.push_str(include_str!("darwin_udp_sendto.s"));
        } else if operation == Import::DarwinUdpRecvMsg {
            if self.target != Target::DarwinArm64 {
                return Err("darwin_udp_recvmsg requires the ARM64 Darwin target".into());
            }
            self.code.push_str(include_str!("darwin_udp_recvmsg.s"));
        } else if operation == Import::LinuxPollBatch {
            if self.target != Target::LinuxArm64 {
                return Err("linux_poll_batch requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_poll_batch\n");
        } else if operation == Import::DarwinEnvFind {
            self.code.push_str(include_str!("darwin_env_find.s"));
            self.code.push_str(include_str!("env_find.s"));
        } else if operation == Import::LinuxEnvFind {
            if self.target != Target::LinuxArm64 {
                return Err("env_linux_find requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_env_find\n");
        } else if operation == Import::EnvValueByte {
            self.code.push_str(include_str!("env_value_byte.s"));
        } else if operation == Import::DarwinSubprocessSpawnStdio {
            if self.target != Target::DarwinArm64 {
                return Err(
                    "darwin_subprocess_spawn_stdio requires the ARM64 Darwin target".into(),
                );
            }
            self.code.push_str(include_str!("darwin_spawn_stdio.s"));
        } else if operation == Import::DarwinSubprocessReplace {
            self.code.push_str(include_str!("darwin_subprocess.s"));
        } else if operation == Import::LinuxSubprocessSpawnStdio {
            if self.target != Target::LinuxArm64 {
                return Err("linux_subprocess_spawn_stdio requires the ARM64 Linux target".into());
            }
            self.code
                .push_str("    bl _truss_linux_subprocess_spawn_stdio\n");
        } else if operation == Import::LinuxSubprocessReplace {
            if self.target != Target::LinuxArm64 {
                return Err("linux_subprocess_replace requires the ARM64 Linux target".into());
            }
            self.code
                .push_str("    bl _truss_linux_subprocess_replace\n");
        } else if operation == Import::LinuxUnixSocket {
            if self.target != Target::LinuxArm64 {
                return Err("linux_unix_socket requires the ARM64 Linux target".into());
            }
            self.code.push_str("    bl _truss_linux_unix_socket\n");
        } else if matches!(
            operation,
            Import::LinuxUdpSocket | Import::LinuxUdpSendTo | Import::LinuxUdpRecvMsg
        ) {
            if self.target != Target::LinuxArm64 {
                return Err("Linux UDP adapter requires the ARM64 Linux target".into());
            }
            let name = operation.name();
            self.emit(format_args!("bl _truss_{name}"));
        } else if operation == Import::ProcessImageUuid && self.target == Target::LinuxArm64 {
            self.code.push_str("    bl _truss_linux_image_identity\n");
        } else if operation == Import::WallClockSeconds {
            self.code.push_str("    movz x0, #0\n    bl _time\n");
        } else if let Some(adapter) = operation.trusted_store_assembly() {
            self.code.push_str(adapter);
        } else if let Some(symbol) = operation.symbol() {
            self.emit(format_args!("bl {symbol}"));
        } else if let Some(adapter) = process_external_assembly(operation) {
            self.code.push_str(adapter);
        } else {
            return Err("audited external import is missing a native target".into());
        }
        if stack_word {
            self.emit(format_args!("add sp, sp, #16"));
        }
        if abi.result == Ty::Unsigned(32) {
            self.emit(format_args!("mov w0, w0"));
        }
        if let Some((_, status, invalid, done)) = checked_path {
            self.branch(done);
            self.place(invalid);
            self.number("x0", status);
            self.place(done);
        }
        Ok(())
    }

    fn dns_lookup(&mut self, family: u32) {
        let (address_bytes, start, copied_bytes) =
            if family == 2 { (16, 4, 4) } else { (28, 8, 20) };
        self.emit(format_args!("cmp x1, #2"));
        self.trap_unless("b.hs");
        self.emit(format_args!("cmp x1, #254"));
        self.trap_unless("b.ls");
        self.emit(format_args!("sub x9, x1, #1"));
        self.emit(format_args!("ldrb w9, [x0, x9]"));
        self.trap_unless("cbz x9,");
        self.emit(format_args!("cmp x3, #{copied_bytes}"));
        self.trap_unless("b.eq");

        let done = self.label();
        let empty = self.label();
        let malformed = self.label();
        let release = self.label();
        self.emit(format_args!("sub sp, sp, #64"));
        // Zero the hints and result pointer. Save the output span across both calls.
        for offset in (0..56).step_by(8) {
            self.emit(format_args!("str xzr, [sp, #{offset}]"));
        }
        self.emit(format_args!("str x2, [sp, #56]"));
        self.emit(format_args!("movz x9, #{family}"));
        self.emit(format_args!("str w9, [sp, #4]"));
        self.emit(format_args!("movz x9, #1"));
        self.emit(format_args!("str w9, [sp, #8]"));
        self.emit(format_args!("movz x1, #0"));
        self.emit(format_args!("add x2, sp, #0"));
        self.emit(format_args!("add x3, sp, #48"));
        self.emit(format_args!("bl _getaddrinfo"));
        self.emit(format_args!("cbnz w0, Ltruss{done}"));
        self.emit(format_args!("ldr x12, [sp, #48]"));
        self.emit(format_args!("cbz x12, Ltruss{empty}"));

        self.emit(format_args!("ldr w9, [x12, #4]"));
        self.emit(format_args!("cmp w9, #{family}"));
        self.emit(format_args!("b.ne Ltruss{malformed}"));
        self.emit(format_args!("ldr w9, [x12, #16]"));
        self.emit(format_args!("cmp w9, #{address_bytes}"));
        self.emit(format_args!("b.ne Ltruss{malformed}"));
        self.emit(format_args!("ldr x13, [x12, #32]"));
        self.emit(format_args!("cbz x13, Ltruss{malformed}"));
        self.emit(format_args!("ldrh w9, [x13]"));
        self.emit(format_args!("movz x10, #{}", 256 * family + address_bytes));
        self.emit(format_args!("cmp w9, w10"));
        self.emit(format_args!("b.ne Ltruss{malformed}"));
        self.emit(format_args!("ldr x14, [sp, #56]"));
        for offset in (0..copied_bytes).step_by(4) {
            self.emit(format_args!("ldr w9, [x13, #{}]", start + offset));
            self.emit(format_args!("str w9, [x14, #{offset}]"));
        }
        self.number("x9", 0);
        self.branch(release);
        self.place(malformed);
        self.number("x9", u32::MAX.into());
        self.place(release);
        self.emit(format_args!("str x9, [sp, #56]"));
        self.emit(format_args!("mov x0, x12"));
        self.emit(format_args!("bl _freeaddrinfo"));
        self.emit(format_args!("ldr x0, [sp, #56]"));
        self.branch(done);
        self.place(empty);
        self.number("x0", u32::MAX.into());
        self.place(done);
        self.emit(format_args!("add sp, sp, #64"));
    }

    fn allocate_channel(&mut self, element: Element, labels: [usize; 4]) -> Result<(), String> {
        let [overflow, exhausted, failed, done] = labels;
        self.number(
            "x9",
            element.channel_capacity().ok_or("invalid channel stride")?,
        );
        self.emit(format_args!("cmp x0, x9"));
        self.branch_if("b.ls", overflow);
        self.emit(format_args!("add x0, x0, #1"));
        let slots = self.temp(Ty::Unsigned(64))?;
        self.channel_mapping_extent("x0", "x0", element)?;
        let size = self.temp(Ty::Unsigned(64))?;
        self.map_byte_region(size);
        self.branch_if("cbnz x1,", exhausted);
        self.load(slots, 2);
        self.emit(format_args!("mov x4, x2"));
        self.emit(format_args!("mov x3, x0"));
        self.emit(format_args!("mov x1, x0"));
        self.emit(format_args!("mov x0, #0"));
        self.branch(done);

        self.place(overflow);
        self.number("x1", AllocationError::SizeOverflow as u64);
        self.branch(failed);
        self.place(exhausted);
        self.number("x1", AllocationError::OutOfMemory as u64);
        self.place(failed);
        self.emit(format_args!("mov x0, #1"));
        for register in 2..5 {
            self.emit(format_args!("mov x{register}, #0"));
        }
        self.place(done);
        Ok(())
    }

    fn channel_mapping_extent(
        &mut self,
        result: &str,
        slots: &str,
        element: Element,
    ) -> Result<(), String> {
        self.number(
            "x9",
            element.bytes().ok_or("invalid channel stride")? as u64,
        );
        self.emit(format_args!("mul {result}, {slots}, x9"));
        self.emit(format_args!(
            "add {result}, {result}, #{CHANNEL_HEADER_BYTES}"
        ));
        Ok(())
    }

    fn send_channel(&mut self, sender: usize, element: Element) -> Result<(), String> {
        self.load(self.local(sender)?, 9);
        let closed = self.label();
        let full = self.label();
        let rejected = self.label();
        let done = self.label();
        self.emit(format_args!("add x11, x9, #24"));
        self.emit(format_args!("ldar x12, [x11]"));
        self.emit(format_args!("cbnz x12, Ltruss{closed}"));
        self.emit(format_args!("ldar x13, [x9]"));
        self.emit(format_args!("add x14, x9, #8"));
        self.emit(format_args!("ldar x15, [x14]"));
        self.emit(format_args!("add x16, x15, #1"));
        self.emit(format_args!("cmp x16, x10"));
        self.emit(format_args!("csel x16, xzr, x16, eq"));
        self.emit(format_args!("cmp x16, x13"));
        self.emit(format_args!("b.eq Ltruss{full}"));
        self.emit(format_args!("add x9, x9, #{CHANNEL_HEADER_BYTES}"));
        self.element_address("x9", "x15", element)?;
        self.write_element(element)?;
        self.emit(format_args!("stlr x16, [x14]"));
        self.zero_words(element.ty().words() + 1);
        self.branch(done);
        self.place(full);
        self.number("x9", 1);
        self.branch(rejected);
        self.place(closed);
        self.number("x9", 2);
        self.place(rejected);
        for register in (0..element.ty().words()).rev() {
            self.emit(format_args!("mov x{}, x{register}", register + 1));
        }
        self.emit(format_args!("mov x0, x9"));
        self.place(done);
        Ok(())
    }

    fn receive_channel(&mut self, receiver: usize, element: Element) -> Result<(), String> {
        self.load(self.local(receiver)?, 9);
        let vacant = self.label();
        let done = self.label();
        // Observe close before tail so close cannot hide a final publication.
        self.emit(format_args!("add x11, x9, #16"));
        self.emit(format_args!("ldar x17, [x11]"));
        self.emit(format_args!("add x12, x9, #8"));
        self.emit(format_args!("ldar x13, [x12]"));
        self.emit(format_args!("ldar x14, [x9]"));
        self.emit(format_args!("cmp x14, x13"));
        self.emit(format_args!("b.eq Ltruss{vacant}"));
        self.emit(format_args!("mov x15, x9"));
        self.emit(format_args!("add x9, x9, #{CHANNEL_HEADER_BYTES}"));
        self.element_address("x9", "x14", element)?;
        self.read_element(element, 1)?;
        self.emit(format_args!("add x14, x14, #1"));
        self.emit(format_args!("cmp x14, x10"));
        self.emit(format_args!("csel x14, xzr, x14, eq"));
        self.emit(format_args!("stlr x14, [x15]"));
        self.emit(format_args!("mov x0, #0"));
        self.branch(done);
        self.place(vacant);
        self.zero_words(element.ty().words() + 1);
        self.emit(format_args!("cmp x17, #0"));
        self.emit(format_args!("mov x0, #2"));
        self.emit(format_args!("mov x9, #1"));
        self.emit(format_args!("csel x0, x9, x0, eq"));
        self.place(done);
        Ok(())
    }

    fn close_channel(&mut self, element: Element) -> Result<(), String> {
        let busy = self.label();
        let done = self.label();
        self.emit(format_args!("add x9, x0, #16"));
        self.emit(format_args!("ldar x10, [x9]"));
        self.emit(format_args!("cbz x10, Ltruss{busy}"));
        self.emit(format_args!("add x9, x0, #8"));
        self.emit(format_args!("ldar x10, [x9]"));
        self.emit(format_args!("ldar x9, [x0]"));
        self.emit(format_args!("cmp x9, x10"));
        self.emit(format_args!("b.ne Ltruss{busy}"));
        self.channel_mapping_extent("x1", "x1", element)?;
        let mapping = self.temp(Ty::ByteRegion)?;
        self.unmap_byte_region(mapping);
        self.zero_words(3);
        self.branch(done);
        self.place(busy);
        self.return_tagged_value(2);
        self.place(done);
        Ok(())
    }

    fn allocate_storage(&mut self, element: Element) -> Result<(), String> {
        let empty = self.label();
        let overflow = self.label();
        let exhausted = self.label();
        let error = self.label();
        let done = self.label();
        self.emit(format_args!("cbz x0, Ltruss{empty}"));
        let maximum = element
            .allocation_capacity()
            .ok_or("invalid storage element extent")?;
        self.number("x9", maximum);
        self.emit(format_args!("cmp x0, x9"));
        self.branch_if("b.ls", overflow);
        let capacity = self.temp(Ty::Unsigned(64))?;
        self.number("x9", element.bytes().unwrap() as u64);
        self.emit(format_args!("mul x0, x0, x9"));
        let bytes = self.temp(Ty::Unsigned(64))?;
        self.map_byte_region(bytes);
        self.branch_if("cbnz x1,", exhausted);
        self.emit(format_args!("mov x1, x0"));
        self.emit(format_args!("mov x0, #0"));
        self.emit(format_args!("mov x2, #0"));
        self.load(capacity, 3);
        self.branch(done);

        self.place(empty);
        for register in 0..4 {
            self.emit(format_args!("mov x{register}, #0"));
        }
        self.branch(done);
        self.place(overflow);
        self.number("x1", AllocationError::SizeOverflow as u64);
        self.branch(error);
        self.place(exhausted);
        self.number("x1", AllocationError::OutOfMemory as u64);
        self.place(error);
        self.emit(format_args!("mov x0, #1"));
        self.emit(format_args!("mov x2, #0"));
        self.emit(format_args!("mov x3, #0"));
        self.place(done);
        Ok(())
    }

    fn zero_words(&mut self, words: usize) {
        for register in 0..words {
            self.emit(format_args!("mov x{register}, #0"));
        }
    }

    fn return_tagged_value(&mut self, payload: usize) {
        for register in (0..payload).rev() {
            self.emit(format_args!("mov x{}, x{register}", register + 1));
        }
        self.emit(format_args!("mov x0, #1"));
    }

    // A wide tagged value uses the ordinary address-in-x0 convention.
    // When present, the payload still arrives in the eight value registers.
    fn write_wide_storage_outcome(&mut self, offset: usize, payload: usize, present: bool) {
        let tag = if present {
            self.emit(format_args!("mov x13, #1"));
            "x13"
        } else {
            "xzr"
        };
        self.stack_access("str", tag, offset, 8);
        for word in 0..payload {
            let value = if present {
                format!("x{word}")
            } else {
                "xzr".into()
            };
            self.stack_access("str", &value, offset + 8 * (word + 1), 8);
        }
        self.address("x0", offset);
    }

    fn initialize_storage(
        &mut self,
        local: usize,
        element: Element,
        return_on_full: bool,
    ) -> Result<(), String> {
        let slot = self.local(local)?;
        let payload = element.ty().words();
        let wide = (return_on_full && payload >= CALL_WORD_LIMIT)
            .then(|| self.reserve(8 * (payload + 1)))
            .transpose()?;
        self.load(slot, 9);
        let full = self.label();
        let done = self.label();
        self.emit(format_args!("cmp x10, x11"));
        self.branch_if("b.lo", full);
        self.element_address("x9", "x10", element)?;
        self.write_element(element)?;
        self.emit(format_args!("add x10, x10, #1"));
        self.stack_access("str", "x10", slot.offset + 8, 8);
        if let Some(offset) = wide {
            self.write_wide_storage_outcome(offset, payload, false);
        } else if return_on_full {
            self.zero_words(payload + 1);
        } else {
            self.emit(format_args!("mov x0, #1"));
        }
        self.branch(done);
        self.place(full);
        if let Some(offset) = wide {
            self.write_wide_storage_outcome(offset, payload, true);
        } else if return_on_full {
            self.return_tagged_value(payload);
        } else {
            self.emit(format_args!("mov x0, #0"));
        }
        self.place(done);
        Ok(())
    }

    fn pop_storage(&mut self, local: usize, element: Element) -> Result<(), String> {
        let slot = self.local(local)?;
        let payload = element.ty().words();
        let wide = (payload >= CALL_WORD_LIMIT)
            .then(|| self.reserve(8 * (payload + 1)))
            .transpose()?;
        self.load(slot, 9);
        let empty = self.label();
        let done = self.label();
        self.emit(format_args!("cbz x10, Ltruss{empty}"));
        self.emit(format_args!("sub x10, x10, #1"));
        self.element_address("x9", "x10", element)?;
        self.read_element(element, usize::from(wide.is_none()))?;
        self.stack_access("str", "x10", slot.offset + 8, 8);
        if let Some(offset) = wide {
            self.write_wide_storage_outcome(offset, payload, true);
        } else {
            self.emit(format_args!("mov x0, #1"));
        }
        self.branch(done);
        self.place(empty);
        if let Some(offset) = wide {
            self.write_wide_storage_outcome(offset, payload, false);
        } else {
            self.zero_words(payload + 1);
        }
        self.place(done);
        Ok(())
    }

    fn transfer_storage(
        &mut self,
        source: usize,
        destination: usize,
        element: Element,
    ) -> Result<(), String> {
        let source = self.local(source)?;
        let destination = self.local(destination)?;
        let stride = element.bytes().ok_or("invalid storage transfer stride")?;
        let copied = self.label();
        let declined = self.label();
        let loop_at = self.label();
        let done = self.label();
        self.load(source, 9);
        self.load(destination, 12);
        self.emit(format_args!("sub x15, x14, x13"));
        self.emit(format_args!("cmp x10, x15"));
        self.branch_if("b.ls", declined);
        self.emit(format_args!("cbz x10, Ltruss{copied}"));
        let lane = stride.min(8);
        let (load, store, word) = match lane {
            1 => ("ldrb", "strb", "w8"),
            2 => ("ldrh", "strh", "w8"),
            4 => ("ldr", "str", "w8"),
            8 => ("ldr", "str", "x8"),
            _ => return Err("storage transfer uses an invalid copy lane".into()),
        };
        self.number("x15", stride as u64);
        self.emit(format_args!("mul x8, x13, x15"));
        self.emit(format_args!("add x12, x12, x8"));
        self.number("x15", (stride / lane) as u64);
        self.emit(format_args!("mul x11, x10, x15"));
        self.place(loop_at);
        self.emit(format_args!("{load} {word}, [x9, #0]"));
        self.emit(format_args!("{store} {word}, [x12, #0]"));
        self.emit(format_args!("add x9, x9, #{lane}"));
        self.emit(format_args!("add x12, x12, #{lane}"));
        self.emit(format_args!("subs x11, x11, #1"));
        self.emit(format_args!("b.ne Ltruss{loop_at}"));
        self.place(copied);
        self.emit(format_args!("add x13, x13, x10"));
        self.stack_access("str", "x13", destination.offset + 8, 8);
        self.stack_access("str", "xzr", source.offset + 8, 8);
        self.emit(format_args!("mov x0, #1"));
        self.branch(done);
        self.place(declined);
        self.emit(format_args!("mov x0, #0"));
        self.place(done);
        Ok(())
    }

    fn release_storage(
        &mut self,
        element: Element,
        return_on_nonempty: bool,
    ) -> Result<(), String> {
        let nonempty = self.label();
        let done = self.label();
        if return_on_nonempty {
            self.emit(format_args!("cbnz x1, Ltruss{nonempty}"));
        }
        self.number(
            "x9",
            element.bytes().ok_or("invalid storage stride")? as u64,
        );
        self.emit(format_args!("mul x1, x2, x9"));
        let mapping = self.temp(Ty::ByteRegion)?;
        self.unmap_byte_region(mapping);
        if return_on_nonempty {
            self.zero_words(4);
            self.branch(done);
            self.place(nonempty);
            self.return_tagged_value(3);
            self.place(done);
        }
        Ok(())
    }

    fn map_byte_region(&mut self, size: Slot) {
        let empty = self.label();
        let done = self.label();
        self.load(size, 1);
        self.branch_if("cbnz x1,", empty);
        self.number("x9", i64::MAX as u64);
        self.emit(format_args!("cmp x1, x9"));
        self.branch_if("b.ls", empty);
        // A private, anonymous read/write mapping selected by the OS.
        self.emit(format_args!("mov x0, #0"));
        self.emit(format_args!("mov w2, #3"));
        self.emit(format_args!("mov w3, #4098"));
        self.number("x4", u64::MAX);
        self.emit(format_args!("mov x5, #0"));
        self.emit(format_args!("bl _mmap"));
        self.number("x9", u64::MAX);
        self.emit(format_args!("cmp x0, x9"));
        self.branch_if("b.ne", empty);
        self.load(size, 1);
        self.branch(done);
        self.place(empty);
        self.emit(format_args!("mov x0, #0"));
        self.emit(format_args!("mov x1, #0"));
        self.place(done);
    }

    fn unmap_byte_region(&mut self, region: Slot) {
        let done = self.label();
        self.load(region, 0);
        self.branch_if("cbnz x1,", done);
        self.emit(format_args!("bl _munmap"));
        // The OS premise covers unmapping the unchanged extent of a live mapping.
        self.trap_unless("cbz w0,");
        self.place(done);
    }
}

// Host-facing stack scratch is disjoint from all borrowed Truss arguments.
// Socket address lengths have already been checked against the binding's ABI extent.
fn socket_external_assembly(import: Import) -> Option<&'static str> {
    Some(match import {
        Import::Accept => "    mov x1, #0\n    mov x2, #0\n    bl _accept\n",
        Import::GetSocketNameIpv4 | Import::GetSocketNameIpv6 => {
            "    sub sp, sp, #16\n    str w2, [sp]\n    mov x2, sp\n    bl _getsockname\n    add sp, sp, #16\n"
        }
        Import::SocketPendingError => {
            "    sub sp, sp, #16\n    str w2, [sp]\n    mov x3, x1\n    movz x1, #65535\n\
                 movz x2, #4103\n    add x4, sp, #0\n    bl _getsockopt\n    ldr w9, [sp]\n\
                 add sp, sp, #16\n    cmp w9, #4\n    movz x10, #1\n    csel w0, w0, w10, eq\n"
        }
        Import::Recv => "    mov x3, #0\n    bl _recv\n",
        Import::SendNoSignal => "    movz w3, #8, lsl #16\n    bl _send\n",
        Import::SocketShutdownWrite => "    movz x1, #1\n    bl _shutdown\n",
        Import::SetSocketReuse => {
            "    sub sp, sp, #16\n    mov w9, #1\n    str w9, [sp]\n    mov w1, #65535\n\
                 mov w2, #4\n    mov x3, sp\n    mov w4, #4\n    bl _setsockopt\n    add sp, sp, #16\n"
        }
        Import::SetIpv6Only => {
            "    sub sp, sp, #16\n    mov w9, #1\n    str w9, [sp]\n    mov w1, #41\n\
                 mov w2, #27\n    mov x3, sp\n    mov w4, #4\n    bl _setsockopt\n    add sp, sp, #16\n"
        }
        Import::SetCloseOnExec => {
            "    sub sp, sp, #16\n    mov w9, #1\n    str w9, [sp]\n    mov w1, #2\n\
                 bl _fcntl\n    add sp, sp, #16\n"
        }
        Import::ErrnoValue => "    bl ___error\n    ldr w0, [x0]\n",
        _ => return None,
    })
}

fn worker_external_assembly(import: Import) -> Option<&'static str> {
    Some(match import {
        Import::SocketPoll => {
            "    cmp w2, #0\n    movz x9, #65535\n    movk x9, #32767, lsl #16\n\
                 csel w2, w2, w9, ge\n    sub sp, sp, #16\n    str w0, [sp]\n\
                 strh w1, [sp, #4]\n    strh wzr, [sp, #6]\n    add x0, sp, #0\n\
                 movz x1, #1\n    bl _poll\n    ldrh w9, [sp, #6]\n    add sp, sp, #16\n\
                 cmp w0, #0\n    csel w0, w0, w9, lt\n"
        }
        Import::SocketNonblocking => {
            "    sub sp, sp, #16\n    movz x9, #1\n    str w9, [sp, #8]\n\
                 add x9, sp, #8\n    str x9, [sp]\n    movz x1, #26238\n\
                 movk x1, #32772, lsl #16\n    bl _ioctl\n    add sp, sp, #16\n"
        }
        Import::ProcessWait => {
            "    cmp w0, #0\n    b.gt 1f\n    movz x0, #65535\n    movk x0, #65535, lsl #16\n\
                 cbz xzr, 2f\n1:\n    sub sp, sp, #16\n    str wzr, [sp]\n    mov w2, w1\n\
                 add x1, sp, #0\n    bl _waitpid\n    mov w0, w0\n    ldr w9, [sp]\n\
                 add sp, sp, #16\n    cmp w0, #0\n    csel w9, w9, wzr, gt\n\
                 movz x10, #32\n    lslv x9, x9, x10\n    orr x0, x0, x9\n2:\n"
        }
        Import::ProcessTerminate => {
            "    cmp w0, #0\n    b.gt 1f\n    movz x0, #65535\n    movk x0, #65535, lsl #16\n\
                 cbz xzr, 2f\n1:\n    movz x9, #15\n    movz x10, #9\n    cmp w1, #0\n\
                 csel w1, w9, w10, eq\n    bl _kill\n2:\n"
        }
        Import::ProcessExit => "    bl __exit\n    brk #0\n",
        Import::ProcessPause => {
            "    mov w2, w0\n    cmp w2, #0\n    movz x9, #65535\n    movk x9, #32767, lsl #16\n\
                 csel w2, w2, w9, ge\n    movz x0, #0\n    movz x1, #0\n    bl _poll\n"
        }
        Import::ProcessBlockTermination => {
            "    sub sp, sp, #16\n    movz x9, #16386\n    str w9, [sp]\n\
                 movz x0, #1\n    add x1, sp, #0\n    movz x2, #0\n    bl _sigprocmask\n\
                 add sp, sp, #16\n"
        }
        Import::ProcessTerminationPending => {
            "    sub sp, sp, #16\n    str wzr, [sp]\n    add x0, sp, #0\n    bl _sigpending\n\
                 ldr w9, [sp]\n    add sp, sp, #16\n    cmp w0, #0\n    csel w0, w9, w0, eq\n"
        }
        _ => return None,
    })
}

// Darwin's CRT owns argc and argv. Keep its pointers within the adapter and
// bounds-check the destination before each byte. The process assumption covers
// the CRT's initialized, NUL-terminated argument strings.
fn process_external_assembly(import: crate::host::Import) -> Option<&'static str> {
    use crate::host::Import;

    match import {
        Import::ProcessArgc => Some("    bl __NSGetArgc\n    ldr w0, [x0]\n"),
        Import::ProcessCopyArg => Some(
            "    str x0, [sp, #-16]!\n\
                 str x1, [sp, #-16]!\n\
                 str x2, [sp, #-16]!\n\
                 bl __NSGetArgc\n\
                 ldr w0, [x0]\n\
                 ldr x9, [sp, #32]\n\
                 cmp x9, x0\n\
                 b.hs 3f\n\
                 bl __NSGetArgv\n\
                 ldr x0, [x0]\n\
                 ldr x2, [sp], #16\n\
                 ldr x1, [sp], #16\n\
                 ldr x9, [sp], #16\n\
                 ldr x3, [x0, x9, lsl #3]\n\
                 mov x4, #0\n\
             1:\n\
                 cmp x4, x2\n\
                 b.hs 2f\n\
                 ldrb w5, [x3, x4, lsl #0]\n\
                 strb w5, [x1, x4, lsl #0]\n\
                 add x4, x4, #1\n\
                 cbnz x5, 1b\n\
                 mov x0, x4\n\
                 cbz xzr, 4f\n\
             2:\n\
                 add x0, x2, #1\n\
                 cbz xzr, 4f\n\
             3:\n\
                 add sp, sp, #48\n\
                 mov x0, #0\n\
             4:\n",
        ),
        // x0 is the checked C path, x1 the packed arguments, and x2 their
        // extent. The adapter bounds the argv vector and keeps all C pointers
        // and the process status scratch words within its stack frame.
        Import::ProcessRun => Some(include_str!("process_run.s")),
        Import::ProcessImageUuid => Some(include_str!("process_image_uuid.s")),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        asm, constants, parser,
        syntax::{Constant, Expr, Statement, Type},
    };

    #[test]
    fn process_adapter_matches_the_encoded_and_textual_self_hosted_paths() {
        assert_process_adapter(
            "a64_run_process",
            "emit_run_process",
            include_str!("process_run.s"),
            "    mov x1, x2\n    mov x2, x3\n",
        );
    }

    #[test]
    fn running_identity_adapter_matches_both_self_hosted_paths() {
        assert_process_adapter(
            "a64_process_image_uuid",
            "emit_process_image_uuid",
            include_str!("process_image_uuid.s"),
            "",
        );
    }

    fn assert_process_adapter(encoded: &str, textual: &str, assembly: &str, prefix: &str) {
        let mut source =
            parser::parse_source(include_str!("../../compiler/process.truss")).unwrap();
        let macho = parser::parse_source(include_str!("../../compiler/macho.truss")).unwrap();
        source.constants.push(
            macho
                .constants
                .into_iter()
                .find(|constant| constant.name == "MACHO_DYLD_GET_IMAGE_HEADER")
                .unwrap(),
        );
        source.constants.push(Constant {
            name: "A64_CALL".into(),
            ty: Type::UnsignedWord,
            value: Expr::Number(0x9400_0000),
        });
        let function = source
            .functions
            .iter()
            .find(|function| function.name == encoded)
            .unwrap();
        let instructions = function
            .body
            .as_ref()
            .unwrap()
            .statements
            .iter()
            .find_map(|statement| {
                if let Statement::Let {
                    name,
                    value: Expr::Array(values),
                    ..
                } = statement
                    && name == "instructions"
                {
                    Some(values.clone())
                } else {
                    None
                }
            })
            .unwrap();
        let instruction_count = instructions.len();
        for (index, value) in instructions.into_iter().enumerate() {
            source.constants.push(Constant {
                name: format!("INSTRUCTION{index}"),
                ty: Type::UnsignedWord,
                value,
            });
        }
        let values = constants::evaluate(&source.constants).unwrap();
        let reference = format!(".text\n.globl _main\n_main:\n{assembly}    ret\n");
        let mut object = asm::assemble(&reference).unwrap();
        for call in &object.external_calls {
            let name = match call.symbol.as_str() {
                "__NSGetEnviron" => "HOST_NS_GET_ENVIRON",
                "_posix_spawn" => "HOST_POSIX_SPAWN",
                "_waitpid" => "HOST_WAITPID",
                "___error" => "HOST_ERRNO",
                "__dyld_get_image_header" => "MACHO_DYLD_GET_IMAGE_HEADER",
                other => panic!("unexpected adapter import {other}"),
            };
            let instruction = 0x9400_0000 | values[name].bits as u32;
            let at = call.offset as usize;
            object.text[at..at + 4].copy_from_slice(&instruction.to_le_bytes());
        }
        let reference_words = object.text[..object.text.len() - 4].as_chunks::<4>().0;
        assert_eq!(reference_words.len(), instruction_count);
        for (index, word) in reference_words.iter().enumerate() {
            assert_eq!(
                values[format!("INSTRUCTION{index}").as_str()].bits,
                u64::from(u32::from_le_bytes(*word))
            );
        }

        let function = source
            .functions
            .iter()
            .find(|function| function.name == textual)
            .unwrap();
        let mut emitted = Vec::new();
        let body = function.body.as_ref().unwrap();
        for expression in body
            .statements
            .iter()
            .filter_map(|statement| {
                if let Statement::Expr(expression) = statement {
                    Some(expression)
                } else {
                    None
                }
            })
            .chain(body.tail.as_deref())
        {
            if let Expr::Call { path, args, .. } = expression
                && path == &["emit_assembly_text"]
                && let [Expr::Borrow(value)] = args.as_slice()
                && let Expr::Array(bytes) = value.as_ref()
            {
                emitted.extend(bytes.iter().map(|byte| match byte {
                    Expr::Number(byte) => u8::try_from(*byte).unwrap(),
                    _ => panic!("assembly literal contains a non-byte value"),
                }));
            }
        }
        assert_eq!(
            String::from_utf8(emitted).unwrap(),
            format!("{prefix}{assembly}")
        );
    }
}

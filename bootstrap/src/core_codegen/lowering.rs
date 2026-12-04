// Copyright Bret Taylor

//! Structural lowering continuations. Entering a child never consumes native
//! call-stack depth. Finish actions retain the exact point at which the former
//! recursive traversal allocated a temporary, assigned a label, or checked an
//! operand, so erasure and observable evaluation order stay unchanged.

use super::*;

enum Task<'tree> {
    Block(&'tree Block, usize),
    Statement(&'tree Stmt),
    Expression(&'tree Expr),
    SaveLocal(usize, usize),
    SetField(usize, usize, Ty),
    Branch(usize),
    BranchIf(&'static str, usize),
    Place(usize),
    Cast(Ty, Ty, bool),
    Truncate(u8),
    Len,
    ResultSuccess,
    Project {
        source: Ty,
        result: Ty,
        offset: usize,
    },
    BinaryLeft {
        op: Binary,
        ty: Ty,
        right: &'tree Expr,
        checked: bool,
        span: Option<(u32, u32)>,
    },
    BinaryRight {
        op: Binary,
        ty: Ty,
        saved: Slot,
        checked: bool,
        span: Option<(u32, u32)>,
    },
    CheckedLeft {
        op: CheckedOperation,
        target: Ty,
        args: &'tree [Expr],
    },
    CheckedRight {
        op: CheckedOperation,
        target: Ty,
        source: Ty,
        saved: Slot,
    },
    IfCondition {
        then_body: &'tree Block,
        else_body: Option<&'tree Block>,
        other: usize,
    },
    IfThen {
        else_body: Option<&'tree Block>,
        other: usize,
    },
    ArrayNext {
        values: &'tree [Expr],
        index: usize,
        offset: usize,
        bytes: usize,
        len: usize,
    },
    ArrayElement {
        values: &'tree [Expr],
        index: usize,
        offset: usize,
        bytes: usize,
        len: usize,
    },
    ArrayRepeat {
        element: Element,
        len: usize,
        offset: usize,
    },
    PackNext {
        aggregate: Slot,
        fields: &'tree [(usize, Expr)],
        index: usize,
    },
    PackField {
        aggregate: Slot,
        fields: &'tree [(usize, Expr)],
        index: usize,
    },
    MatchValue {
        ty: Ty,
        arms: &'tree [TagArm],
    },
    MatchArm {
        source: Slot,
        arms: &'tree [TagArm],
        index: usize,
        end: usize,
    },
    MatchArmEnd {
        source: Slot,
        arms: &'tree [TagArm],
        index: usize,
        next: usize,
        end: usize,
    },
    IndexBase {
        ty: Ty,
        index: &'tree Expr,
        element: Element,
        checked: bool,
        value: Option<&'tree Expr>,
    },
    IndexOffset {
        saved: Slot,
        element: Element,
        checked: bool,
        value: Option<&'tree Expr>,
    },
    StoreValue {
        address: Slot,
        element: Element,
    },
    SliceBase {
        ty: Ty,
        start: &'tree Expr,
        end: &'tree Expr,
        element: Element,
    },
    SliceStart {
        base: Slot,
        end: &'tree Expr,
        element: Element,
    },
    SliceEnd {
        base: Slot,
        start: Slot,
        element: Element,
    },
    CallArgument {
        callee: Callee,
        args: &'tree [Expr],
        index: usize,
        slots: Vec<Slot>,
    },
    CallArgumentValue {
        callee: Callee,
        args: &'tree [Expr],
        index: usize,
        slots: Vec<Slot>,
    },
    AllocateStorage(Element),
    InitializeStorage {
        local: usize,
        element: Element,
        return_on_full: bool,
    },
    ReleaseStorage {
        element: Element,
        return_on_nonempty: bool,
    },
    AllocateChannel {
        element: Element,
        labels: [usize; 4],
    },
    SendChannel {
        sender: usize,
        element: Element,
    },
    CloseSender,
    CloseReceiver(Element),
}

impl Generator<'_> {
    pub(super) fn block(&mut self, block: &Block) -> Result<(), String> {
        self.lower(Task::Block(block, 0))
    }

    fn lower<'tree>(&mut self, first: Task<'tree>) -> Result<(), String> {
        let mut pending = vec![first];
        while let Some(task) = pending.pop() {
            match task {
                Task::Block(block, index) => {
                    if let Some(statement) = block.statements.get(index) {
                        pending.push(Task::Block(block, index + 1));
                        pending.push(Task::Statement(statement));
                    } else if let Some(tail) = &block.tail {
                        pending.push(Task::Expression(tail));
                    }
                }
                Task::Statement(statement) => match statement {
                    Stmt::Set(local, value) => {
                        pending.push(Task::SaveLocal(*local, 0));
                        pending.push(Task::Expression(value));
                    }
                    Stmt::SetField {
                        local,
                        offset,
                        value,
                    }
                    | Stmt::SetBorrowedField {
                        local,
                        offset,
                        value,
                    } => {
                        pending.push(Task::SetField(*local, *offset, value.ty));
                        pending.push(Task::Expression(value));
                    }
                    Stmt::Store { base, index, value } => {
                        self.schedule_index(&mut pending, base, index, true, Some(value))?;
                    }
                    Stmt::Eval(value) => pending.push(Task::Expression(value)),
                    Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {}
                    Stmt::Return(value) => {
                        pending.push(Task::Branch(self.exit));
                        pending.push(Task::Expression(value));
                    }
                    Stmt::While {
                        condition, body, ..
                    } => {
                        let check = self.label();
                        let end = self.label();
                        self.place(check);
                        pending.push(Task::Place(end));
                        pending.push(Task::Branch(check));
                        pending.push(Task::Block(body, 0));
                        pending.push(Task::BranchIf("cbnz x0,", end));
                        pending.push(Task::Expression(condition));
                    }
                },
                Task::Expression(expression) => match &expression.kind {
                    ExprKind::Unit | ExprKind::Consume(_) => {}
                    ExprKind::Number(value) => self.number("x0", *value),
                    ExprKind::Local(local) | ExprKind::MoveLocal(local) => {
                        self.load(self.local(*local)?, 0);
                    }
                    ExprKind::Array(values) => {
                        let (element, len, offset) = self.begin_array(expression.ty)?;
                        if values.len() != len {
                            return Err(
                                "array initializer length disagrees with its core type".into()
                            );
                        }
                        pending.push(Task::ArrayNext {
                            values,
                            index: 0,
                            offset,
                            bytes: element.bytes().ok_or("invalid native sequence element")?,
                            len,
                        });
                    }
                    ExprKind::RepeatArray(value) => {
                        let (element, len, offset) = self.begin_array(expression.ty)?;
                        pending.push(Task::ArrayRepeat {
                            element,
                            len,
                            offset,
                        });
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::Borrow(value) | ExprKind::Reinterpret(value) => {
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::BorrowRecord { local, offset } => {
                        self.record_address(*local, *offset, 0)?;
                    }
                    ExprKind::ReadBorrowedField { local, offset }
                    | ExprKind::MoveField { local, offset } => {
                        let words = expression.ty.words();
                        if words > CALL_WORD_LIMIT {
                            self.record_address(*local, *offset, 0)?;
                        } else {
                            self.record_address(*local, *offset, 9)?;
                            for word in 0..words {
                                self.emit(format_args!("ldr x{word}, [x9, #{}]", word * 8));
                            }
                        }
                    }
                    ExprKind::RecordArray { local, offset, len } => {
                        self.record_address(*local, *offset, 0)?;
                        self.number("x1", *len as u64);
                    }
                    ExprKind::Binary {
                        op,
                        left,
                        right,
                        checked,
                    } => {
                        self.schedule_binary(
                            &mut pending,
                            *op,
                            left,
                            right,
                            *checked,
                            expression.arithmetic_span,
                        );
                    }
                    ExprKind::Cast { value, checked } => {
                        pending.push(Task::Cast(value.ty, expression.ty, *checked));
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::WrappingInteger { op, left, right } => {
                        if let Ty::Unsigned(bits) = expression.ty {
                            pending.push(Task::Truncate(bits));
                        }
                        self.schedule_binary(&mut pending, *op, left, right, false, None);
                    }
                    ExprKind::CheckedInteger { op, target, args } => {
                        let first = args.first().ok_or("missing checked integer operand")?;
                        pending.push(Task::CheckedLeft {
                            op: *op,
                            target: *target,
                            args,
                        });
                        pending.push(Task::Expression(first));
                    }
                    ExprKind::Channel(operation) => {
                        if self.target == Target::LinuxArm64
                            && self.linux_native != LinuxNative::Static
                        {
                            return Err(LINUX_HOST_SCOPE.into());
                        }
                        self.schedule_channel(&mut pending, operation)?;
                    }
                    ExprKind::AllocateStorage {
                        element, capacity, ..
                    } => {
                        pending.push(Task::AllocateStorage(*element));
                        pending.push(Task::Expression(capacity));
                    }
                    ExprKind::StorageExtent { local, capacity } => {
                        let slot = self.local(*local)?;
                        self.stack_access(
                            "ldr",
                            "x0",
                            slot.offset + if *capacity { 16 } else { 8 },
                            8,
                        );
                    }
                    ExprKind::InitializeStorage {
                        local,
                        element,
                        value,
                        return_on_full,
                    } => {
                        pending.push(Task::InitializeStorage {
                            local: *local,
                            element: *element,
                            return_on_full: *return_on_full,
                        });
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::PopStorage { local, element } => {
                        self.pop_storage(*local, *element)?
                    }
                    ExprKind::TransferStorage {
                        source,
                        destination,
                        element,
                    } => {
                        self.transfer_storage(*source, *destination, *element)?;
                    }
                    ExprKind::ReleaseStorage {
                        owner,
                        return_on_nonempty,
                    } => {
                        let Ty::Storage { element } = owner.ty else {
                            return Err("invalid native storage release".into());
                        };
                        pending.push(Task::ReleaseStorage {
                            element,
                            return_on_nonempty: *return_on_nonempty,
                        });
                        pending.push(Task::Expression(owner));
                    }
                    ExprKind::Call { callee, args } => {
                        if !matches!(callee, Callee::Function(_))
                            && args.iter().map(|arg| arg.ty.words()).sum::<usize>()
                                > CALL_WORD_LIMIT
                        {
                            return Err("native runtime call exceeds the register arguments".into());
                        }
                        pending.push(Task::CallArgument {
                            callee: *callee,
                            args,
                            index: 0,
                            slots: Vec::with_capacity(args.len()),
                        });
                    }
                    ExprKind::Len(value) => {
                        pending.push(Task::Len);
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::Subslice { base, start, end } => {
                        let element = base
                            .ty
                            .sequence_element()
                            .ok_or("slice range requires a sequence")?;
                        pending.push(Task::SliceBase {
                            ty: base.ty,
                            start,
                            end,
                            element,
                        });
                        pending.push(Task::Expression(base));
                    }
                    ExprKind::Index {
                        base,
                        index,
                        checked,
                    } => {
                        self.schedule_index(&mut pending, base, index, *checked, None)?;
                    }
                    ExprKind::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        let other = self.label();
                        pending.push(Task::IfCondition {
                            then_body,
                            else_body: else_body.as_ref(),
                            other,
                        });
                        pending.push(Task::Expression(condition));
                    }
                    ExprKind::MatchResult {
                        value,
                        success,
                        success_body,
                        error_body,
                    } => {
                        let error = self.label();
                        let end = self.label();
                        pending.push(Task::Place(end));
                        pending.push(Task::Block(error_body, 0));
                        pending.push(Task::Place(error));
                        pending.push(Task::Branch(end));
                        pending.push(Task::Block(success_body, 0));
                        pending.push(Task::SaveLocal(*success, 1));
                        pending.push(Task::BranchIf("cbz x0,", error));
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::Pack { tag, fields } => {
                        let aggregate = self.slot(expression.ty)?;
                        for i in 0..aggregate.words {
                            self.stack_access("str", "xzr", aggregate.offset + i * 8, 8);
                        }
                        if let Some(tag) = tag {
                            self.number("x0", *tag);
                            self.save(aggregate.range(0, 1)?, 0);
                        }
                        pending.push(Task::PackNext {
                            aggregate,
                            fields,
                            index: 0,
                        });
                    }
                    ExprKind::Project { base, offset } => {
                        pending.push(Task::Project {
                            source: base.ty,
                            result: expression.ty,
                            offset: *offset,
                        });
                        pending.push(Task::Expression(base));
                    }
                    ExprKind::MatchTag { value, arms } => {
                        pending.push(Task::MatchValue { ty: value.ty, arms });
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::ResultSuccess(value) => {
                        pending.push(Task::ResultSuccess);
                        pending.push(Task::Expression(value));
                    }
                    ExprKind::ResultError => {
                        self.emit(format_args!("mov x0, #1"));
                        self.emit(format_args!("mov x1, #0"));
                    }
                },
                Task::SaveLocal(local, register) => self.save(self.local(local)?, register),
                Task::SetField(local, offset, ty) => self.set_record_field(local, offset, ty)?,
                Task::Branch(label) => self.branch(label),
                Task::BranchIf(inverse, label) => self.branch_if(inverse, label),
                Task::Place(label) => self.place(label),
                Task::Cast(source, target, checked) => self.cast(source, target, checked)?,
                Task::Truncate(bits) => self.truncate(bits),
                Task::Len => self.emit(format_args!("mov x0, x1")),
                Task::ResultSuccess => {
                    self.emit(format_args!("mov x1, x0"));
                    self.emit(format_args!("mov x0, #0"));
                }
                Task::Project {
                    source,
                    result,
                    offset,
                } => {
                    let words = result.words();
                    if offset > source.words() || words > source.words() - offset {
                        return Err("core projection exceeds aggregate layout".into());
                    }
                    if source.words() > CALL_WORD_LIMIT {
                        if words > CALL_WORD_LIMIT {
                            if offset != 0 {
                                self.emit(format_args!("add x0, x0, #{}", offset * 8));
                            }
                        } else if words != 0 {
                            self.emit(format_args!("mov x9, x0"));
                            for i in 0..words {
                                self.emit(format_args!("ldr x{i}, [x9, #{}]", (offset + i) * 8));
                            }
                        }
                    } else if offset != 0 {
                        for i in 0..words {
                            self.emit(format_args!("mov x{i}, x{}", i + offset));
                        }
                    }
                }
                Task::BinaryLeft {
                    op,
                    ty,
                    right,
                    checked,
                    span,
                } => {
                    if matches!(op, Binary::And | Binary::Or) {
                        let end = self.label();
                        self.branch_if(
                            if op == Binary::And {
                                "cbnz x0,"
                            } else {
                                "cbz x0,"
                            },
                            end,
                        );
                        pending.push(Task::Place(end));
                    } else {
                        let saved = self.temp(ty)?;
                        pending.push(Task::BinaryRight {
                            op,
                            ty,
                            saved,
                            checked,
                            span,
                        });
                    }
                    pending.push(Task::Expression(right));
                }
                Task::BinaryRight {
                    op,
                    ty,
                    saved,
                    checked,
                    span,
                } => {
                    self.load(saved, 9);
                    self.trap_span = if self.debug_traps { span } else { None };
                    let finished = self.finish_binary(op, ty, checked);
                    self.trap_span = None;
                    finished?;
                }
                Task::CheckedLeft { op, target, args } => {
                    let source = args[0].ty;
                    if matches!(op, CheckedOperation::Binary(_)) {
                        let saved = self.temp(source)?;
                        let right = args.get(1).ok_or("missing right operand")?;
                        pending.push(Task::CheckedRight {
                            op,
                            target,
                            source,
                            saved,
                        });
                        pending.push(Task::Expression(right));
                    } else {
                        self.checked_integer(op, target, source)?;
                    }
                }
                Task::CheckedRight {
                    op,
                    target,
                    source,
                    saved,
                } => {
                    self.load(saved, 9);
                    self.checked_integer(op, target, source)?;
                }
                Task::IfCondition {
                    then_body,
                    else_body,
                    other,
                } => {
                    self.branch_if("cbnz x0,", other);
                    pending.push(Task::IfThen { else_body, other });
                    pending.push(Task::Block(then_body, 0));
                }
                Task::IfThen { else_body, other } => {
                    if let Some(body) = else_body {
                        let end = self.label();
                        self.branch(end);
                        self.place(other);
                        pending.push(Task::Place(end));
                        pending.push(Task::Block(body, 0));
                    } else {
                        self.place(other);
                    }
                }
                Task::ArrayNext {
                    values,
                    index,
                    offset,
                    bytes,
                    len,
                } => {
                    if let Some(value) = values.get(index) {
                        pending.push(Task::ArrayElement {
                            values,
                            index,
                            offset,
                            bytes,
                            len,
                        });
                        pending.push(Task::Expression(value));
                    } else {
                        self.address("x0", offset);
                        self.number("x1", len as u64);
                    }
                }
                Task::ArrayElement {
                    values,
                    index,
                    offset,
                    bytes,
                    len,
                } => {
                    let value = &values[index];
                    let at = offset + index * bytes;
                    if let Some(bits) = value.ty.integer_bits() {
                        let (store, register) = memory_instruction(false, bits)?;
                        self.stack_access(store, &format!("{register}0"), at, bytes);
                    } else {
                        self.save(
                            Slot {
                                offset: at,
                                words: value.ty.words(),
                                borrowed_record: false,
                            },
                            0,
                        );
                    }
                    pending.push(Task::ArrayNext {
                        values,
                        index: index + 1,
                        offset,
                        bytes,
                        len,
                    });
                }
                Task::ArrayRepeat {
                    element,
                    len,
                    offset,
                } => {
                    if len != 0 {
                        let bytes = element.bytes().ok_or("invalid native sequence element")?;
                        self.address("x9", offset);
                        self.number("x10", len as u64);
                        let next = self.label();
                        self.place(next);
                        if let Some(bits) = element.ty().integer_bits() {
                            let (store, register) = memory_instruction(false, bits)?;
                            self.emit(format_args!("{store} {register}0, [x9], #{bytes}"));
                        } else {
                            self.write_element(element)?;
                            self.emit(format_args!("add x9, x9, #{bytes}"));
                        }
                        self.emit(format_args!("subs x10, x10, #1"));
                        self.emit(format_args!("b.ne Ltruss{next}"));
                    }
                    self.address("x0", offset);
                    self.number("x1", len as u64);
                }
                Task::PackNext {
                    aggregate,
                    fields,
                    index,
                } => {
                    if let Some((_, value)) = fields.get(index) {
                        pending.push(Task::PackField {
                            aggregate,
                            fields,
                            index,
                        });
                        pending.push(Task::Expression(value));
                    } else {
                        self.load(aggregate, 0);
                    }
                }
                Task::PackField {
                    aggregate,
                    fields,
                    index,
                } => {
                    let (offset, value) = &fields[index];
                    let words = value
                        .ty
                        .record_field_words()
                        .ok_or("field has no inline layout")?;
                    let field = aggregate.range(*offset, words)?;
                    if let Ty::Array { element, len } = value.ty {
                        self.address("x9", field.offset);
                        self.copy_inline_array(element, len)?;
                    } else {
                        self.save(field, 0);
                    }
                    pending.push(Task::PackNext {
                        aggregate,
                        fields,
                        index: index + 1,
                    });
                }
                Task::MatchValue { ty, arms } => {
                    let source = self.temp(ty)?;
                    if source.words > CALL_WORD_LIMIT {
                        self.load(source.range(0, 1)?, 0);
                    }
                    let end = self.label();
                    pending.push(Task::MatchArm {
                        source,
                        arms,
                        index: 0,
                        end,
                    });
                }
                Task::MatchArm {
                    source,
                    arms,
                    index,
                    end,
                } => {
                    if let Some(arm) = arms.get(index) {
                        let next = self.label();
                        self.number("x9", arm.tag);
                        self.emit(format_args!("cmp x0, x9"));
                        self.branch_if("b.eq", next);
                        for (local, offset) in &arm.bindings {
                            let destination = self.local(*local)?;
                            self.load(source.range(*offset, destination.words)?, 0);
                            self.save(destination, 0);
                        }
                        pending.push(Task::MatchArmEnd {
                            source,
                            arms,
                            index,
                            next,
                            end,
                        });
                        pending.push(Task::Block(&arm.body, 0));
                    } else {
                        self.emit(format_args!("brk #0"));
                        self.place(end);
                    }
                }
                Task::MatchArmEnd {
                    source,
                    arms,
                    index,
                    next,
                    end,
                } => {
                    self.branch(end);
                    self.place(next);
                    pending.push(Task::MatchArm {
                        source,
                        arms,
                        index: index + 1,
                        end,
                    });
                }
                Task::IndexBase {
                    ty,
                    index,
                    element,
                    checked,
                    value,
                } => {
                    let saved = self.temp(ty)?;
                    pending.push(Task::IndexOffset {
                        saved,
                        element,
                        checked,
                        value,
                    });
                    pending.push(Task::Expression(index));
                }
                Task::IndexOffset {
                    saved,
                    element,
                    checked,
                    value,
                } => {
                    self.load(saved, 9);
                    if checked {
                        self.emit(format_args!("cmp x0, x10"));
                        self.trap_unless("b.lo");
                    }
                    if let Some(value) = value {
                        self.element_address("x0", "x0", element)?;
                        let address = self.temp(Ty::Unsigned(64))?;
                        pending.push(Task::StoreValue { address, element });
                        pending.push(Task::Expression(value));
                    } else {
                        match element {
                            Element::Unsigned(bits) | Element::Signed(bits) => {
                                let (load, register) = memory_instruction(true, bits)?;
                                let shift = width(bits)?.trailing_zeros();
                                self.emit(format_args!(
                                    "{load} {register}0, [x9, x0, lsl #{shift}]"
                                ));
                            }
                            Element::Record { .. } => {
                                self.element_address("x9", "x0", element)?;
                                self.read_element(element, 0)?;
                            }
                            _ => return Err("cannot copy an owner through an index".into()),
                        }
                    }
                }
                Task::StoreValue { address, element } => {
                    self.load(address, 9);
                    if element.owned() {
                        return Err("cannot write an owner through a slice".into());
                    }
                    self.write_element(element)?;
                }
                Task::SliceBase {
                    ty,
                    start,
                    end,
                    element,
                } => {
                    let base = self.temp(ty)?;
                    pending.push(Task::SliceStart { base, end, element });
                    pending.push(Task::Expression(start));
                }
                Task::SliceStart { base, end, element } => {
                    let start = self.temp(Ty::Unsigned(64))?;
                    pending.push(Task::SliceEnd {
                        base,
                        start,
                        element,
                    });
                    pending.push(Task::Expression(end));
                }
                Task::SliceEnd {
                    base,
                    start,
                    element,
                } => {
                    self.load(base, 9);
                    self.load(start, 11);
                    self.emit(format_args!("cmp x0, x10"));
                    self.trap_unless("b.ls");
                    self.emit(format_args!("subs x1, x0, x11"));
                    self.trap_unless("b.hs");
                    self.element_address("x0", "x11", element)?;
                }
                Task::CallArgument {
                    callee,
                    args,
                    index,
                    slots,
                } => {
                    if let Some(arg) = args.get(index) {
                        pending.push(Task::CallArgumentValue {
                            callee,
                            args,
                            index,
                            slots,
                        });
                        pending.push(Task::Expression(arg));
                    } else {
                        self.finish_call(&callee, slots)?;
                    }
                }
                Task::CallArgumentValue {
                    callee,
                    args,
                    index,
                    mut slots,
                } => {
                    slots.push(self.temp(args[index].ty)?);
                    pending.push(Task::CallArgument {
                        callee,
                        args,
                        index: index + 1,
                        slots,
                    });
                }
                Task::AllocateStorage(element) => self.allocate_storage(element)?,
                Task::InitializeStorage {
                    local,
                    element,
                    return_on_full,
                } => {
                    self.initialize_storage(local, element, return_on_full)?;
                }
                Task::ReleaseStorage {
                    element,
                    return_on_nonempty,
                } => {
                    self.release_storage(element, return_on_nonempty)?;
                }
                Task::AllocateChannel { element, labels } => {
                    self.allocate_channel(element, labels)?
                }
                Task::SendChannel { sender, element } => self.send_channel(sender, element)?,
                Task::CloseSender => {
                    self.emit(format_args!("add x9, x0, #16"));
                    self.emit(format_args!("mov x10, #1"));
                    self.emit(format_args!("stlr x10, [x9]"));
                }
                Task::CloseReceiver(element) => self.close_channel(element)?,
            }
        }
        Ok(())
    }

    fn begin_array(&mut self, ty: Ty) -> Result<(Element, usize, usize), String> {
        let Ty::Array { element, len } = ty else {
            return Err("array initializer has a non-array core type".into());
        };
        let bytes = element.bytes().ok_or("invalid native sequence element")?;
        let offset = self.reserve(len.checked_mul(bytes).ok_or("array is too large")?)?;
        Ok((element, len, offset))
    }

    fn schedule_binary<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        op: Binary,
        left: &'tree Expr,
        right: &'tree Expr,
        checked: bool,
        span: Option<(u32, u32)>,
    ) {
        pending.push(Task::BinaryLeft {
            op,
            ty: left.ty,
            right,
            checked,
            span,
        });
        pending.push(Task::Expression(left));
    }

    fn schedule_index<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        base: &'tree Expr,
        index: &'tree Expr,
        checked: bool,
        value: Option<&'tree Expr>,
    ) -> Result<(), String> {
        let element = base
            .ty
            .sequence_element()
            .ok_or("native indexed operation requires an array or slice")?;
        pending.push(Task::IndexBase {
            ty: base.ty,
            index,
            element,
            checked,
            value,
        });
        pending.push(Task::Expression(base));
        Ok(())
    }

    fn schedule_channel<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        operation: &'tree ChannelOperation,
    ) -> Result<(), String> {
        match operation {
            ChannelOperation::Allocate {
                element, capacity, ..
            } => {
                let labels = [self.label(), self.label(), self.label(), self.label()];
                pending.push(Task::AllocateChannel {
                    element: *element,
                    labels,
                });
                pending.push(Task::Expression(capacity));
            }
            ChannelOperation::Send {
                sender,
                element,
                value,
            } => {
                pending.push(Task::SendChannel {
                    sender: *sender,
                    element: *element,
                });
                pending.push(Task::Expression(value));
            }
            ChannelOperation::Receive { receiver, element } => {
                self.receive_channel(*receiver, *element)?;
            }
            ChannelOperation::RequestClose { receiver, .. } => {
                self.load(self.local(*receiver)?, 9);
                self.emit(format_args!("add x9, x9, #24"));
                self.emit(format_args!("mov x10, #1"));
                self.emit(format_args!("stlr x10, [x9]"));
            }
            ChannelOperation::CloseSender(owner) => {
                pending.push(Task::CloseSender);
                pending.push(Task::Expression(owner));
            }
            ChannelOperation::CloseReceiver(owner) => {
                let Ty::ChannelEndpoint { element, .. } = owner.ty else {
                    return Err("invalid channel close receiver".into());
                };
                pending.push(Task::CloseReceiver(element));
                pending.push(Task::Expression(owner));
            }
        }
        Ok(())
    }
}

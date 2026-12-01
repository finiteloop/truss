// Copyright Bret Taylor

//! Heap-backed continuations for ordinary amd64 executable structure.

use super::{
    Binary, Block, CallTarget, Callee, Element, Expr, ExprKind, MAX_CALL_WORDS, SCOPE, Stmt,
    TagArm, Ty, VALUE_REGISTERS, Writer, indirect_type, patch, sequence_element, sequence_width,
    storage_element_width,
};

#[derive(Clone, Copy)]
enum Tail {
    Registers,
    Indirect,
    FunctionResult,
}

#[derive(Clone, Copy)]
enum Destination {
    Frame(i32),
    Stack(usize),
}

#[derive(Clone, Copy)]
struct TaggedMatch<'tree> {
    words: usize,
    extent: usize,
    tail: Tail,
    arms: &'tree [TagArm],
}

enum Task<'tree> {
    Block(&'tree Block, Tail),
    Statements(&'tree [Stmt], Option<&'tree Expr>, Tail),
    Value(&'tree Expr),
    Scalar(&'tree Expr),
    View(&'tree Expr, bool),
    Indirect(&'tree Expr),
    FunctionResult(&'tree Expr),
    StoreFunctionResult(usize, usize),
    StoreRegisters(Destination, usize),
    StoreIndirect(Destination, usize, usize),
    Emit(&'static [u8]),
    FreeTemporary(usize),
    Patch(usize),
    IfBranch(&'tree Block, Option<&'tree Block>, Tail),
    IfElse(usize, Option<&'tree Block>, Tail),
    LoopBody(usize, &'tree Block),
    LoopEnd {
        start: usize,
        exit: usize,
    },
    BinaryRight(Binary, &'tree Expr, Ty, Ty, bool),
    BinaryFinish(Binary, Ty, Ty, bool),
    Cast(Ty, Ty, bool),
    Truncate(u8),
    Save,
    SaveView,
    LoadIndex {
        width: usize,
        record_words: Option<usize>,
        indirect: bool,
    },
    SliceRange(usize),
    PackFields(usize, &'tree [(usize, Expr)]),
    PackFinish {
        words: usize,
        extent: usize,
    },
    Project {
        offset: usize,
        words: usize,
        extent: usize,
        indirect: bool,
    },
    Arguments(&'tree [Expr], usize),
    CallFinish {
        id: usize,
        extent: usize,
        indirect: bool,
    },
    MatchStart(TaggedMatch<'tree>),
    MatchArm(TaggedMatch<'tree>, Vec<usize>),
    MatchNext(TaggedMatch<'tree>, Vec<usize>, usize),
    FrameMatch(usize, &'tree Block, &'tree Block, Tail),
}

fn temporary_extent(value: &Expr) -> usize {
    16 * value.ty.words().div_ceil(2)
}

impl Writer<'_> {
    pub(super) fn lower_function_body(&mut self, body: &Block) -> Result<(), String> {
        self.lower(Task::Block(body, Tail::FunctionResult), 0)
    }

    pub(super) fn value(&mut self, expr: &Expr, depth: usize) -> Result<(), String> {
        self.lower(Task::Value(expr), depth)
    }

    pub(super) fn indirect_temporary(
        &mut self,
        value: &Expr,
        depth: usize,
    ) -> Result<usize, String> {
        let extent = temporary_extent(value);
        self.adjust_stack(0xec, extent);
        self.lower(Task::Indirect(value), depth)?;
        Ok(extent)
    }

    pub(super) fn view_access(
        &mut self,
        expr: &Expr,
        depth: usize,
        mutable: bool,
    ) -> Result<(), String> {
        self.lower(Task::View(expr, mutable), depth)
    }

    fn lower(&mut self, first: Task<'_>, depth: usize) -> Result<(), String> {
        let mut pending = vec![first];
        while let Some(task) = pending.pop() {
            self.check_extent(depth)?;
            match task {
                Task::Block(block, tail) => pending.push(Task::Statements(
                    &block.statements,
                    block.tail.as_deref(),
                    tail,
                )),
                Task::Statements(statements, value, tail) => {
                    if let Some((statement, remaining)) = statements.split_first() {
                        pending.push(Task::Statements(remaining, value, tail));
                        self.lower_statement(&mut pending, statement, depth)?;
                    } else if let Some(value) = value {
                        pending.push(match tail {
                            Tail::Registers => Task::Value(value),
                            Tail::Indirect => Task::Indirect(value),
                            Tail::FunctionResult => Task::FunctionResult(value),
                        });
                    } else {
                        self.emit(&[0x31, 0xc0]); // Unit.
                    }
                }
                Task::Value(value) => self.lower_value(&mut pending, value, depth, false)?,
                Task::Scalar(value) => {
                    if !self.scalar_cell(value.ty) {
                        return Err(format!("amd64 scalar {:?} is {SCOPE}", value.ty));
                    }
                    self.lower_value(&mut pending, value, depth, false)?;
                }
                Task::Indirect(value) => self.lower_value(&mut pending, value, depth, true)?,
                Task::View(value, mutable) => {
                    self.lower_view(&mut pending, value, depth, mutable)?;
                }
                Task::FunctionResult(value) => {
                    if self.indirect_result {
                        let extent = temporary_extent(value);
                        self.adjust_stack(0xec, extent);
                        pending.push(Task::StoreFunctionResult(value.ty.words(), extent));
                        pending.push(Task::Indirect(value));
                    } else {
                        pending.push(Task::Value(value));
                    }
                }
                Task::StoreFunctionResult(words, extent) => {
                    self.frame_word(0x8b, 10, 16); // Incoming result address.
                    for word in 0..words {
                        self.stack_word(0x8b, 0, word);
                        self.record_word(0x89, 0, word);
                    }
                    self.adjust_stack(0xc4, extent);
                }
                Task::StoreRegisters(destination, words) => {
                    for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                        match destination {
                            Destination::Frame(slot) => {
                                self.frame_word(0x89, register, slot + 8 * word as i32);
                            }
                            Destination::Stack(start) => {
                                self.stack_word(0x89, register, start + word)
                            }
                        }
                    }
                }
                Task::StoreIndirect(destination, words, extent) => {
                    match destination {
                        Destination::Frame(slot) => {
                            for word in 0..words {
                                self.stack_word(0x8b, 0, word);
                                self.frame_word(0x89, 0, slot + 8 * word as i32);
                            }
                        }
                        Destination::Stack(start) => {
                            self.copy_stack_words(0, extent / 8 + start, words)
                        }
                    }
                    self.adjust_stack(0xc4, extent);
                }
                Task::Emit(bytes) => self.emit(bytes),
                Task::FreeTemporary(extent) => self.adjust_stack(0xc4, extent),
                Task::Patch(site) => self.here(site)?,
                Task::IfBranch(body, other_body, tail) => {
                    self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                    let other = self.branch(&[0x0f, 0x84]);
                    pending.push(Task::IfElse(other, other_body, tail));
                    pending.push(Task::Block(body, tail));
                }
                Task::IfElse(other, body, tail) => {
                    let complete = self.branch(&[0xe9]);
                    self.here(other)?;
                    pending.push(Task::Patch(complete));
                    pending.push(match body {
                        Some(body) => Task::Block(body, tail),
                        None => Task::Emit(&[0x31, 0xc0]),
                    });
                }
                Task::LoopBody(start, body) => {
                    self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                    let exit = self.branch(&[0x0f, 0x84]);
                    pending.push(Task::LoopEnd { start, exit });
                    pending.push(Task::Block(body, Tail::Registers));
                }
                Task::LoopEnd { start, exit } => {
                    let repeat = self.branch(&[0xe9]);
                    patch(&mut self.text, repeat..repeat + 4, start)?;
                    self.here(exit)?;
                }
                Task::BinaryRight(op, right, operand, result, checked) => {
                    if matches!(op, Binary::And | Binary::Or) {
                        self.emit(&[0x48, 0x85, 0xc0]);
                        let complete =
                            self.branch(&[0x0f, if op == Binary::And { 0x84 } else { 0x85 }]);
                        pending.push(Task::Patch(complete));
                    } else {
                        self.save();
                        pending.push(Task::BinaryFinish(op, operand, result, checked));
                    }
                    pending.push(Task::Scalar(right));
                }
                Task::BinaryFinish(op, operand, result, checked) => {
                    self.restore(0x59); // rcx = left, rax = right
                    self.binary_operation(op, operand, result, checked)?;
                }
                Task::Cast(source, target, checked) => self.cast(source, target, checked)?,
                Task::Truncate(bits) => self.truncate(bits),
                Task::Save => self.save(),
                Task::SaveView => {
                    self.save();
                    self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx (bound)
                    self.save();
                }
                Task::LoadIndex {
                    width,
                    record_words,
                    indirect,
                } => {
                    self.load_index(width, record_words, indirect);
                }
                Task::SliceRange(width) => self.slice_range(width),
                Task::PackFields(words, fields) => {
                    if let Some(((offset, field), rest)) = fields.split_first() {
                        let width = field
                            .ty
                            .record_field_words()
                            .ok_or("invalid amd64 aggregate field")?;
                        if offset.checked_add(width).is_none_or(|end| end > words) {
                            return Err("invalid amd64 aggregate field extent".into());
                        }
                        pending.push(Task::PackFields(words, rest));
                        if let Ty::Array { element, len } = field.ty {
                            let stride = storage_element_width(element)
                                .ok_or("invalid amd64 inline array stride")?;
                            self.pack_inline_array(*offset, len, stride, field, depth + 1)?;
                        } else {
                            self.push_store(
                                &mut pending,
                                field,
                                Destination::Stack(*offset),
                                width,
                            );
                        }
                    }
                }
                Task::PackFinish { words, extent } => {
                    for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                        self.stack_word(0x8b, register, word);
                    }
                    self.adjust_stack(0xc4, extent);
                }
                Task::Project {
                    offset,
                    words,
                    extent,
                    indirect,
                } => {
                    if indirect {
                        self.copy_stack_words(offset, extent / 8, words);
                    } else if extent != 0 {
                        for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                            self.stack_word(0x8b, register, offset + word);
                        }
                    } else {
                        // Copying in word order preserves unread source registers.
                        for word in 0..words {
                            let from = VALUE_REGISTERS[offset + word];
                            let to = VALUE_REGISTERS[word];
                            if from != to {
                                self.emit(&[0x48, 0x89, 0xc0 | (from << 3) | to]);
                            }
                        }
                    }
                    self.adjust_stack(0xc4, extent);
                }
                Task::Arguments(args, word) => {
                    if let Some((arg, remaining)) = args.split_first() {
                        let words = arg.ty.words();
                        pending.push(Task::Arguments(remaining, word + words));
                        self.push_store(&mut pending, arg, Destination::Stack(word), words);
                    }
                }
                Task::CallFinish {
                    id,
                    extent,
                    indirect,
                } => {
                    if indirect {
                        // The destination is above the rounded argument area.
                        self.emit(&[0x48, 0x8d, 0x84, 0x24]); // lea rax, [rsp + disp32]
                        self.emit(&(extent as u32).to_le_bytes());
                        self.stack_word(0x89, 0, 0);
                    }
                    self.linked_call(CallTarget::Local(id));
                    self.adjust_stack(0xc4, extent);
                }
                Task::MatchStart(tagged) => {
                    if tagged.extent != 0 {
                        self.stack_word(0x8b, 0, 0); // Tag from the retained scrutinee.
                    }
                    pending.push(Task::MatchArm(
                        tagged,
                        Vec::with_capacity(tagged.arms.len()),
                    ));
                }
                Task::MatchArm(tagged, exits) => self.lower_tag_arm(&mut pending, tagged, exits)?,
                Task::MatchNext(tagged, mut exits, next) => {
                    exits.push(self.branch(&[0xe9]));
                    self.here(next)?;
                    pending.push(Task::MatchArm(tagged, exits));
                }
                Task::FrameMatch(success, success_body, error_body, tail) => {
                    // Legacy FrameResult holds its tag in RAX and its success payload in RDX.
                    self.emit(&[0x48, 0x85, 0xc0]);
                    let error = self.branch(&[0x0f, 0x85]);
                    let (slot, _) = self.local(success)?;
                    self.frame_word(0x89, 2, slot);
                    pending.push(Task::IfElse(error, Some(error_body), tail));
                    pending.push(Task::Block(success_body, tail));
                }
            }
        }
        Ok(())
    }

    fn lower_statement<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        statement: &'tree Stmt,
        depth: usize,
    ) -> Result<(), String> {
        match statement {
            Stmt::Set(local, value) => {
                let (slot, ty) = self.local(*local)?;
                if let Ty::Array { len, .. } = ty {
                    let width = sequence_width(ty).ok_or("invalid amd64 array width")?;
                    self.array(slot, len, width, value, depth + 1)?;
                } else {
                    self.push_store(pending, value, Destination::Frame(slot), ty.words().max(1));
                }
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
                self.set_record_field(*local, *offset, value, depth + 1)?;
            }
            Stmt::Eval(expr) if indirect_type(expr.ty) => {
                let extent = temporary_extent(expr);
                self.adjust_stack(0xec, extent);
                pending.push(Task::FreeTemporary(extent));
                pending.push(Task::Indirect(expr));
            }
            Stmt::Eval(expr) => pending.push(Task::Value(expr)),
            Stmt::Return(expr) => {
                pending.push(Task::Emit(&[0xc9, 0xc3])); // leave; ret
                pending.push(Task::FunctionResult(expr));
            }
            Stmt::While {
                condition, body, ..
            } => {
                pending.push(Task::LoopBody(self.text.len(), body));
                pending.push(Task::Scalar(condition));
            }
            Stmt::Store { base, index, value } => self.store(base, index, value, depth + 1)?,
            Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => (),
        }
        Ok(())
    }

    fn lower_value<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        value: &'tree Expr,
        depth: usize,
        indirect: bool,
    ) -> Result<(), String> {
        if indirect {
            if !indirect_type(value.ty) {
                return Err("invalid amd64 indirect value type".into());
            }
        } else if let Ty::Slice { mutable, .. } = value.ty {
            pending.push(Task::View(value, mutable));
            return Ok(());
        } else if !self.value_type(value.ty) || indirect_type(value.ty) {
            return Err(format!("amd64 value {:?} is {SCOPE}", value.ty));
        }

        let tail = if indirect {
            Tail::Indirect
        } else {
            Tail::Registers
        };
        match &value.kind {
            ExprKind::Pack { tag, fields } => {
                let words = value.ty.words();
                if !indirect {
                    let extent = temporary_extent(value);
                    self.adjust_stack(0xec, extent);
                    pending.push(Task::PackFinish { words, extent });
                }
                if tag.is_some() || !indirect {
                    self.number(tag.unwrap_or(0));
                    self.stack_word(0x89, 0, 0);
                    if words > 1 {
                        self.emit(&[0x31, 0xc0]); // Clear inactive lanes.
                        for word in 1..words {
                            self.stack_word(0x89, 0, word);
                        }
                    }
                }
                pending.push(Task::PackFields(words, fields));
            }
            ExprKind::Project { base, offset } if !indirect || indirect_type(base.ty) => {
                let words = value.ty.words();
                if offset
                    .checked_add(words)
                    .is_none_or(|end| end > base.ty.words())
                {
                    return Err(if indirect {
                        "invalid amd64 indirect projection extent"
                    } else {
                        "invalid amd64 record projection extent"
                    }
                    .into());
                }
                let wide_base = indirect_type(base.ty);
                let extent = if wide_base { temporary_extent(base) } else { 0 };
                self.adjust_stack(0xec, extent);
                pending.push(Task::Project {
                    offset: *offset,
                    words,
                    extent,
                    indirect,
                });
                pending.push(if wide_base {
                    Task::Indirect(base)
                } else {
                    Task::Value(base)
                });
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } if !indirect || else_body.is_some() => {
                pending.push(Task::IfBranch(then_body, else_body.as_ref(), tail));
                pending.push(Task::Scalar(condition));
            }
            ExprKind::MatchTag { value, arms } => {
                let extent = if indirect_type(value.ty) {
                    temporary_extent(value)
                } else {
                    0
                };
                self.adjust_stack(0xec, extent);
                pending.push(Task::MatchStart(TaggedMatch {
                    words: value.ty.words(),
                    extent,
                    tail,
                    arms,
                }));
                pending.push(if extent == 0 {
                    Task::Value(value)
                } else {
                    Task::Indirect(value)
                });
            }
            ExprKind::MatchResult {
                value,
                success,
                success_body,
                error_body,
            } => {
                pending.push(Task::FrameMatch(*success, success_body, error_body, tail));
                pending.push(Task::Value(value));
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } => {
                self.push_call(pending, *id, args, indirect)?;
            }
            ExprKind::Index { base, index, .. } => {
                let width = sequence_width(base.ty).ok_or(if indirect {
                    "invalid amd64 indexed record"
                } else {
                    "invalid amd64 indexed element"
                })?;
                let record_words = if indirect {
                    Some(value.ty.words())
                } else if let Some(Element::Record { words, .. }) = sequence_element(base.ty) {
                    Some(usize::from(words))
                } else {
                    None
                };
                pending.push(Task::LoadIndex {
                    width,
                    record_words,
                    indirect,
                });
                pending.push(Task::Scalar(index));
                pending.push(Task::SaveView);
                pending.push(Task::View(base, false));
            }
            ExprKind::Len(view) if !indirect => {
                pending.push(Task::Emit(&[0x48, 0x89, 0xd0])); // mov rax, rdx
                pending.push(Task::View(view, false));
            }
            ExprKind::Binary {
                op,
                left,
                right,
                checked,
            } if !indirect => {
                pending.push(Task::BinaryRight(*op, right, left.ty, value.ty, *checked));
                pending.push(Task::Scalar(left));
            }
            ExprKind::WrappingInteger { op, left, right } if !indirect => {
                if let Ty::Unsigned(bits) = value.ty {
                    pending.push(Task::Truncate(bits));
                }
                pending.push(Task::BinaryRight(*op, right, left.ty, value.ty, false));
                pending.push(Task::Scalar(left));
            }
            ExprKind::Cast {
                value: inner,
                checked,
            } if !indirect => {
                pending.push(Task::Cast(inner.ty, value.ty, *checked));
                pending.push(Task::Scalar(inner));
            }
            ExprKind::Reinterpret(inner) if !indirect => pending.push(Task::Scalar(inner)),
            ExprKind::ResultSuccess(inner) if !indirect => {
                pending.push(Task::Emit(&[0x48, 0x89, 0xc2, 0x31, 0xc0])); // mov rdx, rax; xor eax, eax
                pending.push(Task::Scalar(inner));
            }
            _ if indirect => self.emit_indirect_value(value, depth)?,
            _ => self.emit_value(value, depth)?,
        }
        Ok(())
    }

    fn lower_view<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        value: &'tree Expr,
        depth: usize,
        mutable: bool,
    ) -> Result<(), String> {
        let width = sequence_width(value.ty).ok_or_else(|| format!("amd64 sequence is {SCOPE}"))?;
        if mutable && value.ty.borrow_mutability() == Some(false) {
            return Err("cannot lower an amd64 mutable view of readonly storage".into());
        }
        match &value.kind {
            ExprKind::Borrow(inner) => pending.push(Task::View(inner, mutable)),
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } if value.borrowed_argument.is_some() => {
                self.push_call(pending, *id, args, false)?;
            }
            ExprKind::Subslice { base, start, end } => {
                pending.push(Task::SliceRange(width));
                pending.push(Task::Scalar(end));
                pending.push(Task::Save);
                pending.push(Task::Scalar(start));
                pending.push(Task::SaveView);
                pending.push(Task::View(base, mutable));
            }
            _ => self.emit_view(value, depth, mutable, width)?,
        }
        Ok(())
    }

    fn push_store<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        value: &'tree Expr,
        destination: Destination,
        words: usize,
    ) {
        if indirect_type(value.ty) {
            let extent = temporary_extent(value);
            self.adjust_stack(0xec, extent);
            pending.push(Task::StoreIndirect(destination, words, extent));
            pending.push(Task::Indirect(value));
        } else {
            pending.push(Task::StoreRegisters(destination, words));
            pending.push(Task::Value(value));
        }
    }

    fn push_call<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        id: usize,
        args: &'tree [Expr],
        indirect: bool,
    ) -> Result<(), String> {
        let function = self
            .program
            .functions
            .get(id)
            .ok_or("invalid amd64 function ID")?;
        if args.len() != function.parameters {
            return Err("invalid amd64 argument count".into());
        }
        let total = args.iter().map(|arg| arg.ty.words()).sum::<usize>();
        if total > MAX_CALL_WORDS
            || indirect != indirect_type(function.result)
            || args.iter().any(|arg| !self.parameter_type(arg.ty))
        {
            return Err(format!("amd64 call ABI for {} is {SCOPE}", function.name));
        }
        let hidden = usize::from(indirect);
        let extent = 16 * (total + hidden).div_ceil(2);
        self.adjust_stack(0xec, extent);
        pending.push(Task::CallFinish {
            id,
            extent,
            indirect,
        });
        pending.push(Task::Arguments(args, hidden));
        Ok(())
    }

    fn lower_tag_arm<'tree>(
        &mut self,
        pending: &mut Vec<Task<'tree>>,
        tagged: TaggedMatch<'tree>,
        exits: Vec<usize>,
    ) -> Result<(), String> {
        let Some((arm, rest)) = tagged.arms.split_first() else {
            self.emit(&[0x0f, 0x0b]); // ud2 for an unexpected tag
            for site in exits {
                self.here(site)?;
            }
            return Ok(());
        };
        self.number_in_r10(arm.tag);
        self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
        let next = self.branch(&[0x0f, 0x85]); // jne
        for &(local, word) in &arm.bindings {
            let (offset, ty) = self.local(local)?;
            if word == 0 || word + ty.words() > tagged.words || !self.value_type(ty) {
                return Err(format!("amd64 tag binding is {SCOPE}"));
            }
            for lane in 0..ty.words() {
                let register = if tagged.extent == 0 {
                    VALUE_REGISTERS[word + lane]
                } else {
                    self.stack_word(0x8b, 0, word + lane);
                    0
                };
                self.frame_word(0x89, register, offset + 8 * lane as i32);
            }
        }
        // Only the selected arm moves the payload and frees the scrutinee scratch.
        self.adjust_stack(0xc4, tagged.extent);
        pending.push(Task::MatchNext(
            TaggedMatch {
                arms: rest,
                ..tagged
            },
            exits,
            next,
        ));
        pending.push(Task::Block(&arm.body, tagged.tail));
        Ok(())
    }
}

// Copyright Bret Taylor

//! Render selected typed commands and proof clauses into a versioned source profile.

use std::fmt::Write as _;

use super::Checked;
use crate::{
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, ScopeCheck, Stmt, Ty},
    proof::{
        ByteCapture, ByteParts, ByteWindow, CallSum, Comparison, FoldAlphabet, Predicate,
        PrefixProjection, PrefixRhs, ProbeOperand, ProbeQueryKind, ProofSequence, ProofStorage,
        QuantifiedAction, QuantifiedArgument, QuantifiedBody, QuantifiedPlace, QuantifiedSequence,
        QuantifiedTerm, RowFieldSpec, RowRelationSpec, Term, UniqueKeysProof,
    },
};

const WORD: Ty = Ty::Unsigned(64);
const OUTSIDE: &str = "typed operation is outside the source projection";
const INLINE_BYTES_OUTSIDE: &str = "inline byte fields are outside the typed source projection";

pub(super) type DefinitionIdentity<'a> = dyn Fn(usize, &str) -> Checked<String> + 'a;

pub(super) struct Projection<'a> {
    pub(super) calls: &'a [(usize, &'a str)],
    pub(super) outside: &'static str,
}

impl Projection<'_> {
    pub(super) fn sequential_commands(
        &self,
        function: &Function,
        identity: &DefinitionIdentity<'_>,
    ) -> Checked<String> {
        crate::proof_budget::function_depth(&function.body)?;
        BodyProjection {
            projection: self,
            identity: Some(identity),
        }
        .block(&function.body)
    }

    pub(super) fn contract_with_definitions(
        &self,
        model: &mut String,
        role: &str,
        function: &Function,
        identity: Option<&DefinitionIdentity<'_>>,
    ) -> Checked<()> {
        let requirements = function
            .proof
            .requires
            .iter()
            .map(|goal| predicate(goal, self.calls, identity))
            .collect::<Checked<Vec<_>>>()?
            .join(" ");
        let ensures = function
            .proof
            .ensures
            .as_ref()
            .map(|(slot, goal)| {
                predicate(goal, self.calls, identity).map(|goal| format!("{slot} {goal}"))
            })
            .transpose()?
            .unwrap_or_default();
        let counted_callee = function
            .proof
            .counted_callee
            .map(|operation| {
                let (_, name) = self
                    .calls
                    .iter()
                    .find(|&&(id, _)| id == operation.target)
                    .ok_or(self.outside)?;
                let mut tracking = String::new();
                if operation.count_calls {
                    write!(tracking, " (counted-callee {name})").expect("writing into a String");
                }
                if let Some(sum) = operation.sum {
                    let kind = match sum {
                        CallSum::Returns => "summed-returns",
                        CallSum::CapturedLengths => "summed-captured-lengths",
                    };
                    write!(tracking, " ({kind} {name})").expect("writing into a String");
                }
                Ok::<String, &str>(tracking)
            })
            .transpose()?
            .unwrap_or_default();
        writeln!(
            model,
            "{role} (requires {requirements}) (ensures {ensures}){counted_callee}"
        )
        .expect("writing into a String");
        Ok(())
    }
}

struct BodyProjection<'p, 'a, 'd> {
    projection: &'p Projection<'a>,
    identity: Option<&'d DefinitionIdentity<'d>>,
}

impl BodyProjection<'_, '_, '_> {
    fn block(&self, block: &Block) -> Checked<String> {
        let mut commands = Vec::new();
        for statement in &block.statements {
            commands.push(self.statement(statement)?);
        }
        if let Some(tail) = &block.tail {
            commands.push(format!("(tail {})", self.expression(tail)?));
        }
        Ok(format!("({})", commands.join(" ")))
    }

    fn statement(&self, statement: &Stmt) -> Checked<String> {
        Ok(match statement {
            Stmt::Set(slot, value) => format!("(set {slot} {})", self.expression(value)?),
            Stmt::SetField {
                local,
                offset,
                value,
            } => format!("(set-field {local} {offset} {})", self.expression(value)?),
            Stmt::SetBorrowedField {
                local,
                offset,
                value,
            } => format!(
                "(set-ref-field {local} {offset} {})",
                self.expression(value)?
            ),
            Stmt::Store { base, index, value } => format!(
                "(store {} {} {})",
                self.expression(base)?,
                self.expression(index)?,
                self.expression(value)?,
            ),
            Stmt::ScopeCheck(ScopeCheck::LiveOwner(slot)) => format!("(live-owner {slot})"),
            Stmt::ScopeCheck(ScopeCheck::EndLoans) => "(end-loans)".into(),
            Stmt::Eval(value) => self.expression(value)?,
            Stmt::Assert(goal) => format!(
                "(assert {})",
                predicate(goal, self.projection.calls, self.identity)?
            ),
            Stmt::ApplyLemma {
                requirements,
                guarantee,
                recursive_rank,
                ..
            } => {
                let requirements = requirements
                    .iter()
                    .map(|requirement| predicate(requirement, self.projection.calls, self.identity))
                    .collect::<Checked<Vec<_>>>()?
                    .join(" ");
                let guarantee = predicate(guarantee, self.projection.calls, self.identity)?;
                let rank = recursive_rank
                    .as_deref()
                    .map(term)
                    .transpose()?
                    .unwrap_or_else(|| "none".into());
                format!("(apply (requires {requirements}) (ensures {guarantee}) (rank {rank}))")
            }
            Stmt::Return(value) => format!("(return {})", self.expression(value)?),
            Stmt::While {
                condition,
                body,
                proof,
            } => {
                if proof.invariants.is_empty() {
                    return Err(self.projection.outside.into());
                }
                let invariants = proof
                    .invariants
                    .iter()
                    .map(|invariant| {
                        predicate(invariant, self.projection.calls, self.identity)
                            .map(|row| format!("(invariant {row})"))
                    })
                    .collect::<Checked<Vec<_>>>()?
                    .join(" ");
                let decreases = proof
                    .decreases
                    .as_ref()
                    .map(term)
                    .transpose()?
                    .unwrap_or_else(|| "none".to_owned());
                format!(
                    "(while {} {invariants} (decreases {decreases}) {})",
                    self.expression(condition)?,
                    self.block(body)?,
                )
            }
        })
    }

    fn expression(&self, expression: &Expr) -> Checked<String> {
        Ok(match &expression.kind {
            ExprKind::Unit => "unit".into(),
            ExprKind::Number(value) if expression.ty == WORD => value.to_string(),
            ExprKind::Number(value) if expression.ty == Ty::Unsigned(8) => {
                format!("(byte {value})")
            }
            ExprKind::Number(value) if expression.ty == Ty::Unsigned(16) => {
                format!("(u16 {value})")
            }
            ExprKind::Number(value) if expression.ty == Ty::Unsigned(32) => {
                format!("(u32 {value})")
            }
            ExprKind::Number(0) if expression.ty == Ty::Bool => "false".into(),
            ExprKind::Number(1) if expression.ty == Ty::Bool => "true".into(),
            ExprKind::Array(elements)
                if expression.ty
                    == (Ty::Array {
                        element: Element::Unsigned(8),
                        len: elements.len(),
                    })
                    && elements
                        .iter()
                        .all(|element| matches!(element.kind, ExprKind::Number(_))) =>
            {
                let contents = elements
                    .iter()
                    .map(|byte| self.expression(byte))
                    .collect::<Checked<Vec<_>>>()?
                    .join(" ");
                format!("(bytes {contents})")
            }
            ExprKind::Array(elements) if elements.is_empty() => {
                let Ty::Array { element, len: 0 } = expression.ty else {
                    return Err(self.projection.outside.into());
                };
                format!("(empty-array {})", element_type(element)?)
            }
            ExprKind::RepeatArray(value) => {
                let Ty::Array {
                    element: Element::Unsigned(8),
                    len,
                } = expression.ty
                else {
                    return Err(self.projection.outside.into());
                };
                format!("(repeat-byte {len} {})", self.expression(value)?)
            }
            ExprKind::Local(slot) => format!("(local {slot})"),
            ExprKind::MoveLocal(slot) => format!("(move {slot})"),
            ExprKind::MoveField { local, offset } => format!("(move-field {local} {offset})"),
            ExprKind::StorageExtent { local, capacity } => {
                let extent = if *capacity { "capacity" } else { "live-length" };
                format!("({extent} {local})")
            }
            ExprKind::AllocateStorage {
                element,
                error,
                capacity,
            } => format!(
                "(allocate {} {} {})",
                element_type(*element)?,
                error.words(),
                self.expression(capacity)?,
            ),
            ExprKind::InitializeStorage {
                local,
                element,
                value,
                return_on_full,
            } => format!(
                "(initialize {local} {} {} {})",
                element_type(*element)?,
                u8::from(*return_on_full),
                self.expression(value)?,
            ),
            ExprKind::PopStorage { local, element } => {
                format!("(pop {local} {})", element_type(*element)?)
            }
            ExprKind::ReleaseStorage {
                owner,
                return_on_nonempty,
            } => format!(
                "(release {} {})",
                u8::from(*return_on_nonempty),
                self.expression(owner)?,
            ),
            ExprKind::Borrow(value) => format!("(borrow {})", self.expression(value)?),
            ExprKind::BorrowRecord { local, offset } => format!("(borrow-record {local} {offset})"),
            ExprKind::ReadBorrowedField { local, offset } => {
                format!("(ref-field {local} {offset})")
            }
            ExprKind::Cast { value, checked } => {
                let Ty::Unsigned(bits @ (8 | 16 | 32 | 64)) = expression.ty else {
                    return Err(self.projection.outside.into());
                };
                format!(
                    "(cast {bits} {} {})",
                    u8::from(*checked),
                    self.expression(value)?
                )
            }
            ExprKind::Len(value) => format!("(len {})", self.expression(value)?),
            ExprKind::Subslice { base, start, end } => format!(
                "(subslice {} {} {} {})",
                u8::from(
                    expression
                        .ty
                        .borrow_mutability()
                        .ok_or(self.projection.outside)?
                ),
                self.expression(base)?,
                self.expression(start)?,
                self.expression(end)?,
            ),
            ExprKind::Index {
                base,
                index,
                checked,
            } => format!(
                "(load {} {} {})",
                u8::from(*checked),
                self.expression(base)?,
                self.expression(index)?,
            ),
            ExprKind::Binary {
                op,
                left,
                right,
                checked,
            } => format!(
                "({} {} {} {})",
                operator(*op)?,
                u8::from(*checked),
                self.expression(left)?,
                self.expression(right)?,
            ),
            ExprKind::WrappingInteger { op, left, right } => format!(
                "(wrap {} {} {} {})",
                expression
                    .ty
                    .integer_bits()
                    .ok_or(self.projection.outside)?,
                operator(*op)?,
                self.expression(left)?,
                self.expression(right)?,
            ),
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => format!(
                "(if {} {} {})",
                self.expression(condition)?,
                self.block(then_body)?,
                else_body
                    .as_ref()
                    .map(|block| self.block(block))
                    .transpose()?
                    .unwrap_or_else(|| "()".to_owned()),
            ),
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } => {
                let (_, role) = self
                    .projection
                    .calls
                    .iter()
                    .find(|(target, _)| target == id)
                    .ok_or(self.projection.outside)?;
                let arguments = args
                    .iter()
                    .map(|arg| self.expression(arg))
                    .collect::<Checked<Vec<_>>>()?
                    .join(" ");
                let call = format!("(call {role} {arguments})");
                if let Some(bindings) = expression.erased_call {
                    let argument = bindings
                        .argument
                        .map_or_else(|| "-".into(), |slot| slot.to_string());
                    let result = bindings
                        .result
                        .map_or_else(|| "-".into(), |slot| slot.to_string());
                    format!("(with-erased {call} {argument} {result})")
                } else {
                    call
                }
            }
            ExprKind::Pack { tag, fields } => {
                let mut pack =
                    tag.map_or_else(|| "(record".to_owned(), |tag| format!("(pack {tag}"));
                for (offset, value) in fields {
                    write!(pack, " ({offset} {})", self.expression(value)?)
                        .expect("writing into a String");
                }
                pack.push(')');
                pack
            }
            ExprKind::Project { base, offset } => {
                format!("(project {offset} {})", self.expression(base)?)
            }
            ExprKind::MatchTag { value, arms } => {
                let mut result = format!("(case {}", self.expression(value)?);
                for arm in arms {
                    write!(result, " ({} (bindings", arm.tag).expect("writing into a String");
                    for (local, offset) in &arm.bindings {
                        write!(result, " ({local} {offset})").expect("writing into a String");
                    }
                    write!(result, ") {})", self.block(&arm.body)?).expect("writing into a String");
                }
                result.push(')');
                result
            }
            _ => return Err(self.projection.outside.into()),
        })
    }
}

fn operator(op: Binary) -> Checked<&'static str> {
    Ok(match op {
        Binary::Add => "+",
        Binary::Subtract => "-",
        Binary::Multiply => "*",
        Binary::Divide => "/",
        Binary::Modulo => "%",
        Binary::Equal => "=",
        Binary::NotEqual => "!=",
        Binary::Less => "<",
        Binary::LessEqual => "<=",
        Binary::Greater => ">",
        Binary::GreaterEqual => ">=",
        Binary::And => "and",
        Binary::Or => "or",
        Binary::BitXor => "xor",
        Binary::ShiftRight => "shr",
        _ => return Err(OUTSIDE.into()),
    })
}

fn term(value: &Term) -> Checked<String> {
    fn binary(op: &str, left: &Term, right: &Term) -> Checked<String> {
        Ok(format!("({op} {} {})", term(left)?, term(right)?))
    }
    Ok(match value {
        Term::Constant(value) => value.to_string(),
        Term::Local(slot) => format!("(local {slot})"),
        Term::FileExtent(slot) => format!("(file-extent {slot})"),
        Term::Length(slot) => format!("(len (local {slot}))"),
        Term::CaptureLength(slot) => format!("(captured-length {slot})"),
        Term::StorageCapacity(slot) => format!("(capacity {slot})"),
        Term::Field { local, offset, ty } if ty.integer_bits().is_some() => {
            format!("(field {local} {offset})")
        }
        Term::Index {
            local,
            index,
            ty: WORD,
        } => format!("(index {local} {})", term(index)?),
        Term::Index {
            local,
            index,
            ty: Ty::Unsigned(8),
        } => format!("(byte-index {local} {})", term(index)?),
        Term::StorageIndex {
            local,
            storage_offset,
            index,
            element,
        } => {
            let (sign, width) = match element {
                Element::Unsigned(width) => ('u', width),
                Element::Signed(width) => ('i', width),
                _ => return Err(OUTSIDE.into()),
            };
            format!(
                "(storage-index {local} {storage_offset} {sign}{width} {})",
                term(index)?
            )
        }
        Term::RecordIndex {
            local,
            storage_offset,
            index,
            record,
            offset,
            ty,
        } => {
            let lane = prefix_projection(PrefixProjection::Record {
                offset: *offset,
                ty: *ty,
                record: *record,
            })?;
            if let Some(offset) = storage_offset {
                format!(
                    "(storage-row-index {local} {offset} {lane} {})",
                    term(index)?
                )
            } else {
                format!("(row-index {local} {lane} {})", term(index)?)
            }
        }
        Term::EntryIndex {
            storage: None,
            local,
            index,
            projection,
        } => {
            format!(
                "(entry-index {local} {} {})",
                prefix_projection(*projection)?,
                term(index)?
            )
        }
        Term::Old(value) => format!("(old {})", term(value)?),
        Term::Add(left, right) => binary("+", left, right)?,
        Term::Subtract(left, right) => binary("-", left, right)?,
        Term::Multiply(left, right) => binary("*", left, right)?,
        Term::CallCount => "direct-calls".into(),
        Term::CallReturnSum => "direct-return-sum".into(),
        Term::CallCaptureSum => "direct-captured-length-sum".into(),
        _ => return Err(OUTSIDE.into()),
    })
}

type LogicalTerm = QuantifiedTerm<Term, QuantifiedPlace>;
type LogicalFormula = QuantifiedBody<Term, QuantifiedPlace>;
type LogicalSequence = QuantifiedSequence<Term, QuantifiedPlace>;

fn quantified_view(place: &QuantifiedPlace) -> String {
    storage(&ProofStorage {
        local: place.local,
        offset: place.field,
        old: place.old,
    })
}

fn quantified_sequence(
    sequence: &LogicalSequence,
    identity: Option<&DefinitionIdentity<'_>>,
) -> Checked<String> {
    Ok(match sequence {
        LogicalSequence::Empty { element } => format!("(empty {})", element_type(*element)?),
        LogicalSequence::Singleton { element, value } => {
            format!(
                "(singleton {} {})",
                element_type(*element)?,
                quantified_term(value, identity)?
            )
        }
        LogicalSequence::View { place, element } => {
            format!(
                "(view {} {})",
                quantified_view(place),
                element_type(*element)?
            )
        }
        LogicalSequence::Update {
            sequence,
            index,
            value,
        } => format!(
            "(update {} {} {})",
            quantified_sequence(sequence, identity)?,
            quantified_term(index, identity)?,
            quantified_term(value, identity)?,
        ),
        LogicalSequence::Slice {
            sequence,
            first,
            end,
        } => format!(
            "(slice {} {} {})",
            quantified_sequence(sequence, identity)?,
            quantified_term(first, identity)?,
            quantified_term(end, identity)?,
        ),
        LogicalSequence::Concat { left, right } => {
            format!(
                "(concat {} {})",
                quantified_sequence(left, identity)?,
                quantified_sequence(right, identity)?
            )
        }
    })
}

fn quantified_read(
    view: String,
    ty: Ty,
    index: &LogicalTerm,
    projection: Option<(Ty, usize)>,
    identity: Option<&DefinitionIdentity<'_>>,
) -> Checked<String> {
    let width = match ty {
        Ty::Unsigned(bits) => format!("u{bits}"),
        Ty::Signed(bits) => format!("i{bits}"),
        _ => return Err(OUTSIDE.into()),
    };
    let index = quantified_term(index, identity)?;
    let field = if let Some((record, offset)) = projection {
        let Ty::Aggregate { id, words } = record else {
            return Err(OUTSIDE.into());
        };
        format!(" (field {id} {words} {offset})")
    } else {
        String::new()
    };
    Ok(format!("(read {view} {width} {index}{field})"))
}

pub(super) fn quantified_term(
    value: &LogicalTerm,
    identity: Option<&DefinitionIdentity<'_>>,
) -> Checked<String> {
    let binary = |op, left, right| -> Checked<_> {
        Ok(format!(
            "({op} {} {})",
            quantified_term(left, identity)?,
            quantified_term(right, identity)?
        ))
    };
    match value {
        LogicalTerm::Free(value) => term(value),
        LogicalTerm::Bound(slot) => Ok(format!("(bound {slot})")),
        LogicalTerm::Add(left, right) => binary("+", left, right),
        LogicalTerm::Subtract(left, right) => binary("-", left, right),
        LogicalTerm::Multiply(left, right) => binary("*", left, right),
        LogicalTerm::Read {
            sequence,
            index,
            ty,
            projection,
        } => quantified_read(
            format!(
                "(view {} {})",
                quantified_view(sequence),
                element_type(sequence.element)?
            ),
            *ty,
            index,
            *projection,
            identity,
        ),
        LogicalTerm::SequenceRead {
            sequence,
            index,
            ty,
            projection,
        } => quantified_read(
            quantified_sequence(sequence, identity)?,
            *ty,
            index,
            *projection,
            identity,
        ),
        LogicalTerm::SequenceLength(sequence) => Ok(format!(
            "(length {})",
            quantified_sequence(sequence, identity)?
        )),
        LogicalTerm::WordArgument { value, ty } => {
            let kind = match ty {
                Ty::Unsigned(width) => format!("u{width}"),
                Ty::Signed(width) => format!("i{width}"),
                _ => return Err(OUTSIDE.into()),
            };
            Ok(format!(
                "(argument {kind} {})",
                quantified_term(value, identity)?
            ))
        }
        LogicalTerm::WordOperation {
            operator: op,
            width,
            left,
            right,
        } => Ok(format!(
            "(word {} {width} {} {})",
            operator(*op)?,
            quantified_term(left, identity)?,
            quantified_term(right, identity)?,
        )),
        LogicalTerm::RankedCall {
            binding,
            name,
            arguments,
        } => {
            let identity = identity.ok_or(OUTSIDE)?;
            let definition = identity(*binding, name)?;
            let arguments = arguments
                .iter()
                .map(|argument| match argument {
                    QuantifiedArgument::Integer(value) => quantified_term(value, Some(identity)),
                    QuantifiedArgument::Sequence(value) => {
                        quantified_sequence(value, Some(identity))
                    }
                })
                .collect::<Checked<Vec<_>>>()?;
            Ok(format!("(ranked {definition} ({}))", arguments.join(" ")))
        }
    }
}

pub(super) fn quantified_formula(
    goal: &LogicalFormula,
    identity: Option<&DefinitionIdentity<'_>>,
) -> Checked<String> {
    let binary = |op, left, right| -> Checked<_> {
        Ok(format!(
            "({op} {} {})",
            quantified_formula(left, identity)?,
            quantified_formula(right, identity)?
        ))
    };
    Ok(match goal {
        LogicalFormula::Truth(truth) => truth.to_string(),
        LogicalFormula::Compare(op, left, right) => format!(
            "({} {} {})",
            comparison(*op),
            quantified_term(left, identity)?,
            quantified_term(right, identity)?
        ),
        LogicalFormula::And(left, right) => binary("and", left, right)?,
        LogicalFormula::Or(left, right) => binary("or", left, right)?,
        LogicalFormula::If(guard, yes, no) => format!(
            "(if {} {} {})",
            quantified_formula(guard, identity)?,
            quantified_formula(yes, identity)?,
            quantified_formula(no, identity)?
        ),
        LogicalFormula::Quantify {
            existential,
            extent,
            body,
        } => {
            let kind = if *existential { "exists" } else { "forall" };
            format!(
                "({kind} {} {})",
                quantified_term(extent, identity)?,
                quantified_formula(body, identity)?
            )
        }
    })
}

pub(super) fn predicate(
    goal: &Predicate,
    calls: &[(usize, &str)],
    identity: Option<&DefinitionIdentity<'_>>,
) -> Checked<String> {
    let binary = |op: &str, left: &Predicate, right: &Predicate| -> Checked<String> {
        Ok(format!(
            "({op} {} {})",
            predicate(left, calls, identity)?,
            predicate(right, calls, identity)?
        ))
    };
    Ok(match goal {
        Predicate::Quantified(claim) => {
            let formula = quantified_formula(&claim.formula, identity)?;
            match &claim.action {
                QuantifiedAction::Claim => formula,
                QuantifiedAction::Instantiate(witnesses) => format!(
                    "(instantiate {formula} {})",
                    witnesses
                        .iter()
                        .map(term)
                        .collect::<Checked<Vec<_>>>()?
                        .join(" ")
                ),
                QuantifiedAction::Witness(witness) => {
                    format!("(witness {formula} {})", term(witness)?)
                }
                QuantifiedAction::Eliminate(conclusion) => {
                    format!(
                        "(eliminate {formula} {})",
                        predicate(conclusion, calls, identity)?
                    )
                }
                QuantifiedAction::Generalize { slot, hints } => {
                    format!(
                        "(generalize {formula} {slot} {})",
                        predicate(hints, calls, identity)?
                    )
                }
                QuantifiedAction::Unfold => format!("(unfold {formula})"),
                QuantifiedAction::UsingLemma {
                    requirements,
                    guarantee,
                    ..
                } => {
                    let required = requirements
                        .iter()
                        .map(|goal| predicate(goal, calls, identity))
                        .collect::<Checked<Vec<_>>>()?
                        .join(" ");
                    let proved = predicate(guarantee, calls, identity)?;
                    format!("(using (requires {required}) (ensures {proved}))")
                }
                QuantifiedAction::OpenExists {
                    slot,
                    conclusion,
                    hints,
                } => format!(
                    "(open-exists {formula} {slot} {} {})",
                    predicate(conclusion, calls, identity)?,
                    predicate(hints, calls, identity)?,
                ),
            }
        }
        Predicate::StableFile(slot) => format!("(stable-file {slot})"),
        Predicate::CaptureBytes { slot, source } => {
            let bytes = match source.as_ref() {
                ByteCapture::Alias(other) => format!("(captured-bytes {other})"),
                ByteCapture::Arbitrary(length) => format!("(arbitrary-bytes {})", term(length)?),
                ByteCapture::Windows(parts) => byte_parts(parts)?,
            };
            format!("(capture-bytes {slot} {bytes})")
        }
        Predicate::CaptureExtent { slot, length } => {
            format!("(capture-extent {slot} {})", term(length)?)
        }
        Predicate::CaptureArgument {
            slot,
            length,
            divisor,
        } => {
            format!(
                "(erased-byte-argument {slot}{})",
                capture_extent(length.as_ref(), *divisor)?
            )
        }
        Predicate::CaptureResult {
            slot,
            length,
            divisor,
        } => {
            format!(
                "(erased-byte-result {slot}{})",
                capture_extent(length.as_ref(), *divisor)?
            )
        }
        Predicate::Truth(value) => value.to_string(),
        Predicate::Boolean(slot) => format!("(local {slot})"),
        Predicate::BooleanField { local, offset } => format!("(bool-field {local} {offset})"),
        Predicate::BooleanTerm(value) => format!("(bool-term {})", term(value)?),
        Predicate::Unchanged(slot) => format!("(unchanged {slot})"),
        Predicate::AllocationRejected {
            local,
            offset,
            bytes,
        } => match bytes {
            Some(bytes) => format!("(allocation-rejected {local} {offset} {})", term(bytes)?),
            None => format!("(allocation-rejected {local} {offset})"),
        },
        Predicate::SameBytes {
            destination,
            at,
            source,
            offset,
            count,
        } => format!(
            "(same-bytes {} {} {} {} {})",
            byte_sequence(destination)?,
            term(at)?,
            byte_sequence(source)?,
            term(offset)?,
            term(count)?,
        ),
        Predicate::OpaqueModel(_) | Predicate::BlockDigest(_) => return Err(OUTSIDE.into()),
        Predicate::ComputedBytes(spec) => {
            let operation = calls
                .iter()
                .find_map(|(id, role)| (*id == spec.callee).then_some(role))
                .ok_or(OUTSIDE)?;
            format!(
                "(computed-bytes {operation} {} {})",
                byte_window(&spec.output)?,
                byte_parts(&spec.input)?,
            )
        }
        Predicate::BytePatternAbsent(spec) => {
            let view = byte_parts(&spec.view)?;
            let pattern = spec
                .pattern
                .iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(" ");
            format!("(byte-pattern-absent {view} ({pattern}))")
        }
        Predicate::EscapedPrefix(spec) => format!(
            "(escaped-prefix {} {} {} {} {})",
            spec.local,
            term(&spec.start)?,
            term(&spec.end)?,
            spec.delimiter,
            spec.escape
        ),
        Predicate::RadixFoldPair(spec) => {
            let bias = match spec.alphabet {
                FoldAlphabet::Consecutive(bias) => bias.to_string(),
                FoldAlphabet::AsciiHex => "ascii_hex".into(),
                FoldAlphabet::AsciiBase64 | FoldAlphabet::Fnv1a64 => return Err(OUTSIDE.into()),
            };
            format!(
                "(radix-fold-pair {} {} {} {} {} {} {} {} {} {})",
                spec.local,
                term(&spec.start[0])?,
                term(&spec.start[1])?,
                spec.width,
                spec.radix,
                bias,
                spec.span,
                spec.minimum[0],
                spec.minimum[1],
                term(&spec.expected)?,
            )
        }
        Predicate::RadixFold(spec) => {
            if spec.inline_bytes.is_some() {
                return Err(INLINE_BYTES_OUTSIDE.into());
            }
            if spec.alphabet == FoldAlphabet::Fnv1a64 {
                return Ok(format!(
                    "(fnv1a64-fold {} {} {} {})",
                    spec.local,
                    term(&spec.start)?,
                    term(&spec.end)?,
                    term(&spec.expected)?,
                ));
            }
            let bias = match spec.alphabet {
                FoldAlphabet::Consecutive(bias) => bias.to_string(),
                FoldAlphabet::AsciiHex => "ascii_hex".into(),
                FoldAlphabet::AsciiBase64 => "ascii_base64".into(),
                FoldAlphabet::Fnv1a64 => return Err(OUTSIDE.into()),
            };
            format!(
                "(radix-fold {} {} {} {} {} {} {})",
                spec.local,
                term(&spec.start)?,
                term(&spec.end)?,
                term(&spec.initial)?,
                spec.radix,
                bias,
                term(&spec.expected)?,
            )
        }
        Predicate::FoldPrefix(spec) => {
            if spec.fixed_base.is_some() {
                return Err(OUTSIDE.into());
            }
            let storage = spec
                .storage_offset
                .map(|offset| format!(" (storage {offset})"))
                .unwrap_or_default();
            let witness = spec
                .witness
                .as_ref()
                .map(term)
                .transpose()?
                .map(|point| format!(" (witness {point})"))
                .unwrap_or_default();
            format!(
                "(fold-prefix {} {}{storage} {} {} (layout {} {} {} {} {}){witness})",
                spec.bytes,
                spec.values,
                prefix_projection(spec.projection)?,
                term(&spec.bound)?,
                spec.stride,
                spec.maximum_width,
                spec.radix,
                spec.bias,
                spec.separator,
            )
        }
        Predicate::SameElements {
            destination,
            source,
            element,
        }
        | Predicate::SameAllocation {
            destination,
            source,
            element,
        } => {
            let kind = if matches!(goal, Predicate::SameElements { .. }) {
                "same-elements"
            } else {
                "same-allocation"
            };
            format!(
                "({kind} {} {} {})",
                element_type(*element)?,
                storage(destination),
                storage(source),
            )
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element,
        } => format!(
            "(same-elements-range {} {} {} {} {})",
            element_type(*element)?,
            storage(destination),
            storage(source),
            term(start)?,
            term(count)?,
        ),
        Predicate::StoredElement {
            storage: owner,
            index,
            value,
            element,
        } => format!(
            "(stored-element {} {} {} {})",
            element_type(*element)?,
            storage(owner),
            term(index)?,
            storage(value),
        ),
        Predicate::SameElementValue {
            left,
            right,
            element,
        } => format!(
            "(same-element-value {} {} {})",
            element_type(*element)?,
            storage(left),
            storage(right),
        ),
        Predicate::MappedElements(spec) => {
            let operation = calls
                .iter()
                .find_map(|(id, role)| (*id == spec.function).then_some(role))
                .ok_or(OUTSIDE)?;
            let arguments = spec
                .arguments
                .iter()
                .map(term)
                .collect::<Checked<Vec<_>>>()?;
            let arguments = if arguments.is_empty() {
                String::new()
            } else {
                format!(" {}", arguments.join(" "))
            };
            format!(
                "(mapped-elements {} {} {} {} {} (operation {operation}{arguments}))",
                element_type(spec.element)?,
                storage(&spec.destination),
                storage(&spec.source),
                term(&spec.start)?,
                term(&spec.count)?
            )
        }
        Predicate::SameElementsExcept {
            local,
            index,
            second: None,
            element: Element::Record { words, .. },
        } => {
            format!("(same-elements-except {local} {words} {})", term(index)?)
        }
        Predicate::SameElementsExcept {
            local,
            index,
            second: None,
            element: Element::Unsigned(64),
        } => format!("(same-elements-except {local} u64 {})", term(index)?),
        Predicate::Pairs(spec) if spec.keys.is_none() && spec.swap.is_none() => format!(
            "(permuted-elements {} {})",
            spec.values,
            element_type(spec.value_element)?,
        ),
        Predicate::ProbeIndex(spec) if spec.placement.is_none() && spec.refresh.is_none() => {
            let Ty::Aggregate { words, .. } = spec.row_type else {
                return Err(OUTSIDE.into());
            };
            let [offset, length] = spec.row_fields;
            let rows = probe_operand(spec.rows);
            let arena = probe_operand(spec.arena);
            let layout = format!("(key-fields {words} {offset} {length})");
            match (&spec.buckets, &spec.rejection, &spec.uniqueness) {
                (None, None, Some(UniqueKeysProof::Claim)) => {
                    format!("(unique-word-keys {rows} {arena} {layout})")
                }
                (Some(buckets), None, None) if spec.allows_empty_ring => format!(
                    "(probe-index-or-empty {rows} {arena} {} {} {layout})",
                    probe_operand(*buckets),
                    term(&spec.initialized)?
                ),
                (None, Some(query), None)
                    if query.kind == ProbeQueryKind::RowKeys
                        && query.whole_rows
                        && query.step.is_none()
                        && query.conflict.is_none()
                        && query.same_row.is_none() =>
                {
                    format!(
                        "(word-key-absent {rows} {arena} {} {layout})",
                        probe_operand(query.key)
                    )
                }
                _ => return Err(OUTSIDE.into()),
            }
        }
        Predicate::RowPrefix(spec) => {
            let RowRelationSpec::Equal { left, right } = &spec.relation else {
                return Err(OUTSIDE.into());
            };
            let witness = spec
                .witness
                .as_ref()
                .map(term)
                .transpose()?
                .map(|point| format!(" (witness {point})"))
                .unwrap_or_default();
            format!(
                "(equal-row-prefix {} {} {}{witness})",
                term(&spec.bound)?,
                row_field(left)?,
                row_field(right)?,
            )
        }
        Predicate::SequencePrefix(spec) => {
            let shift = spec
                .shift
                .as_deref()
                .map(term)
                .transpose()?
                .map(|start| format!(" (shift {start})"))
                .unwrap_or_default();
            let version = if spec.entry { "entry" } else { "current" };
            let rhs = match &spec.rhs {
                PrefixRhs::Fixed(rhs) => term(rhs)?,
                PrefixRhs::Index => "relative-index".into(),
                PrefixRhs::HeapChild(_) => {
                    return Err("typed-core projection does not support heap edge claims".into());
                }
                PrefixRhs::Adjacent => "adjacent".into(),
                PrefixRhs::Lookup {
                    local,
                    storage_offset,
                    projection,
                    index,
                    positional,
                } => {
                    let kind = if *positional {
                        "positional-lookup"
                    } else {
                        "lookup"
                    };
                    let storage = storage_offset
                        .map(|offset| format!(" (storage {offset})"))
                        .unwrap_or_default();
                    format!(
                        "({kind} {local}{storage} {} {})",
                        prefix_projection(*projection)?,
                        prefix_projection(*index)?,
                    )
                }
            };
            let witness = spec
                .witness
                .as_ref()
                .map(term)
                .transpose()?
                .map(|point| format!(" (witness {point})"))
                .unwrap_or_default();
            let storage = spec
                .storage_offset
                .map(|offset| format!(" (storage {offset})"))
                .unwrap_or_default();
            let mask = if let Some(mask) = &spec.mask {
                let shift = mask
                    .shift
                    .as_deref()
                    .map(term)
                    .transpose()?
                    .map(|start| format!(" (shift {start})"))
                    .unwrap_or_default();
                format!(
                    " (equal-adjacent {} {}{shift})",
                    mask.local,
                    prefix_projection(mask.projection)?,
                )
            } else {
                String::new()
            };
            let mut domain = String::new();
            for (name, boundary) in [("lower", &spec.lower), ("except", &spec.excluded)] {
                if let Some(boundary) = boundary {
                    write!(domain, " ({name} {})", term(boundary)?).expect("writing into a String");
                }
            }
            format!(
                "(prefix {}{storage} {version}{shift} {} {} {} {rhs}{witness}{mask}{domain})",
                spec.local,
                prefix_projection(spec.projection)?,
                comparison(spec.comparison),
                term(&spec.bound)?,
            )
        }
        Predicate::Compare(op, left, right) => {
            let op = comparison(*op);
            format!("({op} {} {})", term(left)?, term(right)?)
        }
        Predicate::Old(inner) => format!("(old {})", predicate(inner, calls, identity)?),
        Predicate::And(left, right) => binary("and", left, right)?,
        Predicate::Or(left, right) => binary("or", left, right)?,
        Predicate::EqualBool(left, right, true) => binary("=", left, right)?,
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => format!(
            "(if {} {} {})",
            predicate(condition, calls, identity)?,
            predicate(then_predicate, calls, identity)?,
            predicate(else_predicate, calls, identity)?,
        ),
        Predicate::ResultMatch {
            local,
            offset,
            arms,
            ..
        } => {
            let mut result = if *offset == 0 {
                format!("(match {local}")
            } else {
                format!("(match-field {local} {offset}")
            };
            for (tag, arm) in arms {
                write!(result, " ({tag} {})", predicate(arm, calls, identity)?)
                    .expect("writing into a String");
            }
            result.push(')');
            result
        }
        _ => return Err(OUTSIDE.into()),
    })
}

pub(super) fn element_type(element: Element) -> Checked<String> {
    Ok(match element {
        Element::Unsigned(bits @ (8 | 64)) => format!("u{bits}"),
        Element::Record { words, .. } => format!("record-{words}"),
        Element::OwnedRegion => "byte-region".to_owned(),
        _ => return Err(OUTSIDE.into()),
    })
}

fn storage(storage: &ProofStorage) -> String {
    let version = if storage.old { "entry" } else { "current" };
    if let Some(offset) = storage.offset {
        format!("({version} {} {offset})", storage.local)
    } else {
        format!("({version} {})", storage.local)
    }
}

fn row_field(field: &RowFieldSpec) -> Checked<String> {
    let sequence = storage(&ProofStorage {
        local: field.local,
        offset: field.storage_offset,
        old: field.entry,
    });
    let shift = field
        .shift
        .as_deref()
        .map(term)
        .transpose()?
        .map(|start| format!(" (shift {start})"))
        .unwrap_or_default();
    Ok(format!(
        "({sequence} {}{shift})",
        prefix_projection(field.projection)?,
    ))
}

fn probe_operand(operand: ProbeOperand) -> String {
    storage(&ProofStorage {
        local: operand.local,
        offset: operand.offset,
        old: operand.old,
    })
}

fn capture_extent(length: Option<&Term>, divisor: Option<u64>) -> Checked<String> {
    Ok(if let Some(divisor) = divisor {
        format!(" (block-width {divisor})")
    } else if let Some(length) = length {
        format!(" {}", term(length)?)
    } else {
        String::new()
    })
}

fn byte_parts(parts: &ByteParts) -> Checked<String> {
    let first = byte_window(&parts.first)?;
    Ok(if let Some(last) = &parts.last {
        format!("(byte-concat {first} {})", byte_window(last)?)
    } else {
        first
    })
}

fn byte_sequence(sequence: &ProofSequence) -> Checked<String> {
    if let Some(slot) = sequence.capture {
        return Ok(format!("(captured-bytes {slot})"));
    }
    if sequence.file_image {
        return Ok(format!("(file-image {})", sequence.local));
    }
    if sequence.inline_bytes.is_some() {
        return Err(INLINE_BYTES_OUTSIDE.into());
    }
    Ok(storage(&ProofStorage {
        local: sequence.local,
        offset: sequence.region_offset,
        old: sequence.old,
    }))
}

fn byte_window(window: &ByteWindow) -> Checked<String> {
    Ok(format!(
        "(byte-window {} {} {})",
        byte_sequence(&window.sequence)?,
        term(&window.start)?,
        term(&window.length)?,
    ))
}

fn comparison(op: Comparison) -> &'static str {
    match op {
        Comparison::Equal => "=",
        Comparison::NotEqual => "!=",
        Comparison::Less => "<",
        Comparison::LessEqual => "<=",
        Comparison::Greater => ">",
        Comparison::GreaterEqual => ">=",
    }
}

fn prefix_projection(projection: PrefixProjection) -> Checked<String> {
    match projection {
        PrefixProjection::Integer(ty) if ty.integer_bits().is_some() => Ok("integer".into()),
        PrefixProjection::Record {
            offset,
            ty,
            record: Ty::Aggregate { words, .. },
        } if ty.integer_bits().is_some() => Ok(format!("(lane {words} {offset})")),
        PrefixProjection::StridedByte(stride) => Ok(format!("(byte-stride {stride})")),
        PrefixProjection::RecordPair {
            first: (first, Ty::Unsigned(first_width)),
            second: (second, Ty::Unsigned(second_width)),
            record: Ty::Aggregate { words, .. },
            difference,
        } => {
            let operation = if difference { "difference" } else { "sum" };
            Ok(format!(
                "({operation}-lanes {words} {first} {first_width} {second} {second_width})"
            ))
        }
        PrefixProjection::LexRank {
            record: Ty::Aggregate { words, .. },
            fields: [offset, length, index],
            bytes,
        } => Ok(format!(
            "(lex-rank {words} {offset} {length} {index} {bytes})"
        )),
        _ => Err(OUTSIDE.into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::FoldSpec;

    #[test]
    fn inline_byte_claims_are_outside_the_typed_source_projection() {
        let current = ProofSequence {
            file_image: false,
            local: 2,
            region_offset: None,
            inline_bytes: None,
            capture: None,
            storage: false,
            old: false,
        };
        let historical_field = ProofSequence {
            region_offset: Some(1),
            old: true,
            ..current
        };
        assert_eq!(byte_sequence(&current).unwrap(), "(current 2)");
        assert_eq!(byte_sequence(&historical_field).unwrap(), "(entry 2 1)");

        let inline = ProofSequence {
            inline_bytes: Some(8),
            ..historical_field
        };
        for (destination, source) in [(inline, current), (current, inline)] {
            let claim = Predicate::SameBytes {
                destination,
                at: Term::Constant(0),
                source,
                offset: Term::Constant(0),
                count: Term::Constant(1),
            };
            assert_eq!(
                predicate(&claim, &[], None).unwrap_err(),
                INLINE_BYTES_OUTSIDE
            );
        }

        let fold = FoldSpec {
            local: 2,
            inline_bytes: None,
            start: Term::Constant(0),
            end: Term::Constant(8),
            initial: Term::Constant(0),
            radix: 256,
            alphabet: FoldAlphabet::Consecutive(0),
            expected: Term::Constant(0),
        };
        let mut claim = Predicate::RadixFold(Box::new(fold));
        assert_eq!(
            predicate(&claim, &[], None).unwrap(),
            "(radix-fold 2 0 8 0 256 0 0)"
        );
        let Predicate::RadixFold(fold) = &mut claim else {
            unreachable!()
        };
        fold.inline_bytes = Some((1, 8));
        assert_eq!(
            predicate(&claim, &[], None).unwrap_err(),
            INLINE_BYTES_OUTSIDE
        );
    }
}

// Copyright Bret Taylor

//! Check loop invariants and required decrease measures over typed state.

use super::{
    Check, LITERAL_ORIGIN, OUTSIDE, Path, Planner, Value, boolean, evaluate_term, limit,
    record_fields, records, storage, tick, windows,
};
use crate::{
    ir::{Block, Expr, ExprKind, ScopeCheck, Stmt, Ty},
    linear::Linear,
    proof::{LoopProof, Predicate},
};
use std::collections::{BTreeMap, BTreeSet};

impl Planner<'_> {
    pub(super) fn ranked_loop(
        &mut self,
        condition: &Expr,
        body: &Block,
        proof: &LoopProof,
        mut path: Path,
    ) -> Check<Vec<Path>> {
        if path.entry_record_owners.len() > 1 {
            return Err(OUTSIDE.into());
        }
        let invariants = proof
            .invariants
            .iter()
            .filter(|predicate| !self.omits_ranked(predicate))
            .collect::<Vec<_>>();
        path.byte_exclusions_active |= invariants
            .iter()
            .any(|predicate| indexed_byte_disequality(predicate));
        let rank = proof.decreases.as_ref();
        // An unannotated partial loop has the invariant true. We still
        // check its guard and one arbitrary iteration after havoc.
        if self.function.proof.terminates && rank.is_none() {
            return Err(OUTSIDE.into());
        }
        let (assigned, writes_owned_bytes) = assigned_slots(
            condition,
            body,
            self.program,
            self.function,
            &mut self.remaining,
        )?;
        let mut exits = Vec::new();
        for mut entry in self.clauses(invariants.iter().copied(), vec![path], true)? {
            let record_owners = entry
                .values
                .iter()
                .filter_map(|value| match value {
                    Some(Value::Storage(owner))
                        if matches!(owner.element, Ty::Aggregate { .. }) =>
                    {
                        Some(owner.origin)
                    }
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            for origin in record_owners {
                windows::forget(&mut entry, origin);
                let version = entry.record_owner_epochs.entry(origin).or_default();
                *version = version.checked_add(1).ok_or(OUTSIDE)?;
            }
            // At an arbitrary head, only loop-carried changes need new values.
            // Input views and values that are never assigned retain their facts.
            for (&slot, assignment) in &assigned {
                if self.function.mutable_locals.contains(&slot) && entry.values[slot].is_some() {
                    let ty = self.function.locals[slot];
                    let value = if let Assignment::Fields(offsets) = assignment {
                        let shape = record_fields(self.program, ty).ok_or(OUTSIDE)?;
                        let Value::Record(mut fields) = entry.value(slot)? else {
                            return Err(OUTSIDE.into());
                        };
                        for &offset in offsets {
                            let ty = *shape.get(offset).ok_or(OUTSIDE)?;
                            *fields.get_mut(offset).ok_or(OUTSIDE)? =
                                entry.fresh_cell(self.program, ty)?;
                        }
                        Value::Record(fields)
                    } else if storage::scalar_element(ty).is_some()
                        || super::record_writes::owner_element(self.program, ty).is_some()
                    {
                        let mut owner = entry.value(slot)?.storage()?;
                        if !entry.record_owner_epochs.contains_key(&owner.origin) {
                            windows::forget(&mut entry, owner.origin);
                        }
                        owner.forget_current(&mut entry)?;
                        Value::Storage(owner)
                    } else if let Some(fields) = record_fields(self.program, ty) {
                        let cells = fields
                            .iter()
                            .map(|&ty| entry.fresh_cell(self.program, ty))
                            .collect::<Check<Vec<_>>>()?;
                        Value::Record(cells)
                    } else {
                        Value::Scalar(entry.fresh(ty)?)
                    };
                    entry.values[slot] = Some(value);
                }
            }
            if writes_owned_bytes {
                let byte_owners = entry
                    .values
                    .iter()
                    .filter_map(|value| match value {
                        Some(Value::Storage(owner)) if owner.element == Ty::Unsigned(8) => {
                            Some(owner.origin)
                        }
                        _ => None,
                    })
                    .collect::<BTreeSet<_>>();
                for origin in byte_owners {
                    windows::forget(&mut entry, origin);
                }
            }
            if entry.counted_calls.is_some() {
                entry.counted_calls = Some(entry.fresh_nonnegative()?);
            }
            for slot in 0..self.function.parameters {
                if self.function.proof.writes.contains(&slot) {
                    match entry.value(slot)? {
                        Value::Slice(slice) if super::record_writes::native_view(&slice) => {
                            super::record_writes::invalidate(&mut entry, &slice, None)?
                        }
                        Value::Slice(slice) if super::record_writes::projected_view(&slice) => {
                            super::record_writes::invalidate_projected(&mut entry, &slice);
                        }
                        Value::Slice(slice) if matches!(slice.element, Ty::Aggregate { .. }) => {
                            windows::forget(&mut entry, slice.origin)
                        }
                        Value::Slice(slice) => windows::forget_view(&mut entry, slice)?,
                        Value::Reference(reference) => records::forget(&mut entry, &reference)?,
                        Value::ForeignLoan { mutable: true, .. } => {}
                        _ => return Err(OUTSIDE.into()),
                    }
                }
            }
            for id in 0..entry.subviews {
                windows::forget(&mut entry, LITERAL_ORIGIN + id);
            }
            if entry.paired.is_some() {
                super::pairs::prepare_loop(&mut entry, &proof.invariants)?;
            }
            super::record_writes::retain_loop_permutation(
                &mut entry,
                &proof.invariants,
                self.entry,
            )?;
            for mut head in self.clauses(invariants.iter().copied(), vec![entry], false)? {
                let previous = rank
                    .map(|rank| {
                        evaluate_term(
                            rank,
                            &mut head,
                            self.entry,
                            false,
                            &mut self.remaining,
                            &mut self.roots,
                        )
                    })
                    .transpose()?;
                for (head, test) in self.expression(condition, head)? {
                    for (entered, active) in boolean(head, test.scalar()?)? {
                        if !active {
                            exits.push(entered);
                            continue;
                        }
                        if let Some(previous) = &previous {
                            self.goal(&entered, previous.clone())?;
                        }
                        let resources = entered.allocations.clone();
                        for (edge, _) in self.block(body, vec![entered])? {
                            if resources != edge.allocations {
                                return Err(OUTSIDE.into());
                            }
                            for mut edge in
                                self.clauses(invariants.iter().copied(), vec![edge], true)?
                            {
                                if let (Some(rank), Some(previous)) = (rank, &previous) {
                                    let next = evaluate_term(
                                        rank,
                                        &mut edge,
                                        self.entry,
                                        false,
                                        &mut self.remaining,
                                        &mut self.roots,
                                    )?;
                                    self.goal(
                                        &edge,
                                        previous.clone().sub(next)?.sub(Linear::constant(1))?,
                                    )?;
                                }
                            }
                        }
                    }
                }
                exits = limit(exits)?;
            }
        }
        limit(exits)
    }
}

fn indexed_byte_disequality(predicate: &crate::proof::Predicate) -> bool {
    indexed_byte_disequalities(predicate) != 0
}

pub(super) fn indexed_byte_disequalities(predicate: &crate::proof::Predicate) -> u8 {
    use crate::proof::{Comparison, Predicate, Term};
    let observed = |term: &Term| {
        matches!(
            term,
            Term::Index {
                ty: Ty::Unsigned(8),
                ..
            }
        )
    };
    let literal = |term: &Term| matches!(term, Term::Constant(value) if (0..=255).contains(value));
    match predicate {
        Predicate::Compare(Comparison::NotEqual, left, right) => {
            u8::from(observed(left) && literal(right) || literal(left) && observed(right))
        }
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            (indexed_byte_disequalities(left) + indexed_byte_disequalities(right)).min(2)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => (indexed_byte_disequalities(condition)
            + indexed_byte_disequalities(then_predicate)
            + indexed_byte_disequalities(else_predicate))
        .min(2),
        _ => 0,
    }
}

enum Assignment {
    Whole,
    Fields(BTreeSet<usize>),
}

// The typed assignment inventory also traverses the guard and scoped
// expression blocks. A returned path cannot become a loop back edge.
fn assigned_slots(
    condition: &Expr,
    body: &Block,
    program: &crate::ir::Program,
    function: &crate::ir::Function,
    budget: &mut usize,
) -> Check<(BTreeMap<usize, Assignment>, bool)> {
    enum Node<'a> {
        Expression(&'a Expr),
        Block(&'a Block),
    }

    let mut assigned = BTreeMap::new();
    let mut writes_owned_bytes = false;
    let mut pending = vec![Node::Expression(condition), Node::Block(body)];
    while let Some(node) = pending.pop() {
        tick(budget)?;
        match node {
            Node::Block(block) => {
                pending.extend(block.tail.as_deref().map(Node::Expression));
                for stmt in &block.statements {
                    match stmt {
                        Stmt::Set(slot, value) => {
                            if function.locals[*slot] == storage::TYPE
                                || super::record_writes::owner_element(
                                    program,
                                    function.locals[*slot],
                                )
                                .is_some()
                            {
                                return Err(OUTSIDE.into());
                            }
                            assigned.insert(*slot, Assignment::Whole);
                            pending.push(Node::Expression(value));
                        }
                        Stmt::SetField {
                            local,
                            offset,
                            value,
                        } => {
                            let assignment = assigned
                                .entry(*local)
                                .or_insert_with(|| Assignment::Fields(BTreeSet::new()));
                            if let Assignment::Fields(fields) = assignment {
                                fields.insert(*offset);
                            }
                            pending.push(Node::Expression(value));
                        }
                        Stmt::Eval(value)
                        | Stmt::Return(value)
                        | Stmt::SetBorrowedField { value, .. } => {
                            pending.push(Node::Expression(value))
                        }
                        Stmt::Store { base, index, value } => {
                            writes_owned_bytes |= value.ty == Ty::Unsigned(8);
                            pending.push(Node::Expression(base));
                            pending.push(Node::Expression(index));
                            pending.push(Node::Expression(value));
                        }
                        Stmt::While {
                            condition, body, ..
                        } => {
                            pending.push(Node::Expression(condition));
                            pending.push(Node::Block(body));
                        }
                        Stmt::Assert(
                            Predicate::CaptureBytes { .. } | Predicate::CaptureProjection { .. },
                        ) => {
                            return Err(OUTSIDE.into());
                        }
                        Stmt::Assert(_)
                        | Stmt::ApplyLemma {
                            recursive_rank: None,
                            ..
                        }
                        | Stmt::ScopeCheck(ScopeCheck::EndLoans) => {}
                        _ => return Err(OUTSIDE.into()),
                    }
                }
            }
            Node::Expression(expr) => match &expr.kind {
                ExprKind::StorageExtent { .. } => {}
                ExprKind::ReleaseStorage {
                    owner,
                    return_on_nonempty: false,
                } => {
                    pending.push(Node::Expression(owner));
                }
                ExprKind::PopStorage { local, element }
                    if storage::scalar_element(function.locals[*local]) == Some(element.ty())
                        || super::record_writes::owner_element(
                            program,
                            function.locals[*local],
                        ) == Some(element.ty()) =>
                {
                    assigned.insert(*local, Assignment::Whole);
                }
                ExprKind::InitializeStorage {
                    local,
                    value,
                    element,
                    return_on_full: false,
                } if storage::scalar_element(function.locals[*local]) == Some(element.ty())
                    || super::record_writes::owner_element(program, function.locals[*local])
                        == Some(element.ty()) =>
                {
                    assigned.insert(*local, Assignment::Whole);
                    pending.push(Node::Expression(value));
                }
                ExprKind::BorrowRecord { local, offset: 0 }
                    if expr.ty.borrow_mutability() == Some(true) =>
                {
                    assigned.insert(*local, Assignment::Whole);
                }
                ExprKind::Unit
                | ExprKind::Number(_)
                | ExprKind::Local(_)
                | ExprKind::MoveLocal(_)
                | ExprKind::MoveField { .. }
                | ExprKind::ReadBorrowedField { .. }
                | ExprKind::RecordArray { .. }
                | ExprKind::BorrowRecord { .. } => {}
                ExprKind::Cast { value, .. }
                | ExprKind::Borrow(value)
                | ExprKind::Reinterpret(value)
                | ExprKind::RepeatArray(value)
                | ExprKind::Len(value)
                | ExprKind::Project { base: value, .. } => pending.push(Node::Expression(value)),
                ExprKind::Binary { left, right, .. }
                | ExprKind::Index {
                    base: left,
                    index: right,
                    ..
                } => {
                    pending.push(Node::Expression(left));
                    pending.push(Node::Expression(right));
                }
                ExprKind::Subslice { base, start, end } => {
                    pending.extend(
                        [base, start, end]
                            .into_iter()
                            .map(|operand| Node::Expression(operand)),
                    );
                }
                ExprKind::MatchTag { value, arms } => {
                    pending.push(Node::Expression(value));
                    pending.extend(arms.iter().map(|arm| Node::Block(&arm.body)));
                }
                ExprKind::Call { args, .. } => {
                    if expr.erased_call.is_some() {
                        return Err(OUTSIDE.into());
                    }
                    writes_owned_bytes = true;
                    pending.extend(args.iter().map(Node::Expression));
                }
                ExprKind::Array(args) => pending.extend(args.iter().map(Node::Expression)),
                ExprKind::Pack { fields, .. } => {
                    pending.extend(fields.iter().map(|(_, value)| Node::Expression(value)));
                }
                ExprKind::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    pending.push(Node::Expression(condition));
                    pending.push(Node::Block(then_body));
                    pending.extend(else_body.as_ref().map(Node::Block));
                }
                _ => return Err(OUTSIDE.into()),
            },
        }
    }
    Ok((assigned, writes_owned_bytes))
}

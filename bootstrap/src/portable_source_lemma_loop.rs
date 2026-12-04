// Copyright Bret Taylor

//! Induction over typed scalar locals and immutable view observations.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Check, Checker, Judgment, OUTSIDE, Records, STEPS, Scope, Source, Value, View, body, compare,
    unsigned,
};
use crate::{
    ir::{Binary, Block, Callee, Expr, ExprKind, Function, Program, ScopeCheck, Stmt, Ty},
    package_proof::PublishedClaims,
    proof::{Comparison, LoopProof, Predicate, QuantifiedAction},
};

// This range is separate from temporarily opened quantified binders.
const LOOP_VARIABLE: usize = 1 << 20;
// Fresh call results are distinct from both loop-carried and quantified indices.
const CALL_RESULT: usize = 1 << 21;
const ENTRY_FIELD: usize = 1 << 22;

struct RuntimeProofs<'a> {
    published: &'a PublishedClaims,
    callees: &'a BTreeSet<usize>,
    ranked_fragment: Option<&'a Predicate>,
}

fn is_unfold(predicate: &Predicate) -> bool {
    matches!(predicate, Predicate::Quantified(claim) if matches!(claim.action, QuantifiedAction::Unfold))
}

fn has_unfold(block: &Block) -> bool {
    block.statements.iter().any(|statement| match statement {
        Stmt::Assert(hint) => is_unfold(hint),
        Stmt::While { body, .. } => has_unfold(body),
        _ => false,
    })
}

// The inventory only chooses this checker. Each executed application is
// still validated against the exact admitted theorem and its premises.
fn has_application(block: &Block, published: &PublishedClaims) -> bool {
    fn in_expression(expr: &Expr, published: &PublishedClaims) -> bool {
        if let ExprKind::If {
            then_body,
            else_body,
            ..
        } = &expr.kind
        {
            has_application(then_body, published)
                || else_body
                    .as_ref()
                    .is_some_and(|other| has_application(other, published))
        } else {
            false
        }
    }
    block.statements.iter().any(|statement| match statement {
        Stmt::ApplyLemma {
            theorem,
            recursive_rank: None,
            ..
        } => published.admits_lemma_reference(theorem),
        Stmt::While { body, .. } => has_application(body, published),
        Stmt::Eval(expr) | Stmt::Set(_, expr) | Stmt::Return(expr) => {
            in_expression(expr, published)
        }
        _ => false,
    }) || block
        .tail
        .as_deref()
        .is_some_and(|value| in_expression(value, published))
}

pub(crate) fn loop_obligations(
    program: &Program,
    function: &Function,
    admitted: &PublishedClaims,
    callees: &BTreeSet<usize>,
    checked_call: bool,
    ranked_fragment: Option<&Predicate>,
) -> Check<Vec<Judgment>> {
    crate::proof_budget::function_depth(&function.body)?;
    let match_call = function.body.tail.as_deref().is_some_and(|expr| {
        matches!(&expr.kind, ExprKind::MatchTag { value, .. }
            if value.ty.words() > 2
                && matches!(value.kind, ExprKind::Call { callee: Callee::Function(id), .. } if callees.contains(&id)))
    });
    let ranked = !checked_call && has_unfold(&function.body);
    let branch = function.body.statements.iter().any(|statement| {
        matches!(statement, Stmt::Eval(value) if matches!(value.kind, ExprKind::If { .. }))
    });
    let tagged_result = runtime_variants(program, function.result).is_some();
    let mut guarded_call = false;
    let mut scoped_call = false;
    if checked_call {
        for id in &function.calls {
            let Some(callee) = program.functions.get(*id) else {
                continue;
            };
            if !readonly(callee) || callee.proof.ensures.is_none() {
                continue;
            }
            let local = callees.contains(id)
                && callee.representation_scope == function.representation_scope;
            let scalar = unsigned(callee.result).is_ok();
            let tagged = local && tagged_result && callee.result == function.result;
            guarded_call |= branch && (tagged || scalar && admitted.admits_imported_call(callee));
            scoped_call |= scalar && local && tagged_result;
        }
    }
    let candidate = if checked_call {
        scoped_call || guarded_call || match_call
    } else {
        ranked || match_call || has_application(&function.body, admitted)
    };
    if !readonly(function)
        || !candidate
        || function.locals[..function.parameters].iter().any(|ty| {
            !matches!(ty, Ty::Slice { mutable: false, .. })
                && unsigned(*ty).is_err()
                && (!ranked || runtime_plain_fields(program, *ty).is_none())
        })
    {
        return Err(OUTSIDE.into());
    }
    if function.result != Ty::Unit && unsigned(function.result).is_err() {
        if runtime_variants(program, function.result).is_none()
            && (!ranked || runtime_plain_fields(program, function.result).is_none())
        {
            return Err(OUTSIDE.into());
        }
    }
    let proofs = RuntimeProofs {
        published: admitted,
        callees,
        ranked_fragment,
    };
    let (mut checker, scope) = runtime_entry(
        program,
        function,
        (ranked || guarded_call || match_call).then_some(admitted),
        ranked,
    )?;
    if ranked {
        checker.remaining = 8 * STEPS;
    }
    let (result, guarantee) = function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let guarantee = ranked_fragment.unwrap_or(guarantee);
    let mut induction = LOOP_VARIABLE;
    for scope in checker.runtime_statements(
        &function.body.statements,
        scope,
        &proofs,
        Some(&mut induction),
    )? {
        if let Some(tail) = function.body.tail.as_deref() {
            checker.runtime_return(tail, scope, &proofs, *result, guarantee)?;
        } else if function.result == Ty::Unit {
            let conclusion = checker.source.formula(guarantee, &scope)?;
            checker.require_forward(&scope, &conclusion)?;
        } else {
            return Err(OUTSIDE.into());
        }
    }
    Ok(checker.roots.into_values().collect())
}

pub(crate) fn word_store_obligations(
    program: &Program,
    function: &Function,
    admitted: &PublishedClaims,
    callees: &BTreeSet<usize>,
) -> Check<Vec<Judgment>> {
    if function.proof.writes.len() != 1 || !function.mutable_locals.is_empty() {
        return Err(OUTSIDE.into());
    }
    let slot = function
        .proof
        .writes
        .iter()
        .copied()
        .next()
        .ok_or(OUTSIDE)?;
    let parameters = &function.locals[..function.parameters];
    if function.result != Ty::Unit
        || function.host_io
        || !function.proof.terminates
        || !function.proof.no_trap
        || function.proof.stream_io
        || function.proof.deterministic_bytes
        || !function.calls.is_empty()
        || parameters.get(slot)
            != Some(&Ty::Slice {
                element: crate::ir::Element::Unsigned(64),
                mutable: true,
            })
        || parameters
            .iter()
            .enumerate()
            .any(|(index, &ty)| index != slot && unsigned(ty).is_err())
        || function.body.tail.is_some()
        || function
            .body
            .statements
            .iter()
            .filter(|step| matches!(step, Stmt::Store { .. }))
            .count()
            != 1
    {
        return Err(OUTSIDE.into());
    }
    crate::proof_budget::function_depth(&function.body)?;
    let mut checker = runtime_checker(program, function);
    let mut scope = Scope {
        mutable_view: Some(slot),
        ..Scope::default()
    };
    for premise in &function.proof.requires {
        scope.remember(checker.source.formula(premise, &scope)?);
    }
    let (_, guarantee) = function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let proofs = RuntimeProofs {
        published: admitted,
        callees,
        ranked_fragment: None,
    };
    let exits = checker.runtime_statements(&function.body.statements, scope, &proofs, None)?;
    for exit in exits {
        if exit.word_write.is_none() {
            return Err(OUTSIDE.into());
        }
        let conclusion = checker.source.formula(guarantee, &exit)?;
        checker.require_guarded(&exit, &conclusion)?;
    }
    Ok(checker.roots.into_values().collect())
}

fn readonly(function: &Function) -> bool {
    !function.host_io
        && function.proof.writes.is_empty()
        && function.proof.no_trap
        && function.proof.terminates
        && function.borrowed_result.is_none()
        && !function.proof.stream_io
        && !function.proof.deterministic_bytes
}

fn runtime_checker<'a>(program: &'a Program, function: &'a Function) -> Checker<'a, 'a> {
    Checker {
        source: Source {
            lemma: function,
            records: Records::Runtime(program),
            view_arguments: None,
            ranked_imports: None,
            models: &program.proof_lemmas,
        },
        next: 0,
        remaining: STEPS,
        forward_body: true,
        branch_requirements: true,
        logical_views: true,
        symbols: BTreeMap::new(),
        roots: BTreeMap::new(),
    }
}

pub(super) fn mixed_immutable_views(function: &Function) -> bool {
    let mut bytes = false;
    let mut words = false;
    let mut records = false;
    for ty in &function.locals[..function.parameters] {
        match ty {
            Ty::Slice {
                element,
                mutable: false,
            } => match element {
                crate::ir::Element::Unsigned(8) => bytes = true,
                crate::ir::Element::Unsigned(16 | 32 | 64) => words = true,
                crate::ir::Element::Record { .. } => records = true,
                _ => return false,
            },
            ty if unsigned(*ty).is_ok() => {}
            _ => return false,
        }
    }
    bytes && words && records
}

fn runtime_entry<'a>(
    program: &'a Program,
    function: &'a Function,
    ranked_imports: Option<&'a PublishedClaims>,
    ranked: bool,
) -> Check<(Checker<'a, 'a>, Scope)> {
    let mut checker = runtime_checker(program, function);
    checker.source.ranked_imports = ranked_imports;
    let mut scope = Scope::default();
    if ranked {
        if let Some(count) = function.proof.counted_callee {
            if !count.count_calls || count.sum.is_some() {
                return Err(OUTSIDE.into());
            }
            scope.call_count = Some(Value::Integer(0));
        }
        for (slot, ty) in function.locals[..function.parameters]
            .iter()
            .copied()
            .enumerate()
        {
            if let Some(fields) = runtime_plain_fields(program, ty) {
                for (offset, ty) in fields.iter().copied().enumerate() {
                    let width = if ty == Ty::Bool { 1 } else { unsigned(ty)? };
                    let value = Value::Arbitrary(ENTRY_FIELD + slot * 8 + offset);
                    scope.runtime_widths.insert(value.clone(), width);
                    scope.remember(compare(
                        Comparison::LessEqual,
                        Value::Integer(0),
                        value.clone(),
                    ));
                    scope.remember(compare(
                        Comparison::LessEqual,
                        value.clone(),
                        Value::Integer((1_i128 << width) - 1),
                    ));
                    scope.tagged_fields.insert((slot, offset), (ty, value));
                }
            }
        }
    }
    for requirement in &function.proof.requires {
        scope.remember(
            checker
                .source
                .formula(requirement, &scope)
                .map_err(|e| format!("loop entry premise: {e}"))?,
        );
    }
    Ok((checker, scope))
}

// Apply the returning contract of an exact same-provider routine in the
// checked call graph. Each nominal tag is a separate fresh result scope.
pub(crate) fn tagged_forwarding_obligations(
    program: &Program,
    function: &Function,
    callees: &BTreeSet<usize>,
) -> Check<Vec<Judgment>> {
    let variants = runtime_variants(program, function.result).ok_or(OUTSIDE)?;
    let (output, guarantee) = function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let call = match (&function.body.statements[..], function.body.tail.as_deref()) {
        ([], Some(call)) | ([Stmt::Return(call)], None) => call,
        _ => return Err(OUTSIDE.into()),
    };
    let ExprKind::Call {
        callee: Callee::Function(id),
        args,
        ..
    } = &call.kind
    else {
        return Err(OUTSIDE.into());
    };
    let callee = program.functions.get(*id).ok_or(OUTSIDE)?;
    let (callee_output, post) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    if !readonly(function)
        || !readonly(callee)
        || function.representation_scope.is_none()
        || function.representation_scope != callee.representation_scope
        || !callees.contains(id)
        || function.provider_specialization.is_some()
        || callee.provider_specialization.is_some()
        || call.borrowed_argument.is_some()
        || call.erased_call.is_some()
        || call.ty != function.result
        || callee.result != function.result
    {
        return Err(OUTSIDE.into());
    }
    if args
        .iter()
        .any(|actual| !matches!(actual.kind, ExprKind::Local(slot) if slot < function.parameters))
    {
        return Err(OUTSIDE.into());
    }
    // This forwarding rule proves contract refinement for every typed
    // entry. A stronger caller premise is unnecessary.
    let mut checker = runtime_checker(program, function);
    let scope = Scope::default();
    let (mut receiver, views) = checker.runtime_call_inputs(&scope, callee, args)?;
    let contract = Source {
        lemma: callee,
        records: checker.source.records,
        models: checker.source.models,
        view_arguments: Some(&views),
        ranked_imports: None,
    };
    for premise in &callee.proof.requires {
        checker.require_forward(&scope, &contract.formula(premise, &receiver)?)?;
    }
    for (tag, shape) in variants.iter().enumerate() {
        let mut returned = scope.clone();
        let mut fields = ResultFields::new();
        for &(offset, ty) in shape {
            let width = unsigned(ty)?;
            let value = Value::Arbitrary(CALL_RESULT + offset - 1);
            returned.runtime_widths.insert(value.clone(), width);
            returned.remember(compare(
                Comparison::LessEqual,
                value.clone(),
                Value::Integer((1_i128 << width) - 1),
            ));
            fields.insert(offset, (ty, value));
        }
        receiver.returned = Some(RuntimeOutcome {
            slot: *callee_output,
            tag: tag as u64,
            fields: fields.clone(),
        });
        receiver.runtime_widths = returned.runtime_widths.clone();
        returned.remember(contract.formula(post, &receiver)?);
        returned.returned = Some(RuntimeOutcome {
            slot: *output,
            tag: tag as u64,
            fields,
        });
        let proposition = checker.source.formula(guarantee, &returned)?;
        checker.require_forward(&returned, &proposition)?;
    }
    Ok(checker.roots.into_values().collect())
}

type ResultFields = BTreeMap<usize, (Ty, Value)>;

#[derive(Clone)]
pub(super) struct RuntimeOutcome {
    pub(super) slot: usize,
    pub(super) tag: u64,
    pub(super) fields: ResultFields,
}

pub(super) fn runtime_local_projection(mut expr: &Expr) -> Option<(usize, usize)> {
    let mut projection = 0usize;
    while let ExprKind::Project { base, offset } = &expr.kind {
        projection = projection.checked_add(*offset)?;
        expr = base;
    }
    let ExprKind::Local(slot) = expr.kind else {
        return None;
    };
    Some((slot, projection))
}

fn runtime_plain_fields(program: &Program, ty: Ty) -> Option<&[Ty]> {
    let Ty::Aggregate { id, words: 1..=8 } = ty else {
        return None;
    };
    let fields = program.flat_scalar_records.get(&id)?;
    (fields.len() == ty.words()
        && fields
            .iter()
            .all(|&ty| ty == Ty::Bool || unsigned(ty).is_ok()))
    .then_some(fields)
}

fn runtime_enum_tags(program: &Program, ty: Ty) -> Option<usize> {
    let Ty::Aggregate { id, words: 1 } = ty else {
        return None;
    };
    let tags = *program.payload_free_enums.get(&id)?;
    (1..=8).contains(&tags).then_some(tags)
}

// A flat by-value record may split on exactly one leading payload-free enum.
fn runtime_tagged_record(program: &Program, ty: Ty) -> Option<(Ty, Vec<Vec<(usize, Ty)>>)> {
    let Ty::Aggregate { id, words: 2..=8 } = ty else {
        return None;
    };
    let fields = program.flat_scalar_records.get(&id)?;
    let tag_type = *fields.first()?;
    let tags = runtime_enum_tags(program, tag_type)?;
    if fields.len() != ty.words() || fields.iter().skip(1).any(|&field| unsigned(field).is_err()) {
        return None;
    }
    let payload: Vec<_> = fields.iter().copied().enumerate().skip(1).collect();
    Some((tag_type, vec![payload; tags]))
}

fn runtime_variants(program: &Program, ty: Ty) -> Option<&[Vec<(usize, Ty)>]> {
    let Ty::Aggregate { id, words: 2..=8 } = ty else {
        return None;
    };
    let variants = program.flat_scalar_variants.get(&id)?;
    (!variants.is_empty()
        && variants
            .iter()
            .flatten()
            .all(|&(offset, ty)| offset > 0 && unsigned(ty).is_ok()))
    .then_some(variants)
}

#[derive(Clone)]
pub(super) struct RecordObservation {
    view: View,
    point: Value,
    record: Ty,
}

impl RecordObservation {
    pub(super) fn field(&self, source: &Source<'_, '_>, offset: usize, ty: Ty) -> Check<Value> {
        Ok(Value::Read(
            Box::new(self.view.clone()),
            Box::new(self.point.clone()),
            Some(source.field(self.record, offset, ty)?),
            unsigned(ty)?,
        ))
    }
}

impl Checker<'_, '_> {
    fn runtime_return(
        &mut self,
        expression: &Expr,
        mut scope: Scope,
        proofs: &RuntimeProofs<'_>,
        slot: usize,
        guarantee: &Predicate,
    ) -> Check<()> {
        self.step()?;
        if let ExprKind::If {
            condition,
            then_body,
            else_body: Some(other),
        } = &expression.kind
        {
            for (truth, branch) in [(true, then_body), (false, other)] {
                for path in self.executable_paths(&scope, condition, truth)? {
                    for edge in self.runtime_statements(&branch.statements, path, proofs, None)? {
                        self.runtime_return(
                            branch.tail.as_deref().ok_or(OUTSIDE)?,
                            edge,
                            proofs,
                            slot,
                            guarantee,
                        )?;
                    }
                }
            }
            return Ok(());
        }

        let Records::Runtime(program) = self.source.records else {
            return Err(OUTSIDE.into());
        };
        if let ExprKind::MatchTag { value, arms } = &expression.kind {
            let ExprKind::Call {
                callee: Callee::Function(id),
                args,
                ..
            } = &value.kind
            else {
                return Err(OUTSIDE.into());
            };
            if value.borrowed_argument.is_some() || value.erased_call.is_some() {
                return Err(OUTSIDE.into());
            }
            let variants = runtime_variants(program, value.ty).ok_or(OUTSIDE)?;
            for (mut path, tag, fields) in
                self.runtime_tagged_paths(scope, proofs, *id, args, value.ty, variants, None)?
            {
                let arm = arms.iter().find(|arm| arm.tag == tag).ok_or(OUTSIDE)?;
                for &(local, offset) in &arm.bindings {
                    let target = *self.source.lemma.locals.get(local).ok_or(OUTSIDE)?;
                    if let Ok(width) = unsigned(target) {
                        let (ty, value) = fields.get(&offset).ok_or(OUTSIDE)?;
                        if target != *ty {
                            return Err(OUTSIDE.into());
                        }
                        path.locals.insert(local, value.clone());
                        path.runtime_widths.insert(value.clone(), width);
                    } else {
                        let Ty::Aggregate { id, .. } = target else {
                            return Err(OUTSIDE.into());
                        };
                        let types = program.flat_scalar_records.get(&id).ok_or(OUTSIDE)?;
                        for (member, ty) in types.iter().enumerate() {
                            let field = fields
                                .get(&(offset + member))
                                .filter(|(actual, _)| actual == ty)
                                .ok_or(OUTSIDE)?;
                            path.tagged_fields.insert((local, member), field.clone());
                        }
                    }
                }
                for edge in self.runtime_statements(&arm.body.statements, path, proofs, None)? {
                    self.runtime_return(
                        arm.body.tail.as_deref().ok_or(OUTSIDE)?,
                        edge,
                        proofs,
                        slot,
                        guarantee,
                    )?;
                }
            }
            return Ok(());
        }
        if expression.ty != self.source.lemma.result {
            return Err(OUTSIDE.into());
        }
        if let Some(variants) = runtime_variants(program, expression.ty) {
            if let ExprKind::Call {
                callee: Callee::Function(id),
                args,
                ..
            } = &expression.kind
            {
                if expression.borrowed_argument.is_some() || expression.erased_call.is_some() {
                    return Err(OUTSIDE.into());
                }
                for (mut path, tag, fields) in self.runtime_tagged_paths(
                    scope,
                    proofs,
                    *id,
                    args,
                    expression.ty,
                    variants,
                    None,
                )? {
                    path.returned = Some(RuntimeOutcome { slot, tag, fields });
                    let goal = self.source.formula(guarantee, &path)?;
                    self.require_forward(&path, &goal)?;
                }
                return Ok(());
            }
            let ExprKind::Pack {
                tag: Some(tag),
                fields,
            } = &expression.kind
            else {
                return Err(OUTSIDE.into());
            };
            let shape = variants
                .get(usize::try_from(*tag).map_err(|_| OUTSIDE)?)
                .ok_or(OUTSIDE)?;
            let mut cells = ResultFields::new();
            for (offset, value) in fields {
                self.runtime_result_cells(&scope, value, *offset, &mut cells)?;
            }
            if cells.len() != shape.len()
                || shape
                    .iter()
                    .any(|(offset, ty)| cells.get(offset).is_none_or(|(cell, _)| cell != ty))
            {
                return Err(OUTSIDE.into());
            }
            scope.returned = Some(RuntimeOutcome {
                slot,
                tag: *tag,
                fields: cells,
            });
        } else if let Some(shape) = runtime_plain_fields(program, expression.ty) {
            let ExprKind::Pack { tag: None, fields } = &expression.kind else {
                return Err(OUTSIDE.into());
            };
            let mut cells = ResultFields::new();
            for (offset, value) in fields {
                self.runtime_result_cells(&scope, value, *offset, &mut cells)?;
            }
            if cells.len() != shape.len()
                || shape
                    .iter()
                    .enumerate()
                    .any(|(offset, ty)| cells.get(&offset).is_none_or(|(cell, _)| cell != ty))
            {
                return Err(OUTSIDE.into());
            }
            scope.returned = Some(RuntimeOutcome {
                slot,
                tag: 0,
                fields: cells,
            });
        } else if expression.ty != Ty::Unit {
            let result = self.executable_value(&scope, expression)?;
            scope.locals.insert(slot, result);
        } else if !matches!(expression.kind, ExprKind::Unit) {
            return Err(OUTSIDE.into());
        }
        let conclusion = self.source.formula(guarantee, &scope)?;
        self.require_forward(&scope, &conclusion)
            .map_err(|error| format!("loop postcondition: {error}"))
    }

    // The exact reached path proves the callee's domain. Each resulting
    // nominal tag contributes only its selected contract postcondition.
    fn runtime_tagged_paths(
        &mut self,
        scope: Scope,
        proofs: &RuntimeProofs<'_>,
        id: usize,
        args: &[Expr],
        result_type: Ty,
        variants: &[Vec<(usize, Ty)>],
        record_tag: Option<Ty>,
    ) -> Check<Vec<(Scope, u64, ResultFields)>> {
        let Records::Runtime(program) = self.source.records else {
            return Err(OUTSIDE.into());
        };
        let callee = program.functions.get(id).ok_or(OUTSIDE)?;
        let (callee_output, post) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
        if !readonly(callee)
            || !proofs.callees.contains(&id)
            || callee.representation_scope != self.source.lemma.representation_scope
            || callee.provider_specialization.is_some()
            || callee.result != result_type
            || args.len() != callee.parameters
        {
            return Err(OUTSIDE.into());
        }
        let (mut actuals, views) = self.runtime_call_inputs(&scope, callee, args)?;
        let contract = Source {
            lemma: callee,
            records: self.source.records,
            models: self.source.models,
            view_arguments: Some(&views),
            ranked_imports: self.source.ranked_imports,
        };
        for premise in &callee.proof.requires {
            self.require_forward(&scope, &contract.formula(premise, &actuals)?)?;
        }
        let mut cases = Vec::new();
        for (tag, layout) in variants.iter().enumerate() {
            let mut result = scope.clone();
            let mut fields = ResultFields::new();
            self.runtime_count(&mut result, id);
            if let Some(ty) = record_tag {
                fields.insert(0, (ty, Value::Integer(tag as i128)));
            }
            for &(offset, ty) in layout {
                let width = unsigned(ty)?;
                let value = Value::Arbitrary(CALL_RESULT + result.next_call + offset - 1);
                result.runtime_widths.insert(value.clone(), width);
                result.remember(compare(
                    Comparison::LessEqual,
                    value.clone(),
                    Value::Integer((1_i128 << width) - 1),
                ));
                fields.insert(offset, (ty, value));
            }
            actuals.returned = Some(RuntimeOutcome {
                slot: *callee_output,
                tag: tag as u64,
                fields: fields.clone(),
            });
            actuals.runtime_widths = result.runtime_widths.clone();
            let contract_post = contract.formula(post, &actuals)?;
            if contract_post != super::Formula::Truth(false) {
                result.next_call += result_type.words();
                if record_tag.is_some() {
                    for path in self.when(&result, &contract_post, true)? {
                        cases.push((path, tag as u64, fields.clone()));
                    }
                } else {
                    result.remember(contract_post);
                    cases.push((result, tag as u64, fields));
                }
            }
        }
        Ok(cases)
    }

    fn runtime_result_cells(
        &mut self,
        scope: &Scope,
        expression: &Expr,
        offset: usize,
        cells: &mut ResultFields,
    ) -> Check<()> {
        self.step()?;
        if let ExprKind::Pack { tag: None, fields } = &expression.kind {
            for (member, value) in fields {
                self.runtime_result_cells(
                    scope,
                    value,
                    offset.checked_add(*member).ok_or(OUTSIDE)?,
                    cells,
                )?;
            }
        } else if let Ty::Aggregate { id, .. } = expression.ty {
            let Records::Runtime(program) = self.source.records else {
                return Err(OUTSIDE.into());
            };
            let (slot, projection) = runtime_local_projection(expression).ok_or(OUTSIDE)?;
            let types = program.flat_scalar_records.get(&id).ok_or(OUTSIDE)?;
            for (member, ty) in types.iter().enumerate() {
                let value = scope
                    .tagged_fields
                    .get(&(slot, projection.checked_add(member).ok_or(OUTSIDE)?))
                    .filter(|(field, _)| field == ty)
                    .ok_or(OUTSIDE)?;
                if cells.insert(offset + member, value.clone()).is_some() {
                    return Err(OUTSIDE.into());
                }
            }
        } else {
            if expression.ty != Ty::Bool {
                unsigned(expression.ty)?;
            }
            let value = self.executable_value(scope, expression)?;
            if cells.insert(offset, (expression.ty, value)).is_some() {
                return Err(OUTSIDE.into());
            }
        }
        Ok(())
    }

    pub(super) fn runtime_record(
        &mut self,
        scope: &Scope,
        value: &Expr,
    ) -> Check<RecordObservation> {
        let Records::Runtime(program) = self.source.records else {
            return Err(OUTSIDE.into());
        };
        let Ty::Aggregate { id, words } = value.ty else {
            return Err(OUTSIDE.into());
        };
        let fields = program.flat_scalar_records.get(&id).ok_or(OUTSIDE)?;
        if usize::from(words) != fields.len() || fields.iter().any(|ty| unsigned(*ty).is_err()) {
            return Err(OUTSIDE.into());
        }
        match &value.kind {
            ExprKind::Local(slot) => scope
                .observations
                .get(slot)
                .filter(|read| read.record == value.ty)
                .cloned()
                .ok_or(OUTSIDE.into()),
            ExprKind::Index { base, index, .. } => {
                let (view, point) = self.runtime_index(scope, base, index, value.ty)?;
                Ok(RecordObservation {
                    view,
                    point,
                    record: value.ty,
                })
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    pub(super) fn runtime_index(
        &mut self,
        scope: &Scope,
        base: &Expr,
        index: &Expr,
        selected: Ty,
    ) -> Check<(View, Value)> {
        let (ExprKind::Local(slot), Ty::Slice { element, mutable }) = (&base.kind, base.ty) else {
            return Err(OUTSIDE.into());
        };
        if self.source.argument(*slot)? != base.ty
            || mutable && scope.mutable_view != Some(*slot)
            || element.ty() != selected
            || index.ty != Ty::Unsigned(64)
        {
            return Err(OUTSIDE.into());
        }
        let view = self.source.view_at(*slot, scope, false)?;
        let point = self.executable_value(scope, index)?;
        let immutable = self.source.view_at(*slot, scope, true)?;
        self.interval(scope, &point, &Value::Length(Box::new(immutable)))?;
        Ok((view, point))
    }

    fn runtime_call(
        &mut self,
        proofs: &RuntimeProofs<'_>,
        scope: &mut Scope,
        call: &Expr,
    ) -> Check<Value> {
        let Records::Runtime(program) = self.source.records else {
            return Err(OUTSIDE.into());
        };
        let ExprKind::Call {
            callee: Callee::Function(id),
            args,
            ..
        } = &call.kind
        else {
            return Err(OUTSIDE.into());
        };
        let callee = program.functions.get(*id).ok_or(OUTSIDE)?;
        let (output, guarantee) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
        let local_scope = callee.representation_scope == self.source.lemma.representation_scope;
        let valid_scope = if local_scope {
            callee.representation_scope.is_some() && proofs.callees.contains(id)
        } else {
            proofs.published.admits_imported_call(callee)
        };
        if call.borrowed_argument.is_some()
            || call.erased_call.is_some()
            || !valid_scope
            || callee.provider_specialization.is_some()
            || callee.host_io
            || !callee.proof.writes.is_empty()
            || !callee.proof.no_trap
            || !callee.proof.terminates
            || callee.proof.stream_io
            || callee.proof.deterministic_bytes
            || callee.borrowed_result.is_some()
            || args.len() != callee.parameters
            || callee.result != call.ty
        {
            return Err(OUTSIDE.into());
        }

        let width = unsigned(callee.result)?;
        let (mut receiver, views) = self.runtime_call_inputs(scope, callee, args)?;
        let contract = Source {
            lemma: callee,
            records: self.source.records,
            models: self.source.models,
            view_arguments: Some(&views),
            ranked_imports: self.source.ranked_imports,
        };
        for requirement in &callee.proof.requires {
            let premise = contract.formula(requirement, &receiver)?;
            self.require_forward(scope, &premise)?;
        }

        self.runtime_count(scope, *id);
        let result = Value::Arbitrary(CALL_RESULT + scope.next_call);
        scope.next_call += 1;
        scope.runtime_widths.insert(result.clone(), width);
        scope.remember(compare(
            Comparison::LessEqual,
            result.clone(),
            Value::Integer((1_i128 << width) - 1),
        ));
        receiver.locals.insert(*output, result.clone());
        scope.remember(contract.formula(guarantee, &receiver)?);
        Ok(result)
    }

    fn runtime_count(&self, scope: &mut Scope, id: usize) {
        if self
            .source
            .lemma
            .proof
            .counted_callee
            .is_some_and(|count| count.target == id)
            && let Some(prior) = scope.call_count.take()
        {
            scope.call_count = Some(Value::Add(Box::new(prior), Box::new(Value::Integer(1))));
        }
    }

    fn runtime_call_inputs(
        &mut self,
        scope: &Scope,
        callee: &Function,
        args: &[Expr],
    ) -> Check<(Scope, Vec<Option<usize>>)> {
        if args.len() != callee.parameters {
            return Err(OUTSIDE.into());
        }
        let mut receiver = Scope::default();
        let mut views = vec![None; args.len()];
        for (formal, argument) in args.iter().enumerate() {
            if callee.locals[formal] != argument.ty {
                return Err(OUTSIDE.into());
            }
            if matches!(argument.ty, Ty::Slice { mutable: false, .. }) {
                let ExprKind::Local(slot) = argument.kind else {
                    return Err(OUTSIDE.into());
                };
                if self.source.argument(slot)? != argument.ty {
                    return Err(OUTSIDE.into());
                }
                let View::Argument(origin) = self.source.view(slot)? else {
                    return Err(OUTSIDE.into());
                };
                views[formal] = Some(origin);
            } else if let Records::Runtime(program) = self.source.records
                && let Some(shape) = runtime_plain_fields(program, argument.ty)
            {
                let mut fields = ResultFields::new();
                self.runtime_result_cells(scope, argument, 0, &mut fields)?;
                if fields.len() != shape.len()
                    || shape
                        .iter()
                        .enumerate()
                        .any(|(offset, ty)| fields.get(&offset).is_none_or(|(cell, _)| ty != cell))
                {
                    return Err(OUTSIDE.into());
                }
                for (offset, field) in fields {
                    receiver.tagged_fields.insert((formal, offset), field);
                }
            } else {
                unsigned(argument.ty)?;
                receiver
                    .locals
                    .insert(formal, self.executable_value(scope, argument)?);
            }
        }
        Ok((receiver, views))
    }

    fn runtime_scalar(
        &mut self,
        mut path: Scope,
        expr: &Expr,
        proofs: &RuntimeProofs<'_>,
    ) -> Check<Vec<(Scope, Value)>> {
        self.step()?;
        match &expr.kind {
            ExprKind::If {
                condition,
                then_body,
                else_body: Some(other),
            } => {
                let mut values = Vec::new();
                for (truth, branch) in [(true, then_body), (false, other)] {
                    for path in self.executable_paths(&path, condition, truth)? {
                        for edge in
                            self.runtime_statements(&branch.statements, path, proofs, None)?
                        {
                            let tail = branch.tail.as_deref().ok_or(OUTSIDE)?;
                            if tail.ty != expr.ty {
                                return Err(OUTSIDE.into());
                            }
                            values.extend(self.runtime_scalar(edge, tail, proofs)?);
                        }
                    }
                }
                Ok(values)
            }
            ExprKind::Call { .. } => {
                let value = self
                    .runtime_call(proofs, &mut path, expr)
                    .map_err(|e| format!("runtime call: {e}"))?;
                Ok(vec![(path, value)])
            }
            _ => {
                let exposed = self.expose(&path)?;
                let value = self.executable_value(&exposed, expr)?;
                Ok(vec![(path, value)])
            }
        }
    }

    fn runtime_statements(
        &mut self,
        statements: &[Stmt],
        scope: Scope,
        proofs: &RuntimeProofs<'_>,
        mut induction: Option<&mut usize>,
    ) -> Check<Vec<Scope>> {
        let mut paths = vec![scope];
        for statement in statements {
            let mut next = Vec::new();
            for mut path in paths {
                self.step()?;
                match statement {
                    Stmt::Set(slot, expression)
                        if path.mutable_view.is_some()
                            && matches!(expression.kind, ExprKind::If { .. }) =>
                    {
                        let ExprKind::If {
                            condition,
                            then_body,
                            else_body: Some(alternative),
                        } = &expression.kind
                        else {
                            return Err(OUTSIDE.into());
                        };
                        if *slot < self.source.lemma.parameters {
                            return Err(OUTSIDE.into());
                        }
                        for (when, branch) in [(true, then_body), (false, alternative)] {
                            if !branch.statements.is_empty() {
                                return Err(OUTSIDE.into());
                            }
                            let tail = branch.tail.as_deref().ok_or(OUTSIDE)?;
                            for mut outcome in self.executable_paths(&path, condition, when)? {
                                self.expose_guards(&mut outcome)?;
                                let value = self.executable_value(&outcome, tail)?;
                                outcome.locals.insert(*slot, value.clone());
                                outcome.runtime_widths.insert(value, unsigned(tail.ty)?);
                                next.push(outcome);
                            }
                        }
                    }
                    Stmt::Store { base, index, value }
                        if path.mutable_view.is_some() && path.word_write.is_none() =>
                    {
                        let ExprKind::Local(slot) = base.kind else {
                            return Err(OUTSIDE.into());
                        };
                        if path.mutable_view != Some(slot) || value.ty != Ty::Unsigned(64) {
                            return Err(OUTSIDE.into());
                        }
                        let (_, index) = self.runtime_index(&path, base, index, value.ty)?;
                        let value = self.executable_value(&path, value)?;
                        path.word_write = Some((index, value));
                        next.push(path);
                    }
                    Stmt::Set(slot, expression)
                        if *slot >= self.source.lemma.parameters
                            && let ExprKind::Call {
                                callee: Callee::Function(target),
                                args,
                                ..
                            } = &expression.kind
                            && let Records::Runtime(program) = self.source.records
                            && let Some((tag, variants)) =
                                runtime_tagged_record(program, expression.ty) =>
                    {
                        if expression.borrowed_argument.is_some()
                            || expression.erased_call.is_some()
                            || self.source.lemma.mutable_locals.contains(slot)
                            || path.tagged_fields.contains_key(&(*slot, 0))
                        {
                            return Err(OUTSIDE.into());
                        }
                        for (mut outcome, _, fields) in self.runtime_tagged_paths(
                            path,
                            proofs,
                            *target,
                            args,
                            expression.ty,
                            &variants,
                            Some(tag),
                        )? {
                            for (offset, field) in fields {
                                outcome.tagged_fields.insert((*slot, offset), field);
                            }
                            next.push(outcome);
                        }
                    }
                    Stmt::Set(slot, expression) if *slot >= self.source.lemma.parameters => {
                        let exposed = self.expose(&path)?;
                        if matches!(expression.ty, Ty::Aggregate { .. }) {
                            if self.source.lemma.mutable_locals.contains(slot)
                                || path.observations.contains_key(slot)
                            {
                                return Err(OUTSIDE.into());
                            }
                            let read = self.runtime_record(&exposed, expression)?;
                            path.observations.insert(*slot, read);
                            next.push(path);
                        } else {
                            for (mut path, value) in
                                self.runtime_scalar(path, expression, proofs)?
                            {
                                if let Ok(width) = unsigned(expression.ty) {
                                    path.runtime_widths.insert(value.clone(), width);
                                }
                                path.locals.insert(*slot, value);
                                next.push(path);
                            }
                        }
                    }
                    Stmt::Eval(expression) => {
                        next.extend(
                            self.runtime_branch(expression, path, proofs)
                                .map_err(|e| format!("runtime branch: {e}"))?,
                        );
                    }
                    Stmt::Return(expression) => {
                        let (slot, guarantee) =
                            self.source.lemma.proof.ensures.as_ref().ok_or(OUTSIDE)?;
                        let guarantee = proofs.ranked_fragment.unwrap_or(guarantee);
                        self.runtime_return(expression, path, proofs, *slot, guarantee)?;
                    }
                    Stmt::Assert(Predicate::Quantified(claim))
                        if matches!(claim.action, QuantifiedAction::Unfold) =>
                    {
                        let formula = self
                            .source
                            .quantified(&claim.formula, &path, 0)
                            .map_err(|err| format!("capture unfold: {err}"))?;
                        next.extend(
                            self.unfold_ranked(&path, formula)
                                .map_err(|err| format!("unfold: {err}"))?,
                        );
                    }
                    Stmt::Assert(assertion) => {
                        self.assert(&mut path, assertion)
                            .map_err(|e| format!("loop assertion: {e}"))?;
                        next.push(path);
                    }
                    Stmt::ApplyLemma {
                        theorem,
                        requirements,
                        guarantee,
                        recursive_rank: None,
                    } if proofs.published.admits_lemma_reference(theorem) => {
                        for requirement in requirements {
                            let requirement = self
                                .source
                                .formula(requirement, &path)
                                .map_err(|e| format!("lemma argument or premise: {e}"))?;
                            self.require_forward(&path, &requirement)
                                .map_err(|e| format!("lemma premise: {e}"))?;
                        }
                        let conclusion = self.source.formula(guarantee, &path)?;
                        path.remember(conclusion);
                        next.push(path);
                    }
                    Stmt::While {
                        condition,
                        body,
                        proof,
                    } => {
                        let Some(id) = induction.as_deref_mut() else {
                            return Err(OUTSIDE.into());
                        };
                        next.extend(self.runtime_loop(condition, body, proof, path, proofs, id)?);
                    }
                    Stmt::ScopeCheck(ScopeCheck::EndLoans) => next.push(path),
                    _ => return Err(format!("runtime statement: {statement:?}")),
                }
            }
            if next.len() > 128 {
                return Err(OUTSIDE.into());
            }
            paths = next;
        }
        Ok(paths)
    }

    fn runtime_branch(
        &mut self,
        expression: &Expr,
        scope: Scope,
        proofs: &RuntimeProofs<'_>,
    ) -> Check<Vec<Scope>> {
        if let ExprKind::MatchTag { value, arms } = &expression.kind
            && let ExprKind::Project { base, offset: 0 } = &value.kind
            && let ExprKind::Local(slot) = base.kind
            && let Some((ty, Value::Integer(tag))) = scope.tagged_fields.get(&(slot, 0))
        {
            if *ty != value.ty || expression.ty != Ty::Unit {
                return Err(OUTSIDE.into());
            }
            let arm = arms
                .iter()
                .find(|arm| i128::from(arm.tag) == *tag)
                .ok_or(OUTSIDE)?;
            if !arm.bindings.is_empty() {
                return Err(OUTSIDE.into());
            }
            return self.runtime_unit_block(&arm.body, scope, proofs);
        }
        let ExprKind::If {
            condition,
            then_body,
            else_body,
        } = &expression.kind
        else {
            return Err(OUTSIDE.into());
        };
        let mut ended = Vec::new();
        for (truth, block) in [(true, Some(then_body)), (false, else_body.as_ref())] {
            for path in self.executable_paths(&scope, condition, truth)? {
                if let Some(block) = block {
                    ended.extend(self.runtime_unit_block(block, path, proofs)?);
                } else {
                    ended.push(path);
                }
            }
        }
        Ok(ended)
    }

    fn runtime_unit_block(
        &mut self,
        block: &Block,
        scope: Scope,
        proofs: &RuntimeProofs<'_>,
    ) -> Check<Vec<Scope>> {
        let paths = self.runtime_statements(&block.statements, scope, proofs, None)?;
        match block.tail.as_deref() {
            None => Ok(paths),
            Some(value) if matches!(value.kind, ExprKind::Unit) => Ok(paths),
            Some(branch) => {
                let mut exits = Vec::new();
                for path in paths {
                    exits.extend(self.runtime_branch(branch, path, proofs)?);
                }
                Ok(exits)
            }
        }
    }

    fn runtime_loop(
        &mut self,
        condition: &Expr,
        body: &Block,
        proof: &LoopProof,
        mut head: Scope,
        proofs: &RuntimeProofs<'_>,
        id: &mut usize,
    ) -> Check<Vec<Scope>> {
        let plain_guard = matches!(
            condition.kind,
            ExprKind::Binary {
                op: Binary::Equal
                    | Binary::NotEqual
                    | Binary::Less
                    | Binary::LessEqual
                    | Binary::Greater
                    | Binary::GreaterEqual,
                ..
            } | ExprKind::Number(_)
        );
        if !plain_guard || !body::valid_guard(condition) {
            return Err(OUTSIDE.into());
        }
        let rank = proof.decreases.as_ref().ok_or(OUTSIDE)?;
        let mut assigned = BTreeSet::new();
        runtime_assignments(body, &mut assigned);
        assigned.retain(|slot| head.locals.contains_key(slot));
        let invariants = proof
            .invariants
            .iter()
            .filter(|predicate| {
                proofs.ranked_fragment.is_none()
                    || predicate.contains_ranked_call()
                    || !matches!(predicate, Predicate::Conditional { .. })
            })
            .collect::<Vec<_>>();
        self.runtime_invariants(&head, &invariants)
            .map_err(|e| format!("loop invariant at entry: {e}"))?;
        for slot in assigned {
            if !self.source.lemma.mutable_locals.contains(&slot) {
                return Err(OUTSIDE.into());
            }
            let width = unsigned(self.source.lemma.locals[slot])?;
            let value = Value::Arbitrary(*id);
            *id += 1;
            head.locals.insert(slot, value.clone());
            head.runtime_widths.insert(value.clone(), width);
            if self.source.ranked_imports.is_some() {
                head.remember(compare(
                    Comparison::LessEqual,
                    Value::Integer(0),
                    value.clone(),
                ));
            }
            head.remember(compare(
                Comparison::LessEqual,
                value,
                Value::Integer((1_i128 << width) - 1),
            ));
        }
        if head.call_count.is_some() {
            let count = Value::Arbitrary(*id);
            *id += 1;
            head.remember(compare(
                Comparison::LessEqual,
                Value::Integer(0),
                count.clone(),
            ));
            head.call_count = Some(count);
        }
        for invariant in &invariants {
            head.remember(self.source.formula(invariant, &head)?);
        }
        for entered in self.executable_paths(&head, condition, true)? {
            let before = self.source.value(rank, &entered)?;
            self.require_forward(
                &entered,
                &compare(Comparison::LessEqual, Value::Integer(0), before.clone()),
            )?;
            for edge in self.runtime_unit_block(body, entered, proofs)? {
                self.runtime_invariants(&edge, &invariants)
                    .map_err(|e| format!("loop invariant on back edge: {e}"))?;
                let after = self.source.value(rank, &edge)?;
                self.require_forward(&edge, &compare(Comparison::Less, after, before.clone()))?;
            }
        }
        self.executable_paths(&head, condition, false)
    }

    fn runtime_invariants(&mut self, scope: &Scope, invariants: &[&Predicate]) -> Check<()> {
        for invariant in invariants {
            let available = self.source.formula(invariant, scope)?;
            self.require_forward(scope, &available)?;
        }
        Ok(())
    }
}

fn runtime_assignments(block: &Block, assigned: &mut BTreeSet<usize>) {
    fn branch(expression: &Expr, assigned: &mut BTreeSet<usize>) {
        match &expression.kind {
            ExprKind::If {
                then_body,
                else_body,
                ..
            } => {
                runtime_assignments(then_body, assigned);
                if let Some(block) = else_body {
                    runtime_assignments(block, assigned);
                }
            }
            ExprKind::MatchTag { arms, .. } => {
                for arm in arms {
                    runtime_assignments(&arm.body, assigned);
                }
            }
            _ => {}
        }
    }
    for statement in &block.statements {
        match statement {
            Stmt::Set(slot, _) => {
                assigned.insert(*slot);
            }
            Stmt::Eval(value) => branch(value, assigned),
            _ => {}
        }
    }
    if let Some(value) = &block.tail {
        branch(value, assigned);
    }
}

// Copyright Bret Taylor

//! Exact quantified premises over versioned typed sequence views.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Slice, Value, evaluate_term, record_goal,
    record_root, slot_value, tick, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{
        Comparison, QuantifiedAction, QuantifiedBody, QuantifiedClaim, QuantifiedPlace,
        QuantifiedScope, QuantifiedSequence, QuantifiedTerm, ResolvedSequence, Term,
    },
};
use std::{collections::BTreeMap, rc::Rc};

const LIMIT: usize = 16;

#[derive(Clone)]
pub(super) struct View {
    origin: usize,
    generation: usize,
    offset: Linear,
    length: Linear,
    element: Ty,
    backing: Slice,
}

impl PartialEq for View {
    fn eq(&self, other: &Self) -> bool {
        self.origin == other.origin
            && self.generation == other.generation
            && self.offset == other.offset
            && self.length == other.length
            && self.element == other.element
    }
}

impl Eq for View {}

type Formula = QuantifiedBody<Linear, View>;
type Operand = QuantifiedTerm<Linear, View>;
type ModelRead = (View, Ty, Option<(Ty, usize)>);

pub(super) type Fact = Rc<Formula>;

struct Scope<'a> {
    path: &'a mut Path,
    entry: &'a [Value],
    old: bool,
    readonly: bool,
    readonly_bytes: bool,
    borrowed_product: bool,
    openings: &'a [Linear],
    remaining: &'a mut usize,
    roots: &'a mut BTreeMap<Key, Judgment>,
}

impl QuantifiedScope for Scope<'_> {
    type View = View;
    type Error = String;

    fn charge(&mut self) -> Check<()> {
        tick(self.remaining)
    }

    fn index(&mut self, index: usize) -> Check<Operand> {
        Ok(match self.openings.get(index) {
            Some(value) => Operand::Free(value.clone()),
            None => Operand::Bound(index - self.openings.len()),
        })
    }

    fn free(&mut self, term: &Term) -> Check<Linear> {
        if term.contains_index() || term.is_lex_rank() {
            return Err(OUTSIDE.into());
        }
        evaluate_term(
            term,
            self.path,
            self.entry,
            self.old,
            self.remaining,
            self.roots,
        )
    }

    fn sequence_length(&mut self, sequence: QuantifiedSequence<Linear, View>) -> Operand {
        if (self.path.word_frame.is_some()
            || self.readonly_bytes
            || self.borrowed_product
            || self.path.owner_product
            || self.path.scoped_owner)
            && let QuantifiedSequence::View { place, .. } = &sequence
        {
            return Operand::Free(place.length.clone());
        }
        Operand::SequenceLength(Box::new(sequence))
    }

    fn resolved_term(&mut self, term: Operand) -> Check<Operand> {
        if (self.path.word_frame.is_some()
            || self.readonly_bytes
            || self.path.owner_product
            || matches!(&term, Operand::WordArgument { .. }))
            && let Some(value) = known_scalar(&term, &self.path.facts)?
        {
            return Ok(Operand::Free(value));
        }
        if self.path.word_frame.is_some()
            && let Operand::Read {
                sequence,
                index,
                ty,
                projection: Some((record, field)),
            } = &term
            && let Operand::Free(index) = index.as_ref()
            && sequence.generation == 0
            && !sequence.backing.mutable
            && sequence.element == *record
            && sequence
                .backing
                .record_fields
                .as_ref()
                .and_then(|fields| fields.field(*field))
                .map(|cell| cell.ty)
                == Some(*ty)
            && super::known_inequality(&self.path.facts, index)
            && super::known_inequality(
                &self.path.facts,
                &sequence
                    .length
                    .clone()
                    .sub(index.clone())?
                    .sub(Linear::constant(1))?,
            )
        {
            let absolute = sequence.offset.clone().add(index.clone())?;
            if let Some(value) = self
                .path
                .record_reads
                .get(&(sequence.origin, 0, absolute))
                .and_then(|fields| fields.get(*field))
                .and_then(Option::as_ref)
            {
                return Ok(Operand::Free(value.clone()));
            }
        }
        if self.path.owner_product
            && !self.old
            && let Operand::Read {
                sequence,
                index,
                ty,
                projection: Some((record, field)),
            } = &term
            && let Operand::Free(index) = index.as_ref()
            && sequence.element == *record
            && sequence
                .backing
                .record_fields
                .as_ref()
                .and_then(|fields| fields.field(*field))
                .map(|cell| cell.ty)
                == Some(*ty)
            && self.path.frame_writes.as_ref().is_some_and(|writes| {
                sequence.generation
                    == writes
                        .iter()
                        .filter(|write| write.origin == sequence.origin)
                        .count()
            })
            && super::known_inequality(&self.path.facts, index)
            && super::known_inequality(
                &self.path.facts,
                &sequence
                    .length
                    .clone()
                    .sub(index.clone())?
                    .sub(Linear::constant(1))?,
            )
        {
            let point = sequence.offset.clone().add(index.clone())?;
            let version = self
                .path
                .record_owner_epochs
                .get(&sequence.origin)
                .copied()
                .unwrap_or(0);
            if let Ok(Some(value)) =
                super::record_writes::forward(self.path, sequence.origin, &point, *field, version)
            {
                return Ok(Operand::Free(value));
            }
        }
        Ok(term)
    }

    fn view(&mut self, place: QuantifiedPlace) -> Check<ResolvedSequence<View>> {
        let old = self.old || place.old;
        let bound = slot_value(place.local, self.path, self.entry, old)?;
        let view = match bound {
            Value::Slice(view) if place.field.is_none() => view,
            other => other.storage_view(place.field)?,
        };
        if view.element != place.element.ty() || view.origin >= super::LITERAL_ORIGIN {
            return Err(OUTSIDE.into());
        }
        if self.readonly
            && (view.mutable
                || !self.borrowed_product
                    && !matches!(view.element, Ty::Unsigned(8 | 16 | 32 | 64))
                || !self.path.immutable_slices.contains(&view.origin))
        {
            return Err(OUTSIDE.into());
        }
        Ok(ResolvedSequence::View(View {
            generation: if self.readonly || old && self.path.source_frames {
                0
            } else {
                let writes = if old {
                    &self.path.call_entry_writes
                } else {
                    &self.path.frame_writes
                };
                writes
                    .as_ref()
                    .ok_or(OUTSIDE)?
                    .iter()
                    .filter(|write| write.origin == view.origin)
                    .count()
            },
            origin: view.origin,
            offset: view.offset.clone(),
            length: view.length.clone(),
            element: view.element,
            backing: view,
        }))
    }
}

pub(super) fn holds(
    path: &mut Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    old: bool,
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    let readonly = !path.owner_product && path.word_frame.is_none();
    let readonly_bytes = readonly && readonly_byte_scope(path, entry);
    if readonly_bytes
        && !matches!(
            claim.formula,
            QuantifiedBody::Quantify {
                existential: false,
                ..
            }
        )
    {
        return Ok(false);
    }
    let borrowed_product = readonly
        && entry
            .iter()
            .any(|value| matches!(value, Value::BorrowedStorageProduct(_)));
    if path.allocations.is_some() && path.word_frame.is_none() && !path.scoped_owner
        || readonly
            && !borrowed_product
            && !readonly_bytes
            && (!guarded_word_statement(claim)
                || !super::scalar_prefix::readonly_word_scope(path, entry))
        || path.word_frame.is_some()
            && !source_bounded(&claim.formula)
            && super::scalar_prefix::has_scalar_coordinates(path, entry, claim)
    {
        return Ok(false);
    }
    let formula = match (Scope {
        path,
        entry,
        old,
        readonly,
        readonly_bytes,
        borrowed_product,
        openings: &[],
        remaining,
        roots,
    })
    .formula(&claim.formula)
    {
        Ok(formula) => formula,
        Err(message) if message == OUTSIDE => return Ok(false),
        Err(message) => return Err(message),
    };
    if path.model_facts.iter().any(|prior| {
        prior.as_ref() == &formula
            || readonly_bytes
                && crate::proof::congruent_formula(prior, &formula, &|left, right| {
                    windows::direct_equality(path, left, right).unwrap_or(false)
                })
    }) {
        return Ok(true);
    }
    if require {
        let empty = readonly_bytes
            && matches!(&formula, Formula::Quantify { existential: false, extent: Operand::Free(extent), .. }
                if windows::direct_equality(path, extent, &Linear::constant(0))?);
        if !empty
            && !((borrowed_product || path.scoped_owner) && retained_record_prefix(path, &formula)?)
            && !pointwise_frame(path, &formula, roots)?
        {
            return Ok(false);
        }
        if !bounded_formula(&formula) && path.word_frame.is_none() {
            return Ok(true);
        }
    }
    if path.model_facts.len() >= LIMIT {
        return Err("portable quantified fact budget exceeded".into());
    }
    if path.word_frame.is_some() {
        retain_numeric_facts(&formula, &mut path.facts)?;
    }
    path.model_facts.push(Rc::new(formula));
    Ok(true)
}

pub(super) fn scoped_action(
    mut path: Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    match &claim.action {
        QuantifiedAction::Generalize { slot, hints } => {
            let QuantifiedBody::Quantify {
                existential: false,
                extent,
                body,
            } = &claim.formula
            else {
                return Err(OUTSIDE.into());
            };
            let mut sample = path.clone();
            let extent = scoped_extent(&mut sample, entry, extent, &[], remaining, roots)?;
            record_goal(roots, &sample.facts, extent.clone())?;
            record_goal(
                roots,
                &sample.facts,
                Linear::constant(i128::from(u64::MAX) + 1).sub(extent.clone())?,
            )?;
            let point = sample.fresh(Ty::Unsigned(64))?;
            if let Some(sample) =
                sample.fact(extent.sub(point.clone())?.sub(Linear::constant(1))?)?
            {
                let samples =
                    if let Some(written) = super::record_writes::single_point(&sample).cloned() {
                        super::compare(sample, point.clone(), written.clone(), Comparison::Equal)?
                            .into_iter()
                            .map(|(part, equal)| {
                                (
                                    part,
                                    if equal {
                                        written.clone()
                                    } else {
                                        point.clone()
                                    },
                                )
                            })
                            .collect()
                    } else {
                        vec![(sample, point)]
                    };
                for (mut part, point) in samples {
                    if part.proof_binders.insert(*slot, point.clone()).is_some() {
                        return Err(OUTSIDE.into());
                    }
                    for mut branch in
                        super::retain_true(hints, part, entry, false, true, remaining, roots)?
                    {
                        let opened = scoped_scope(
                            &mut branch,
                            entry,
                            std::slice::from_ref(&point),
                            remaining,
                            roots,
                        )
                        .formula(body)?;
                        if !pointwise_frame(&mut branch, &opened, roots)? {
                            let obligation = if bounded_formula(&opened) {
                                "nested quantified body"
                            } else {
                                "body at the selected index"
                            };
                            return Err(format!(
                                "scoped proof hints do not establish the {obligation}"
                            ));
                        }
                    }
                }
            }
        }
        QuantifiedAction::Instantiate(witnesses) => {
            let premise = QuantifiedClaim {
                formula: claim.formula.clone(),
                action: QuantifiedAction::Claim,
            };
            if !holds(&mut path, entry, &premise, false, true, remaining, roots)? {
                return Err("scoped instantiation requires the declared quantified premise".into());
            }
            let mut body = &claim.formula;
            let mut points = Vec::new();
            for witness in witnesses {
                let QuantifiedBody::Quantify {
                    existential: false,
                    extent,
                    body: inner,
                } = body
                else {
                    return Err(OUTSIDE.into());
                };
                let extent = scoped_extent(&mut path, entry, extent, &points, remaining, roots)?;
                let point = evaluate_term(witness, &mut path, entry, false, remaining, roots)?;
                check_witness(&path, roots, &extent, &point)?;
                points.push(point);
                body = inner;
            }
            let opened = scoped_scope(&mut path, entry, &points, remaining, roots).formula(body)?;
            return Ok(evaluate_instance(path, &opened, roots)?
                .into_iter()
                .filter(|(_, holds)| *holds)
                .collect());
        }
        QuantifiedAction::Witness(witness) => {
            let QuantifiedBody::Quantify {
                existential: true,
                extent,
                body,
            } = &claim.formula
            else {
                return Err(OUTSIDE.into());
            };
            let extent = scoped_extent(&mut path, entry, extent, &[], remaining, roots)?;
            let point = evaluate_term(witness, &mut path, entry, false, remaining, roots)?;
            check_witness(&path, roots, &extent, &point)?;
            let opened =
                scoped_scope(&mut path, entry, &[point], remaining, roots).formula(body)?;
            if !pointwise_frame(&mut path, &opened, roots)? {
                return Err(OUTSIDE.into());
            }
        }
        _ => return Err(OUTSIDE.into()),
    }
    let checked = QuantifiedClaim {
        formula: claim.formula.clone(),
        action: QuantifiedAction::Claim,
    };
    if !holds(&mut path, entry, &checked, false, false, remaining, roots)? {
        return Err(OUTSIDE.into());
    }
    Ok(vec![(path, true)])
}

pub(super) fn scoped_comparison(
    mut path: Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let resolved = scoped_scope(&mut path, entry, &[], remaining, roots).formula(&claim.formula)?;
    compare_at(path, &resolved, roots)
}

pub(super) fn readonly_byte_statement(
    mut path: Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let formula = scoped_scope(&mut path, entry, &[], remaining, roots).formula(&claim.formula)?;
    evaluate_instance(path, &formula, roots)
}

fn compare_at(
    path: Path,
    formula: &Formula,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let Formula::Compare(op, left, right) = formula else {
        return Err(OUTSIDE.into());
    };
    let mut observation = FrameProof::new(path);
    let left = observation.affine(left)?.ok_or(OUTSIDE)?;
    let right = observation.affine(right)?.ok_or(OUTSIDE)?;
    super::compare(observation.finish(roots)?, left, right, *op)
}

fn evaluate_instance(
    path: Path,
    formula: &Formula,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let mut outcomes = Vec::new();
    match formula {
        Formula::Truth(truth) => outcomes.push((path, *truth)),
        Formula::Compare(..) => return compare_at(path, formula, roots),
        Formula::And(left, right) | Formula::Or(left, right) => {
            let continuing = matches!(formula, Formula::And(..));
            for (path, holds) in evaluate_instance(path, left, roots)? {
                if holds == continuing {
                    outcomes.extend(evaluate_instance(path, right, roots)?);
                } else {
                    outcomes.push((path, holds));
                }
            }
        }
        Formula::If(guard, yes, no) => {
            for (path, holds) in evaluate_instance(path, guard, roots)? {
                outcomes.extend(evaluate_instance(
                    path,
                    if holds { yes } else { no },
                    roots,
                )?);
            }
        }
        Formula::Quantify { .. } => return Err(OUTSIDE.into()),
    }
    super::limit(outcomes)
}

fn scoped_scope<'a>(
    path: &'a mut Path,
    entry: &'a [Value],
    openings: &'a [Linear],
    remaining: &'a mut usize,
    roots: &'a mut BTreeMap<Key, Judgment>,
) -> Scope<'a> {
    let readonly_bytes = readonly_byte_scope(path, entry);
    Scope {
        path,
        entry,
        old: false,
        readonly: readonly_bytes,
        readonly_bytes,
        borrowed_product: false,
        openings,
        remaining,
        roots,
    }
}

fn scoped_extent(
    path: &mut Path,
    entry: &[Value],
    extent: &QuantifiedTerm<Term, QuantifiedPlace>,
    openings: &[Linear],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    let extent = scoped_scope(path, entry, openings, remaining, roots).term(extent)?;
    let mut observation = FrameProof::new(path.clone());
    let value = observation.affine(&extent)?.ok_or(OUTSIDE)?;
    *path = observation.finish(roots)?;
    Ok(value)
}

fn check_witness(
    path: &Path,
    roots: &mut BTreeMap<Key, Judgment>,
    extent: &Linear,
    point: &Linear,
) -> Check<()> {
    record_goal(roots, &path.facts, point.clone())?;
    record_goal(
        roots,
        &path.facts,
        extent
            .clone()
            .sub(point.clone())?
            .sub(Linear::constant(1))?,
    )
}

fn retained_record_prefix(path: &Path, formula: &Formula) -> Check<bool> {
    let Formula::Quantify {
        existential: false,
        extent: Operand::Free(extent),
        body,
    } = formula
    else {
        return Ok(false);
    };
    let Formula::Compare(
        comparison,
        Operand::Read {
            sequence,
            index,
            ty,
            projection: Some((record, field)),
        },
        Operand::Free(right),
    ) = body.as_ref()
    else {
        return Ok(false);
    };
    if index.as_ref() != &Operand::Bound(0)
        || sequence.generation != 0
        || sequence.element != *record
        || sequence
            .backing
            .record_fields
            .as_ref()
            .and_then(|fields| fields.field(*field))
            .map(|cell| cell.ty)
            != Some(*ty)
    {
        return Ok(false);
    }
    super::prefixes::retained_record_bound(
        path,
        &sequence.backing,
        *field,
        *comparison,
        extent,
        right,
    )
}

// A checked model can expose unconditional affine consequences without
// interpreting its reads or quantifiers as scalar premises.
fn retain_numeric_facts(formula: &Formula, facts: &mut Vec<Linear>) -> Check<()> {
    match formula {
        Formula::And(left, right) => {
            retain_numeric_facts(left, facts)?;
            retain_numeric_facts(right, facts)?;
        }
        Formula::If(guard, yes, no) if matches!(no.as_ref(), Formula::Truth(false)) => {
            retain_numeric_facts(guard, facts)?;
            retain_numeric_facts(yes, facts)?;
        }
        Formula::Compare(op, left, right) => {
            let (Some(left), Some(right)) =
                (known_scalar(left, facts)?, known_scalar(right, facts)?)
            else {
                return Ok(());
            };
            let (positive, negative, strict) = match op {
                Comparison::Equal | Comparison::Greater | Comparison::GreaterEqual => {
                    (left, right, *op == Comparison::Greater)
                }
                Comparison::Less | Comparison::LessEqual => (right, left, *op == Comparison::Less),
                Comparison::NotEqual => return Ok(()),
            };
            let difference = positive.sub(negative)?;
            let row = if strict {
                difference.clone().sub(Linear::constant(1))?
            } else {
                difference.clone()
            };
            if !row.terms.is_empty() && !facts.contains(&row) {
                facts.push(row);
            }
            if *op == Comparison::Equal {
                let row = difference.scale(-1)?;
                if !row.terms.is_empty() && !facts.contains(&row) {
                    facts.push(row);
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn known_scalar(term: &Operand, facts: &[Linear]) -> Check<Option<Linear>> {
    Ok(match term {
        Operand::Free(value) => Some(value.clone()),
        Operand::Add(left, right) | Operand::Subtract(left, right) => {
            if let (Operand::Free(left), Operand::Free(right)) = (left.as_ref(), right.as_ref()) {
                Some(if matches!(term, Operand::Add(..)) {
                    left.clone().add(right.clone())?
                } else {
                    left.clone().sub(right.clone())?
                })
            } else {
                None
            }
        }
        Operand::WordArgument { value, ty } => {
            let (Some(value), Some((low, high))) =
                (known_scalar(value, facts)?, super::bounds(*ty))
            else {
                return Ok(None);
            };
            let in_range =
                super::known_inequality(facts, &value.clone().sub(Linear::constant(low))?)
                    && super::known_inequality(facts, &Linear::constant(high).sub(value.clone())?);
            in_range.then_some(value)
        }
        _ => None,
    })
}

pub(super) fn source_bounded(formula: &QuantifiedBody<Term, QuantifiedPlace>) -> bool {
    match formula {
        QuantifiedBody::Quantify { .. } => true,
        QuantifiedBody::And(left, right) | QuantifiedBody::Or(left, right) => {
            source_bounded(left) || source_bounded(right)
        }
        QuantifiedBody::If(_, yes, no) => source_bounded(yes) || source_bounded(no),
        _ => false,
    }
}

fn guarded_word_statement(claim: &QuantifiedClaim) -> bool {
    if !matches!(claim.action, crate::proof::QuantifiedAction::Claim) {
        return false;
    }
    let QuantifiedBody::Quantify {
        existential: false,
        body,
        ..
    } = &claim.formula
    else {
        return false;
    };
    matches!(body.as_ref(), QuantifiedBody::If(..))
}

pub(super) fn readonly_lemma(
    path: &Path,
    entry: &[Value],
    guarantee: &crate::proof::Predicate,
) -> bool {
    matches!(guarantee, crate::proof::Predicate::Quantified(claim) if
        readonly_byte_scope(path, entry)
            || guarded_word_statement(claim)
                && super::scalar_prefix::readonly_word_scope(path, entry))
}

pub(super) fn readonly_byte_scope(path: &Path, entry: &[Value]) -> bool {
    // A disjoint output can be present without contributing a view to the claim.
    // Resolving a snapshot still requires an immutable entry backing.
    let mut seen = false;
    entry.iter().all(|value| match value {
        Value::Scalar(_) => true,
        Value::Slice(view) if immutable_byte_view(path, view) => {
            seen = true;
            true
        }
        Value::Slice(view) if view.mutable && view.element == Ty::Unsigned(8) => true,
        _ => false,
    }) && seen
}

fn immutable_byte_view(path: &Path, view: &Slice) -> bool {
    !view.mutable && view.element == Ty::Unsigned(8) && path.immutable_slices.contains(&view.origin)
}

fn bounded_formula(formula: &Formula) -> bool {
    match formula {
        Formula::Quantify { .. } => true,
        Formula::And(left, right) | Formula::Or(left, right) => {
            bounded_formula(left) || bounded_formula(right)
        }
        Formula::If(guard, yes, no) => {
            bounded_formula(guard) || bounded_formula(yes) || bounded_formula(no)
        }
        _ => false,
    }
}

pub(super) fn has_quantifier(claim: &crate::proof::Predicate) -> bool {
    use crate::proof::{Predicate, QuantifiedAction};
    match claim {
        Predicate::Quantified(claim) => matches!(claim.action, QuantifiedAction::Claim),
        Predicate::And(left, right) => has_quantifier(left) || has_quantifier(right),
        _ => false,
    }
}

// Pointwise agreement over a checked retained range yields equality even
// when a write changed another cell in the same typed source view.
fn pointwise_frame(
    path: &mut Path,
    formula: &Formula,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    let mut proof = FrameProof::new(path.clone());
    match proof.statement(formula) {
        Ok(true) => {}
        Ok(false) => return Ok(false),
        Err(message) if message == OUTSIDE => return Ok(false),
        Err(message) => return Err(message),
    }
    *path = proof.finish(roots)?;
    Ok(true)
}

struct FrameProof {
    path: Path,
    bounds: Vec<Linear>,
    reads: BTreeMap<Key, Judgment>,
}

impl FrameProof {
    fn new(path: Path) -> Self {
        Self {
            path,
            bounds: Vec::new(),
            reads: BTreeMap::new(),
        }
    }

    fn finish(self, roots: &mut BTreeMap<Key, Judgment>) -> Check<Path> {
        for goal in self.bounds {
            record_goal(roots, &self.path.facts, goal)?;
        }
        for root in self.reads.into_values() {
            record_root(roots, root)?;
        }
        Ok(self.path)
    }

    fn statement(&mut self, formula: &Formula) -> Check<bool> {
        for fact in self.path.model_facts.clone() {
            if self.consequence(&fact, formula)? {
                return Ok(true);
            }
        }
        match formula {
            Formula::Truth(truth) => Ok(*truth),
            Formula::And(left, right) => Ok(self.statement(left)? && self.statement(right)?),
            Formula::If(guard, yes, no) => match self.known_truth(guard)? {
                Some(true) => self.statement(yes),
                Some(false) => self.statement(no),
                None if **no == Formula::Truth(false) => {
                    Ok(self.statement(guard)? && self.statement(yes)?)
                }
                None if **yes == Formula::Truth(true) => self.statement(no),
                None if **no == Formula::Truth(true) => self.statement(yes),
                None => Ok(false),
            },
            Formula::Compare(Comparison::Equal, left, right)
                if self.path.owner_product && self.word_congruence(left, right)? =>
            {
                Ok(true)
            }
            Formula::Compare(comparison, left, right) => self.comparison(*comparison, left, right),
            Formula::Quantify {
                existential: false,
                extent,
                body,
            } => {
                let inner = match body.as_ref() {
                    Formula::If(guard, yes, no)
                        if **no == Formula::Truth(true)
                            && (matches!(guard.as_ref(), Formula::Compare(Comparison::Less, Operand::Bound(0), upper) if upper == extent)
                                || matches!(guard.as_ref(), Formula::Compare(Comparison::Greater, upper, Operand::Bound(0)) if upper == extent)) =>
                    {
                        yes.as_ref()
                    }
                    body => body,
                };
                let Some(count) = self.affine(extent)? else {
                    return Ok(false);
                };
                self.bounds.push(count.clone());
                if self.path.word_frame.is_some()
                    && windows::direct_equality(&self.path, &count, &Linear::constant(0))?
                {
                    return Ok(true);
                }
                self.pointwise(inner, &count)
            }
            _ => Ok(false),
        }
    }

    fn consequence(&mut self, fact: &Formula, goal: &Formula) -> Check<bool> {
        if fact == goal
            || (self.path.word_frame.is_some() || self.path.scoped_owner)
                && crate::proof::congruent_formula(fact, goal, &|a, b| {
                    windows::direct_equality(&self.path, a, b).unwrap_or(false)
                })
        {
            return Ok(true);
        }
        match fact {
            Formula::And(left, right) => {
                Ok(self.consequence(left, goal)? || self.consequence(right, goal)?)
            }
            Formula::If(guard, yes, no) => match self.known_truth(guard)? {
                Some(true) => self.consequence(yes, goal),
                Some(false) => self.consequence(no, goal),
                None => Ok(false),
            },
            _ => Ok(false),
        }
    }

    fn known_truth(&mut self, formula: &Formula) -> Check<Option<bool>> {
        let Formula::Compare(comparison, left, right) = formula else {
            return Ok(None);
        };
        let (Some(left), Some(right)) = (self.affine(left)?, self.affine(right)?) else {
            return Ok(None);
        };
        let difference = left.sub(right)?;
        let opposite = difference.clone().scale(-1)?;
        let known = |goal: &Linear| super::known_inequality(&self.path.facts, goal);
        if *comparison == Comparison::Equal
            || self.path.scoped_owner && *comparison == Comparison::NotEqual
        {
            let equal = *comparison == Comparison::Equal;
            if known(&difference) && known(&opposite) {
                return Ok(Some(equal));
            }
            let one = Linear::constant(1);
            return Ok(
                (known(&difference.sub(one.clone())?) || known(&opposite.sub(one)?))
                    .then_some(!equal),
            );
        }
        let positive = match comparison {
            Comparison::Less => opposite.sub(Linear::constant(1))?,
            Comparison::LessEqual => opposite,
            Comparison::Greater => difference.sub(Linear::constant(1))?,
            Comparison::GreaterEqual => difference,
            _ => return Ok(None),
        };
        if known(&positive) {
            return Ok(Some(true));
        }
        let negative = Linear::constant(-1).sub(positive)?;
        Ok(known(&negative).then_some(false))
    }

    fn word_congruence(&self, left: &Operand, right: &Operand) -> Check<bool> {
        if !matches!(left, Operand::WordOperation { .. })
            && !matches!(right, Operand::WordOperation { .. })
        {
            return Ok(false);
        }
        let facts = self
            .path
            .model_facts
            .iter()
            .filter_map(|fact| match fact.as_ref() {
                Formula::Compare(Comparison::Equal, a, b) => Some((a, b)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let equal = |a: &Operand, b: &Operand| -> Check<bool> {
            if a == b {
                return Ok(true);
            }
            if let (Operand::Free(a), Operand::Free(b)) = (a, b)
                && windows::direct_equality(&self.path, a, b)?
            {
                return Ok(true);
            }
            Ok(facts
                .iter()
                .any(|(x, y)| (a == *x && b == *y) || (a == *y && b == *x)))
        };
        let related = |a: &Operand, b: &Operand| -> Check<bool> {
            if equal(a, b)? {
                return Ok(true);
            }
            match (a, b) {
                (
                    Operand::WordOperation {
                        operator,
                        width,
                        left,
                        right,
                    },
                    Operand::WordOperation {
                        operator: op,
                        width: bits,
                        left: first,
                        right: second,
                    },
                ) if operator == op && width == bits => {
                    Ok(equal(left, first)? && equal(right, second)?)
                }
                _ => Ok(false),
            }
        };
        let mut seen = Vec::new();
        let mut pending = vec![left];
        while let Some(term) = pending.pop() {
            if seen.contains(&term) {
                continue;
            }
            if related(term, right)? {
                return Ok(true);
            }
            seen.push(term);
            for (a, b) in &facts {
                if related(term, a)? {
                    pending.push(*b);
                }
                if related(term, b)? {
                    pending.push(*a);
                }
            }
        }
        Ok(false)
    }

    fn comparison(&mut self, comparison: Comparison, a: &Operand, b: &Operand) -> Check<bool> {
        let (Some(a), Some(b)) = (self.affine(a)?, self.affine(b)?) else {
            return Ok(false);
        };
        let difference = a.sub(b)?;
        let goal = match comparison {
            Comparison::Equal => {
                self.bounds.push(difference.clone());
                difference.scale(-1)?
            }
            Comparison::Less => difference.scale(-1)?.sub(Linear::constant(1))?,
            Comparison::LessEqual => difference.scale(-1)?,
            Comparison::Greater => difference.sub(Linear::constant(1))?,
            Comparison::GreaterEqual => difference,
            Comparison::NotEqual if self.path.scoped_owner => {
                let positive = difference.clone().sub(Linear::constant(1))?;
                let negative = difference.scale(-1)?.sub(Linear::constant(1))?;
                return Ok(super::known_inequality(&self.path.facts, &positive)
                    || super::known_inequality(&self.path.facts, &negative));
            }
            Comparison::NotEqual => return Ok(false),
        };
        self.bounds.push(goal);
        Ok(true)
    }

    fn pointwise(&mut self, body: &Formula, count: &Linear) -> Check<bool> {
        match body {
            Formula::And(left, right) => {
                Ok(self.pointwise(left, count)? && self.pointwise(right, count)?)
            }
            Formula::Compare(Comparison::Equal, left, right) => {
                let (Some((a, first, lane)), Some((b, second, other))) =
                    (self.read(left)?, self.read(right)?)
                else {
                    return Ok(false);
                };
                if a.element != b.element
                    || first != second
                    || lane != other
                    || !agrees(&self.path, &a, &b, count)?
                {
                    return Ok(false);
                }
                self.bounds.push(a.length.sub(count.clone())?);
                self.bounds.push(b.length.sub(count.clone())?);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn read(&mut self, term: &Operand) -> Check<Option<ModelRead>> {
        Ok(match term {
            Operand::Read {
                sequence,
                index,
                ty,
                projection,
            } if **index == Operand::Bound(0) => Some((sequence.clone(), *ty, *projection)),
            Operand::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } if **index == Operand::Bound(0) => {
                self.view(sequence)?.map(|view| (view, *ty, *projection))
            }
            _ => None,
        })
    }

    fn view(&mut self, sequence: &QuantifiedSequence<Linear, View>) -> Check<Option<View>> {
        Ok(match sequence {
            QuantifiedSequence::View { place, .. } => Some(place.clone()),
            QuantifiedSequence::Slice {
                sequence,
                first,
                end,
            } => {
                let (Some(mut view), Some(first), Some(end)) =
                    (self.view(sequence)?, self.affine(first)?, self.affine(end)?)
                else {
                    return Ok(None);
                };
                self.bounds.push(first.clone());
                self.bounds.push(view.length.sub(end.clone())?);
                let length = end.sub(first.clone())?;
                self.bounds.push(length.clone());
                view.offset = view.offset.add(first)?;
                view.length = length;
                view.backing.offset = view.offset.clone();
                view.backing.length = view.length.clone();
                Some(view)
            }
            _ => None,
        })
    }

    fn affine(&mut self, term: &Operand) -> Check<Option<Linear>> {
        Ok(match term {
            Operand::Free(value) => Some(value.clone()),
            Operand::WordArgument { value, ty } => {
                let (Some(value), Some((low, high))) = (self.affine(value)?, super::bounds(*ty))
                else {
                    return Ok(None);
                };
                self.bounds.push(value.clone().sub(Linear::constant(low))?);
                self.bounds.push(Linear::constant(high).sub(value.clone())?);
                Some(value)
            }
            Operand::WordOperation {
                operator: crate::ir::Binary::Modulo,
                width,
                left,
                right,
            } => {
                let Some(divisor) = self.affine(right)? else {
                    return Ok(None);
                };
                let numerator = self.affine(left)?;
                super::division::observed_remainder(&self.path, &divisor, *width, |prior| {
                    if let Some(numerator) = &numerator {
                        return windows::direct_equality(&self.path, numerator, prior);
                    }
                    // A proven equality to the opaque source term is
                    // enough for congruence of this checked remainder.
                    let observed = Operand::Free(prior.clone());
                    Ok(self.path.model_facts.iter().any(|fact| {
                        matches!(fact.as_ref(), Formula::Compare(Comparison::Equal, a, b)
                            if a == left.as_ref() && b == &observed || b == left.as_ref() && a == &observed)
                    }))
                })?
            }
            Operand::SequenceLength(sequence) => self.view(sequence)?.map(|view| view.length),
            Operand::Read {
                sequence,
                index,
                ty: Ty::Unsigned(8),
                projection: None,
            } => self.byte(sequence, index)?,
            Operand::SequenceRead {
                sequence,
                index,
                ty: Ty::Unsigned(8),
                projection: None,
            } => {
                let Some(view) = self.view(sequence)? else {
                    return Ok(None);
                };
                self.byte(&view, index)?
            }
            Operand::Read {
                sequence,
                index,
                ty,
                projection: Some((record, offset)),
            } => self.field(sequence, index, *record, *offset, *ty)?,
            Operand::SequenceRead {
                sequence,
                index,
                ty,
                projection: Some((record, offset)),
            } => {
                let Some(view) = self.view(sequence)? else {
                    return Ok(None);
                };
                self.field(&view, index, *record, *offset, *ty)?
            }
            Operand::Add(left, right) | Operand::Subtract(left, right) => {
                let (Some(left), Some(right)) = (self.affine(left)?, self.affine(right)?) else {
                    return Ok(None);
                };
                Some(if matches!(term, Operand::Add(..)) {
                    left.add(right)?
                } else {
                    left.sub(right)?
                })
            }
            _ => None,
        })
    }

    fn byte(&mut self, view: &View, index: &Operand) -> Check<Option<Linear>> {
        if view.generation != 0 || !immutable_byte_view(&self.path, &view.backing) {
            return Ok(None);
        }
        let Some(index) = self.affine(index)? else {
            return Ok(None);
        };
        Ok(Some(self.path.read(
            view.backing.clone(),
            index,
            Ty::Unsigned(8),
            false,
            &mut self.reads,
        )?))
    }

    fn field(
        &mut self,
        view: &View,
        at: &Operand,
        record: Ty,
        offset: usize,
        ty: Ty,
    ) -> Check<Option<Linear>> {
        if !self.path.source_frames || view.element != record {
            return Ok(None);
        }
        let Some(writes) = &self.path.frame_writes else {
            return Ok(None);
        };
        let current = writes
            .iter()
            .filter(|write| write.origin == view.origin)
            .count();
        let old = view.generation != current;
        if old && view.generation != 0 {
            return Ok(None);
        }
        let Some(point) = self.affine(at)? else {
            return Ok(None);
        };
        Ok(Some(self.path.read_record_field(
            &view.backing,
            point,
            offset,
            ty,
            old,
            &mut self.reads,
        )?))
    }
}

fn agrees(path: &Path, before: &View, after: &View, count: &Linear) -> Check<bool> {
    let Some(writes) = &path.frame_writes else {
        return Ok(false);
    };
    if before.origin == after.origin
        && windows::direct_equality(path, &before.offset, &after.offset)?
    {
        if before.generation == after.generation {
            return Ok(true);
        }
        let lower = before.generation.min(after.generation);
        let upper = before.generation.max(after.generation);
        let relevant = writes
            .iter()
            .filter(|write| write.origin == before.origin)
            .skip(lower)
            .take(upper - lower);
        let mut disjoint = true;
        for write in relevant {
            disjoint &= windows::disjoint_range(path, write, &before.offset, count)?;
        }
        if disjoint {
            return Ok(true);
        }
    }
    if before.element != Ty::Unsigned(8) || !path.source_frames {
        return Ok(false);
    }
    let as_entry = |view: &View| {
        let now = writes
            .iter()
            .filter(|write| write.origin == view.origin)
            .count();
        if view.generation == now {
            Some(false)
        } else if view.generation == 0 {
            Some(true)
        } else {
            None
        }
    };
    let (Some(first_entry), Some(second_entry)) = (as_entry(before), as_entry(after)) else {
        return Ok(false);
    };
    windows::known_window(
        path,
        (before.origin, first_entry, &before.offset),
        (after.origin, second_entry, &after.offset),
        count,
    )
}

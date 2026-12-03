// Copyright Bret Taylor

//! Ordered applications of an exact, independently checked block operation.

use std::collections::BTreeMap;

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Slice, Value, evaluate_term, known_inequality,
    record_goal, slot_value, windows,
};
use crate::{
    ir::{Element, Function, Program, Ty},
    linear::Linear,
    proof::{
        BlockDigestOperation, BlockHistorySpec, ByteWindow, HistorySeed, HistoryTranscript,
        Predicate,
    },
};

#[path = "portable_affine_history_digest.rs"]
mod digest;
pub(super) use digest::{ComputedProfile, DigestFact, evaluate_computed, evaluate_digest};

const LIMIT: usize = 16;
const FIXED_SEED_ORIGIN: usize = 1 << 25;
pub(super) const LITERAL_LIMIT: usize = 16;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) origin: usize,
    pub(super) start: Linear,
    pub(super) length: Linear,
}

impl From<Slice> for Span {
    fn from(value: Slice) -> Self {
        Self {
            origin: value.origin,
            start: value.offset,
            length: value.length,
        }
    }
}

impl Span {
    fn same(&self, path: &Path, other: &Self) -> Check<bool> {
        Ok(self.origin == other.origin
            && windows::direct_equality(path, &self.start, &other.start)?
            && windows::direct_equality(path, &self.length, &other.length)?)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Transcript {
    first: Span,
    last: Option<Span>,
}

impl Transcript {
    fn length(&self) -> Check<Linear> {
        let count = self.first.length.clone();
        match &self.last {
            Some(last) => Ok(count.add(last.length.clone())?),
            None => Ok(count),
        }
    }

    fn touches(&self, origin: usize) -> bool {
        self.first.origin == origin || self.last.as_ref().is_some_and(|last| last.origin == origin)
    }
}

pub(super) fn current_window(
    window: &ByteWindow,
    path: &mut Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Span> {
    let place = &window.sequence;
    if place.file_image
        || place.old
        || place.storage
        || place.region_offset.is_some()
        || place.inline_bytes.is_some()
    {
        return Err(OUTSIDE.into());
    }
    let source = match place.capture {
        Some(capture) => super::capture::body_view(path, capture)?,
        None => slot_value(place.local, path, entry, false)?.slice()?,
    };
    if source.element != Ty::Unsigned(8) {
        return Err(OUTSIDE.into());
    }
    let start = evaluate_term(&window.start, path, entry, false, remaining, roots)?;
    let count = evaluate_term(&window.length, path, entry, false, remaining, roots)?;
    for bound in [
        start.clone(),
        count.clone(),
        source.length.sub(start.clone())?.sub(count.clone())?,
    ] {
        record_goal(roots, &path.facts, bound)?;
    }
    Ok(Span {
        origin: source.origin,
        start: source.offset.add(start)?,
        length: count,
    })
}

fn project_transcript(
    spec: &HistoryTranscript,
    path: &mut Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Transcript> {
    match spec {
        HistoryTranscript::Whole(slot) => {
            let view = slot_value(*slot, path, entry, false)?.slice()?;
            if view.element != Ty::Unsigned(8) {
                return Err(OUTSIDE.into());
            }
            Ok(Transcript {
                first: view.into(),
                last: None,
            })
        }
        HistoryTranscript::Windows(parts) => Ok(Transcript {
            first: current_window(&parts.first, path, entry, remaining, roots)?,
            last: parts
                .last
                .as_ref()
                .map(|last| current_window(last, path, entry, remaining, roots))
                .transpose()?,
        }),
        HistoryTranscript::Padded(_) => Err(OUTSIDE.into()),
    }
}

fn position_equal(path: &Path, left: &Span, right: &Span) -> Check<bool> {
    Ok(left.origin == right.origin && windows::direct_equality(path, &left.start, &right.start)?)
}

fn same_window_bytes(
    path: &Path,
    a: usize,
    start: &Linear,
    b: usize,
    other: &Linear,
    count: &Linear,
) -> Check<bool> {
    windows::pattern_ranges_equal(path, (a, start), (b, other), count)
}

fn same_processed_bytes(
    path: &Path,
    prior: &Transcript,
    wanted: &Transcript,
    count: &Linear,
) -> Check<bool> {
    if prior == wanted || windows::direct_equality(path, count, &Linear::constant(0))? {
        return Ok(true);
    }
    let captured = super::capture::is_origin(prior.first.origin)
        || prior
            .last
            .as_ref()
            .is_some_and(|last| super::capture::is_origin(last.origin));
    if captured && prior.first.same(path, &wanted.first)? {
        let same_tail = match (&prior.last, &wanted.last) {
            (None, None) => true,
            (Some(left), Some(right)) => left.same(path, right)?,
            _ => false,
        };
        if same_tail {
            return Ok(true);
        }
    }
    // Reconstruction checked the processed extent against both tapes.
    // Single windows at the same backing and start therefore agree on it
    // even when they expose different lengths.
    if prior.last.is_none()
        && wanted.last.is_none()
        && (position_equal(path, &prior.first, &wanted.first)?
            || same_window_bytes(
                path,
                prior.first.origin,
                &prior.first.start,
                wanted.first.origin,
                &wanted.first.start,
                count,
            )?)
    {
        return Ok(true);
    }
    let fits = |length: &Linear| -> Check<bool> {
        Ok(known_inequality(
            &path.facts,
            &length.clone().sub(count.clone())?,
        ))
    };
    if fits(&prior.first.length)?
        && fits(&wanted.first.length)?
        && (position_equal(path, &prior.first, &wanted.first)?
            || same_window_bytes(
                path,
                prior.first.origin,
                &prior.first.start,
                wanted.first.origin,
                &wanted.first.start,
                count,
            )?)
    {
        return Ok(true);
    }
    let (Some(left), Some(right)) = (&prior.last, &wanted.last) else {
        return Ok(false);
    };
    if !windows::direct_equality(path, &prior.first.length, &wanted.first.length)?
        || !position_equal(path, &prior.first, &wanted.first)?
    {
        return Ok(false);
    }
    let rest = count.clone().sub(wanted.first.length.clone())?;
    Ok(known_inequality(&path.facts, &rest) && position_equal(path, left, right)?)
}

fn matches_block(
    path: &Path,
    transcript: &Transcript,
    block: &Slice,
    start: &Linear,
) -> Check<bool> {
    let first = &transcript.first;
    let first_start = first.start.clone().add(start.clone())?;
    if (first.origin == block.origin
        && windows::direct_equality(path, &first_start, &block.offset)?
        || same_window_bytes(
            path,
            first.origin,
            &first_start,
            block.origin,
            &block.offset,
            &block.length,
        )?)
        && (transcript.last.is_none()
            || known_inequality(
                &path.facts,
                &first
                    .length
                    .clone()
                    .sub(start.clone())?
                    .sub(block.length.clone())?,
            ))
    {
        return Ok(true);
    }
    let Some(last) = &transcript.last else {
        return Ok(false);
    };
    let relative = start.clone().sub(first.length.clone())?;
    let tail_start = last.start.clone().add(relative.clone())?;
    Ok(
        (last.origin == block.origin
            && windows::direct_equality(path, &tail_start, &block.offset)?
            || same_window_bytes(
                path,
                last.origin,
                &tail_start,
                block.origin,
                &block.offset,
                &block.length,
            )?)
            && known_inequality(&path.facts, &relative)
            && known_inequality(
                &path.facts,
                &last
                    .length
                    .clone()
                    .sub(relative)?
                    .sub(block.length.clone())?,
            ),
    )
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fact {
    operation: usize,
    output: Span,
    seed: Span,
    transcript: Transcript,
    count: Linear,
    width: i128,
    packed_stride: Option<u64>,
}

impl Fact {
    pub(super) fn restore_packed(
        &self,
        path: &mut Path,
        writes_before: Option<usize>,
    ) -> Check<()> {
        let seed_stable = self.seed.origin >= FIXED_SEED_ORIGIN
            || path.immutable_slices.contains(&self.seed.origin);
        let transcript_stable = super::capture::is_origin(self.transcript.first.origin)
            || path
                .immutable_slices
                .contains(&self.transcript.first.origin);
        if self.packed_stride.is_some()
            && seed_stable
            && transcript_stable
            && self.transcript.last.is_none()
            && !path.histories.contains(self)
            && windows::preserved_after_call(
                path,
                writes_before,
                self.output.origin,
                &self.output.start,
                &self.output.length,
            )?
        {
            retain_advanced(path, std::slice::from_ref(self))?;
        }
        Ok(())
    }
}

pub(super) fn prepare(
    program: &Program,
    owner: &Function,
    predicate: &Predicate,
    path: &mut Path,
) -> Check<()> {
    match predicate {
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            prepare(program, owner, left, path)?;
            prepare(program, owner, right, path)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            prepare(program, owner, condition, path)?;
            prepare(program, owner, then_predicate, path)?;
            prepare(program, owner, else_predicate, path)
        }
        Predicate::OpaqueModel(spec) => {
            if owner.representation_scope != Some(spec.binding) {
                return if super::foreign_models::unary_owner(spec).is_some() {
                    Ok(())
                } else {
                    Err(OUTSIDE.into())
                };
            }
            prepare(
                program,
                owner,
                spec.concrete.as_deref().ok_or(OUTSIDE)?,
                path,
            )
        }
        Predicate::BlockHistory(spec) => {
            register_operation(program, owner, spec.callee, spec.element, path)
        }
        Predicate::ComputedBytes(spec) => digest::prepare_computed(program, spec, path),
        Predicate::BlockDigest(spec) => {
            let BlockDigestOperation::Local(operation) = spec.config.operation else {
                return Err(OUTSIDE.into());
            };
            register_operation(
                program,
                owner,
                operation,
                Element::Unsigned(spec.config.bits),
                path,
            )
        }
        _ => Ok(()),
    }
}

fn register_operation(
    program: &Program,
    owner: &Function,
    operation: usize,
    element: Element,
    path: &mut Path,
) -> Check<()> {
    let callee = program.functions.get(operation).ok_or(OUTSIDE)?;
    if owner.representation_scope.is_none()
        || owner.representation_scope != callee.representation_scope
        || callee.parameters != 2
        || callee.result != Ty::Unit
        || callee.proof.writes != [0]
        || callee.proof.ensures.is_some()
        || callee.locals[..2]
            != [
                Ty::Slice {
                    element,
                    mutable: true,
                },
                Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable: false,
                },
            ]
    {
        return Err(OUTSIDE.into());
    }
    if path.history_operations.get(&operation) != Some(&element) {
        if !crate::proof::deterministic_block_operation(program, operation) {
            return Err(OUTSIDE.into());
        }
        path.history_operations.insert(operation, element);
    }
    Ok(())
}

pub(super) fn evaluate(
    spec: &BlockHistorySpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if spec.packing.is_some() {
        return digest::evaluate_packed(spec, path, entry, old, remaining, roots);
    }
    if old
        || spec.output_inline.is_some()
        || spec.packing.is_some()
        || spec.width <= 0
        || path.history_operations.get(&spec.callee) != Some(&spec.element)
    {
        return Err(OUTSIDE.into());
    }
    let output = slot_value(spec.output, &path, entry, false)?.slice()?;
    let seed = seed_view(&spec.seed, spec.element, &mut path, entry)?;
    let transcript = project_transcript(&spec.transcript, &mut path, entry, remaining, roots)?;
    if output.element != spec.element.ty()
        || seed.element != spec.element.ty()
        || transcript.touches(output.origin)
        || output.origin == seed.origin
    {
        return Err(OUTSIDE.into());
    }
    let count = evaluate_term(&spec.count, &mut path, entry, false, remaining, roots)?;
    let size = output.length.clone().sub(seed.length.clone())?;
    for bound in [
        count.clone(),
        transcript.length()?.sub(count.clone().scale(spec.width)?)?,
        size.clone(),
        size.scale(-1)?,
    ] {
        record_goal(roots, &path.facts, bound)?;
    }
    let wanted = Fact {
        operation: spec.callee,
        output: output.into(),
        seed: seed.into(),
        transcript,
        count,
        width: spec.width,
        packed_stride: None,
    };
    for known in &path.histories {
        if wanted.operation == known.operation
            && wanted.width == known.width
            && wanted.seed.same(&path, &known.seed)?
            && windows::direct_equality(&path, &wanted.count, &known.count)?
            && match known.packed_stride {
                Some(stride) => super::fold_prefix::encodes(
                    &path,
                    (known.output.origin, &known.output.start),
                    (wanted.output.origin, &wanted.output.start),
                    &wanted.output.length,
                    stride,
                )?,
                None => wanted.output.same(&path, &known.output)?,
            }
            && same_processed_bytes(
                &path,
                &known.transcript,
                &wanted.transcript,
                &wanted.count.clone().scale(wanted.width)?,
            )?
        {
            if known.packed_stride.is_some() || known.transcript != wanted.transcript {
                retain_advanced(&mut path, std::slice::from_ref(&wanted))?;
            }
            return Ok(vec![(path, true)]);
        }
    }
    if windows::direct_equality(&path, &wanted.count, &Linear::constant(0))?
        && equal_initialized_cells(&path, &wanted.output, &wanted.seed)?
    {
        retain_advanced(&mut path, std::slice::from_ref(&wanted))?;
        return Ok(vec![(path, true)]);
    }
    let mut holds = path.clone();
    retain_advanced(&mut holds, &[wanted])?;
    Ok(vec![(holds, true), (path, false)])
}

fn seed_view(
    seed: &HistorySeed,
    element: Element,
    path: &mut Path,
    entry: &[Value],
) -> Check<Slice> {
    match seed {
        HistorySeed::Local(slot) => slot_value(*slot, path, entry, false)?.slice(),
        HistorySeed::Literal(values) => {
            let Element::Unsigned(bits) = element else {
                return Err(OUTSIDE.into());
            };
            if !matches!(bits, 8 | 16 | 32 | 64)
                || values.is_empty()
                || values.len() > 8
                || values
                    .iter()
                    .any(|&value| value > (u64::MAX >> (64 - bits)))
            {
                return Err(OUTSIDE.into());
            }
            let cells: Vec<_> = values
                .iter()
                .map(|&value| Linear::constant(i128::from(value)))
                .collect();
            let existing = path
                .literal_cells
                .range(FIXED_SEED_ORIGIN..)
                .find(|&(_, prior)| *prior == cells)
                .map(|(&origin, _)| origin);
            let origin = match existing {
                Some(origin) => origin,
                None => {
                    let origin = path
                        .literal_cells
                        .range(FIXED_SEED_ORIGIN..)
                        .next_back()
                        .map_or(FIXED_SEED_ORIGIN, |(&last, _)| last + 1);
                    if origin - FIXED_SEED_ORIGIN >= LIMIT {
                        return Err(OUTSIDE.into());
                    }
                    path.literal_cells.insert(origin, cells);
                    origin
                }
            };
            Ok(Slice {
                origin,
                offset: Linear::constant(0),
                length: Linear::constant(values.len() as i128),
                element: element.ty(),
                record_fields: None,
                mutable: false,
            })
        }
    }
}

fn literal_cell<'a>(path: &'a Path, span: &Span, at: usize) -> Option<&'a Linear> {
    if !span.start.terms.is_empty() {
        return None;
    }
    let offset = usize::try_from(span.start.constant).ok()?.checked_add(at)?;
    if let Some(value) = path.uniform_arrays.get(&span.origin) {
        return Some(value);
    }
    path.literal_cells.get(&span.origin)?.get(offset)
}

fn equal_initialized_cells(path: &Path, left: &Span, right: &Span) -> Check<bool> {
    if !left.length.terms.is_empty() {
        return Ok(false);
    }
    let Ok(count) = usize::try_from(left.length.constant) else {
        return Ok(false);
    };
    if count > LITERAL_LIMIT {
        return Ok(false);
    }
    for i in 0..count {
        let (Some(a), Some(b)) = (literal_cell(path, left, i), literal_cell(path, right, i)) else {
            return Ok(false);
        };
        if !windows::direct_equality(path, a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn advance(path: &Path, operation: usize, actual: &[Value]) -> Check<Vec<Fact>> {
    if path.histories.is_empty() || !path.history_operations.contains_key(&operation) {
        return Ok(Vec::new());
    }
    let [Value::Slice(output), Value::Slice(block)] = actual else {
        return Err(OUTSIDE.into());
    };
    let output: Span = output.clone().into();
    let mut next = Vec::new();
    for old in &path.histories {
        if old.packed_stride.is_some()
            || old.operation != operation
            || !old.output.same(path, &output)?
            || !windows::direct_equality(path, &block.length, &Linear::constant(old.width))?
        {
            continue;
        }
        let start = old.count.clone().scale(old.width)?;
        if matches_block(path, &old.transcript, block, &start)? {
            let mut following = old.clone();
            following.count = following.count.add(Linear::constant(1))?;
            next.push(following);
        }
    }
    Ok(next)
}

pub(super) fn retain_advanced(path: &mut Path, following: &[Fact]) -> Check<()> {
    for fact in following {
        if !path.histories.contains(fact) {
            if path.histories.len() == LIMIT {
                return Err("portable block history budget exhausted".into());
            }
            path.histories.push(fact.clone());
        }
    }
    Ok(())
}

pub(super) fn packed_equal(
    path: &Path,
    left: (usize, &Linear),
    right: (usize, &Linear),
    length: &Linear,
) -> Check<bool> {
    let matches_output = |fact: &Fact, (origin, start): (usize, &Linear)| -> Check<bool> {
        if fact.output.origin != origin
            || !windows::direct_equality(path, &fact.output.start, start)?
        {
            return Ok(false);
        }
        let extent = fact.output.length.clone().sub(length.clone())?;
        Ok(known_inequality(&path.facts, &extent)
            && known_inequality(&path.facts, &extent.scale(-1)?))
    };
    for first in &path.histories {
        if first.packed_stride.is_none() || !matches_output(first, left)? {
            continue;
        }
        for second in &path.histories {
            if first.packed_stride == second.packed_stride
                && first.operation == second.operation
                && first.width == second.width
                && matches_output(second, right)?
                && first.seed.same(path, &second.seed)?
                && windows::direct_equality(path, &first.count, &second.count)?
                && same_processed_bytes(
                    path,
                    &first.transcript,
                    &second.transcript,
                    &first.count.clone().scale(first.width)?,
                )?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    digest::forget(path, origin);
    path.literal_cells.remove(&origin);
    path.histories.retain(|fact| {
        fact.output.origin != origin
            && fact.seed.origin != origin
            && !fact.transcript.touches(origin)
    });
}

pub(super) fn initialized_cell<'a>(
    path: &'a Path,
    origin: usize,
    at: &Linear,
) -> Option<&'a Linear> {
    if !at.terms.is_empty() {
        return None;
    }
    let index = usize::try_from(at.constant).ok()?;
    path.literal_cells.get(&origin)?.get(index)
}

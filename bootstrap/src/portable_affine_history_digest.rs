// Copyright Bret Taylor

//! Connect checked block history, padding bytes, and packed state words.

use super::{
    Fact, Span, Transcript, current_window, literal_cell, position_equal, project_transcript,
    retain_advanced, same_processed_bytes,
};
use crate::{
    ir::{Element, Program, Ty},
    linear::Linear,
    portable_affine::{
        Check, Conditions, Judgment, Key, OUTSIDE, Path, Value, evaluate_term, fold, fold_prefix,
        prefixes, record_goal, slot_value, windows,
    },
    proof::{
        BlockDigestConfig, BlockDigestOperation, BlockDigestSpec, BlockHistorySpec, Comparison,
        ComputedBytesSpec, HistoryPaddingSpec, HistoryTranscript, Predicate, Term,
        proof_runtime_equal, validated_computed_summary,
    },
};
use std::collections::BTreeMap;

#[derive(Clone, PartialEq, Eq)]
pub(in crate::portable_affine) struct DigestFact {
    config: BlockDigestConfig,
    message: Transcript,
    digest: Span,
}

// A pinned reference may name an already-proved block recipe. Lower only
// its window requirements and consult independent, typed digest evidence.
#[derive(Clone)]
pub(in crate::portable_affine) struct ComputedProfile {
    config: BlockDigestConfig,
    requires: Vec<(usize, Comparison, i128)>,
    origins: Vec<BlockDigestOperation>,
}

fn extent_requirements(
    require: &Predicate,
    bounds: &mut Vec<(usize, Comparison, i128)>,
) -> Check<()> {
    match require {
        Predicate::Truth(true) => Ok(()),
        Predicate::And(left, right) => {
            extent_requirements(left, bounds)?;
            extent_requirements(right, bounds)
        }
        Predicate::Compare(comparison, Term::Length(slot @ 0..=1), Term::Constant(value))
            if *comparison != Comparison::NotEqual =>
        {
            bounds.push((*slot, *comparison, *value));
            Ok(())
        }
        _ => Err(OUTSIDE.into()),
    }
}

pub(super) fn prepare_computed(
    program: &Program,
    spec: &ComputedBytesSpec,
    path: &mut Path,
) -> Check<()> {
    let summary = spec.summary.unwrap_or(spec.callee);
    if !path.computed_calls.contains(&spec.callee) || !path.computed_calls.contains(&summary) {
        return Err(OUTSIDE.into());
    }
    let summary_spec = validated_computed_summary(program, spec.callee, summary).ok_or(OUTSIDE)?;
    let BlockDigestOperation::Local(expected) = summary_spec.config.operation else {
        return Err(OUTSIDE.into());
    };
    let mut requires = Vec::new();
    for requirement in &program.functions[spec.callee].proof.requires {
        extent_requirements(requirement, &mut requires)?;
    }
    if summary != spec.callee {
        for requirement in &program.functions[summary].proof.requires {
            extent_requirements(requirement, &mut requires)?;
        }
    }
    let mut origins = vec![summary_spec.config.operation.clone()];
    for digest in &path.digests {
        let BlockDigestOperation::Local(id) = digest.config.operation else {
            continue;
        };
        if !origins.contains(&digest.config.operation) && proof_runtime_equal(program, id, expected)
        {
            origins.push(digest.config.operation.clone());
        }
    }
    path.computed_profiles.insert(
        (spec.callee, summary),
        ComputedProfile {
            config: summary_spec.config.clone(),
            requires,
            origins,
        },
    );
    Ok(())
}

pub(in crate::portable_affine) fn evaluate_computed(
    spec: &ComputedBytesSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if old {
        return Err(OUTSIDE.into());
    }
    let summary = spec.summary.unwrap_or(spec.callee);
    let profile = path
        .computed_profiles
        .get(&(spec.callee, summary))
        .ok_or(OUTSIDE)?
        .clone();
    let output = current_window(&spec.output, &mut path, entry, remaining, roots)?;
    let input = Transcript {
        first: current_window(&spec.input.first, &mut path, entry, remaining, roots)?,
        last: spec
            .input
            .last
            .as_ref()
            .map(|part| current_window(part, &mut path, entry, remaining, roots))
            .transpose()?,
    };
    if input.touches(output.origin) {
        return Err(OUTSIDE.into());
    }
    let input_length = input.length()?;
    let width =
        Linear::constant(i128::from(profile.config.bits / 8) * profile.config.seed.len() as i128);
    equality_bounds(&path, &output.length, &width, roots)?;
    for (slot, comparison, literal) in profile.requires {
        let length = if slot == 0 {
            &output.length
        } else {
            &input_length
        };
        let diff = length.clone().sub(Linear::constant(literal))?;
        let one = Linear::constant(1);
        match comparison {
            Comparison::Equal => equality_bounds(&path, length, &Linear::constant(literal), roots)?,
            Comparison::Less => record_goal(roots, &path.facts, diff.scale(-1)?.sub(one)?)?,
            Comparison::LessEqual => record_goal(roots, &path.facts, diff.scale(-1)?)?,
            Comparison::Greater => record_goal(roots, &path.facts, diff.sub(one)?)?,
            Comparison::GreaterEqual => record_goal(roots, &path.facts, diff)?,
            Comparison::NotEqual => return Err(OUTSIDE.into()),
        }
    }
    for candidate in &path.digests {
        if !profile.origins.contains(&candidate.config.operation) {
            continue;
        }
        let mut config = profile.config.clone();
        config.operation = candidate.config.operation.clone();
        if config == candidate.config
            && computed_window_equal(&path, &output, &candidate.digest)?
            && computed_messages_equal(&path, &input, &candidate.message)?
        {
            return Ok(vec![(path, true)]);
        }
    }
    // A checked callee's result or a declared premise can establish this
    // exact deterministic digest. Author verification still checks the false path.
    if path.digests.len() == super::LIMIT {
        return Err("portable digest fact budget exhausted".into());
    }
    let mut holds = path.clone();
    holds.digests.push(DigestFact {
        config: profile.config,
        message: input,
        digest: output,
    });
    Ok(vec![(holds, true), (path, false)])
}

fn computed_window_equal(path: &Path, left: &Span, right: &Span) -> Check<bool> {
    if left.same(path, right)? {
        return Ok(true);
    }
    Ok(windows::direct_equality(path, &left.length, &right.length)?
        && windows::pattern_ranges_equal(
            path,
            (left.origin, &left.start),
            (right.origin, &right.start),
            &left.length,
        )?)
}

fn computed_messages_equal(path: &Path, left: &Transcript, right: &Transcript) -> Check<bool> {
    match (&left.last, &right.last) {
        (None, None) => computed_window_equal(path, &left.first, &right.first),
        (Some(a), Some(b)) => Ok(computed_window_equal(path, &left.first, &right.first)?
            && computed_window_equal(path, a, b)?),
        (None, Some(tail)) => computed_partition_matches(path, &left.first, &right.first, tail),
        (Some(tail), None) => computed_partition_matches(path, &right.first, &left.first, tail),
    }
}

fn computed_partition_matches(path: &Path, whole: &Span, first: &Span, tail: &Span) -> Check<bool> {
    if !windows::direct_equality(
        path,
        &whole.length,
        &first.length.clone().add(tail.length.clone())?,
    )? {
        return Ok(false);
    }
    let prefix = Span {
        length: first.length.clone(),
        ..whole.clone()
    };
    let suffix = Span {
        origin: whole.origin,
        start: whole.start.clone().add(first.length.clone())?,
        length: tail.length.clone(),
    };
    Ok(computed_window_equal(path, &prefix, first)? && computed_window_equal(path, &suffix, tail)?)
}

pub(in crate::portable_affine) fn evaluate_digest(
    spec: &BlockDigestSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let config = &spec.config;
    let BlockDigestOperation::Local(target) = config.operation else {
        return Err(OUTSIDE.into());
    };
    let stride = stride(config.bits)?;
    if old
        || path.history_operations.get(&target) != Some(&Element::Unsigned(config.bits))
        || config.seed.is_empty()
        || config.seed.len() > super::LITERAL_LIMIT
        || config.width == 0
        || config.trailer == 0
        || config.trailer > 8
        || config.scale == 0
    {
        return Err(OUTSIDE.into());
    }
    let output = current_window(&spec.output, &mut path, entry, remaining, roots)?;
    let message = current_window(&spec.input, &mut path, entry, remaining, roots)?;
    if output.origin == message.origin {
        return Err(OUTSIDE.into());
    }
    let expected = Linear::constant(i128::from(stride) * config.seed.len() as i128);
    let trailer_value = message.length.clone().scale(i128::from(config.scale))?;
    equality_bounds(&path, &output.length, &expected, roots)?;
    trailer_bounds(&path, &trailer_value, config.trailer, roots)?;
    let wanted = DigestFact {
        config: config.clone(),
        message: Transcript {
            first: message,
            last: None,
        },
        digest: output,
    };
    for known in &path.digests {
        if known.config == wanted.config
            && known.message.last.is_none()
            && wanted.message.first.same(&path, &known.message.first)?
            && wanted.digest.same(&path, &known.digest)?
        {
            return Ok(vec![(path, true)]);
        }
    }
    for known in &path.histories {
        if known.operation != target
            || known.width != i128::from(config.width)
            || !seed_matches(&path, &known.seed, &config.seed)?
            || !is_packed(&path, known, &wanted.digest, stride)?
        {
            continue;
        }
        let extent = known.count.clone().scale(known.width)?;
        let desired = Padding {
            message: &wanted.message.first,
            extent: &extent,
            delimiter: config.delimiter,
            trailer: config.trailer,
            value: &trailer_value,
        };
        if padding_matches(&path, known, &desired, roots)? {
            let smallest = wanted
                .message
                .first
                .length
                .clone()
                .add(Linear::constant(i128::from(config.trailer) + 1))?;
            let largest = smallest
                .clone()
                .add(Linear::constant(i128::from(config.width) - 1))?;
            record_goal(roots, &path.facts, extent.clone().sub(smallest)?)?;
            record_goal(roots, &path.facts, largest.sub(extent)?)?;
            if path.digests.len() == super::LIMIT {
                return Err("portable digest fact budget exhausted".into());
            }
            path.digests.push(wanted);
            return Ok(vec![(path, true)]);
        }
    }
    let mut holds = path.clone();
    if holds.digests.len() == super::LIMIT {
        return Err("portable digest summaries exceed the fact budget".into());
    }
    holds.digests.push(wanted);
    Ok(vec![(holds, true), (path, false)])
}

pub(super) fn evaluate_packed(
    spec: &BlockHistorySpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let Some(offset) = spec.packing else {
        return Err(OUTSIDE.into());
    };
    let Element::Unsigned(bits) = spec.element else {
        return Err(OUTSIDE.into());
    };
    let stride = stride(bits)?;
    if old
        || offset < 0
        || spec.width <= 0
        || path.history_operations.get(&spec.callee) != Some(&spec.element)
    {
        return Err(OUTSIDE.into());
    }
    let value = slot_value(spec.output, &path, entry, false)?;
    let output = match spec.output_inline {
        Some((field, count)) => value.inline_bytes(field, count)?,
        None => value.slice()?,
    };
    let seed = super::seed_view(&spec.seed, spec.element, &mut path, entry)?;
    if output.element != Ty::Unsigned(8)
        || seed.element != spec.element.ty()
        || output.origin == seed.origin
    {
        return Err(OUTSIDE.into());
    }
    let seed: Span = seed.into();
    let encoded = seed.length.clone().scale(i128::from(stride))?;
    let packing = Linear::constant(offset);
    let count = evaluate_term(&spec.count, &mut path, entry, false, remaining, roots)?;
    let extent = count.clone().scale(spec.width)?;
    for bound in [
        count.clone(),
        output
            .length
            .clone()
            .sub(packing.clone())?
            .sub(encoded.clone())?,
    ] {
        record_goal(roots, &path.facts, bound)?;
    }
    let output = Span {
        origin: output.origin,
        start: output.offset.add(packing)?,
        length: encoded,
    };
    if let HistoryTranscript::Padded(specification) = &spec.transcript {
        let known = check_padded(
            &mut path,
            entry,
            remaining,
            roots,
            spec,
            &seed,
            &output,
            stride,
            specification,
            &count,
            &extent,
        )?;
        return Ok(if known {
            vec![(path, true)]
        } else {
            vec![(path.clone(), true), (path, false)]
        });
    }

    let transcript = project_transcript(&spec.transcript, &mut path, entry, remaining, roots)?;
    record_goal(
        roots,
        &path.facts,
        transcript.length()?.sub(extent.clone())?,
    )?;
    let mut valid = windows::direct_equality(&path, &count, &Linear::constant(0))?
        && encoded_seed(&path, &output, &seed, stride)?;
    for known in &path.histories {
        if known.operation != spec.callee
            || known.width != spec.width
            || !known.seed.same(&path, &seed)?
            || !windows::direct_equality(&path, &known.count, &count)?
        {
            continue;
        }
        let same_output = match known.packed_stride {
            Some(other) => other == stride && known.output.same(&path, &output)?,
            None => is_packed(&path, known, &output, stride)?,
        };
        if same_output && same_processed_bytes(&path, &known.transcript, &transcript, &extent)? {
            valid = true;
            break;
        }
    }
    let packed = Fact {
        operation: spec.callee,
        output,
        seed,
        transcript,
        count,
        width: spec.width,
        packed_stride: Some(stride),
    };
    if valid {
        retain_advanced(&mut path, &[packed])?;
        Ok(vec![(path, true)])
    } else {
        let mut holds = path.clone();
        retain_advanced(&mut holds, &[packed])?;
        Ok(vec![(holds, true), (path, false)])
    }
}

fn stride(bits: u8) -> Check<u64> {
    match bits {
        8 | 16 | 32 | 64 => Ok(u64::from(bits / 8)),
        _ => Err(OUTSIDE.into()),
    }
}

fn equality_bounds(
    path: &Path,
    first: &Linear,
    second: &Linear,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    let difference = first.clone().sub(second.clone())?;
    record_goal(roots, &path.facts, difference.clone())?;
    record_goal(roots, &path.facts, difference.scale(-1)?)
}

fn trailer_bounds(
    path: &Path,
    value: &Linear,
    width: u8,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    if !(1..=8).contains(&width) {
        return Err(OUTSIDE.into());
    }
    let maximum = Linear::constant((1_i128 << (8 * width)) - 1);
    record_goal(roots, &path.facts, value.clone())?;
    record_goal(roots, &path.facts, maximum.sub(value.clone())?)
}

fn encoded_seed(path: &Path, output: &Span, seed: &Span, stride: u64) -> Check<bool> {
    if fold_prefix::encodes(
        path,
        (output.origin, &output.start),
        (seed.origin, &seed.start),
        &seed.length,
        stride,
    )? {
        return Ok(true);
    }
    let mut count = None;
    for length in 0..=super::LITERAL_LIMIT {
        if windows::direct_equality(path, &seed.length, &Linear::constant(length as i128))? {
            count = Some(length);
            break;
        }
    }
    let Some(count) = count else {
        return Ok(false);
    };
    for cell in 0..count {
        let index = seed.start.clone().add(Linear::constant(cell as i128))?;
        let byte = output
            .start
            .clone()
            .add(Linear::constant(cell as i128 * i128::from(stride)))?;
        let Some(expected) = super::initialized_cell(path, seed.origin, &index)
            .or_else(|| path.reads.get(&(seed.origin, index)))
        else {
            return Ok(false);
        };
        if !fold::encoded_cell(path, output.origin, &byte, (stride, 256, 0), expected)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_packed(path: &Path, known: &Fact, output: &Span, stride: u64) -> Check<bool> {
    if known.packed_stride.is_some() {
        return Ok(false);
    }
    fold_prefix::encodes(
        path,
        (output.origin, &output.start),
        (known.output.origin, &known.output.start),
        &known.seed.length,
        stride,
    )
}

fn matches_packed(
    path: &Path,
    known: &Fact,
    spec: &BlockHistorySpec,
    seed: &Span,
    output: &Span,
    count: &Linear,
    stride: u64,
) -> Check<bool> {
    Ok(known.operation == spec.callee
        && known.width == spec.width
        && known.seed.same(path, seed)?
        && windows::direct_equality(path, &known.count, count)?
        && is_packed(path, known, output, stride)?)
}

fn current_value(path: &Path, origin: usize, at: &Linear, wanted: &Linear) -> Check<bool> {
    for ((backing, index), value) in &path.reads {
        if *backing == origin
            && windows::direct_equality(path, index, at)?
            && windows::direct_equality(path, value, wanted)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn seed_matches(path: &Path, seed: &Span, expected: &[u64]) -> Check<bool> {
    if !windows::direct_equality(
        path,
        &seed.length,
        &Linear::constant(expected.len() as i128),
    )? {
        return Ok(false);
    }
    for (ordinal, word) in expected.iter().enumerate() {
        let word = Linear::constant(i128::from(*word));
        if let Some(initial) = literal_cell(path, seed, ordinal)
            && windows::direct_equality(path, initial, &word)?
        {
            continue;
        }
        let offset = seed.start.clone().add(Linear::constant(ordinal as i128))?;
        if !current_value(path, seed.origin, &offset, &word)? {
            return Ok(false);
        }
    }
    Ok(true)
}

struct Padding<'a> {
    message: &'a Span,
    extent: &'a Linear,
    delimiter: u8,
    trailer: u8,
    value: &'a Linear,
}

fn padding_matches(
    path: &Path,
    known: &Fact,
    spec: &Padding<'_>,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    let Some(last) = &known.transcript.last else {
        return Ok(false);
    };
    let first = &known.transcript.first;
    if !position_equal(path, first, spec.message)? {
        return Ok(false);
    }
    let total = known.transcript.length()?;
    if !windows::direct_equality(path, spec.extent, &total)? {
        return Ok(false);
    }
    let tail = spec.message.length.clone().sub(first.length.clone())?;
    let message_tail = spec.message.start.clone().add(first.length.clone())?;
    let marker = last.start.clone().add(tail.clone())?;
    let zeros = marker.clone().add(Linear::constant(1))?;
    let trailer_count = Linear::constant(i128::from(spec.trailer));
    let trailer = last
        .start
        .clone()
        .add(last.length.clone())?
        .sub(trailer_count)?;
    let zero_extent = trailer.clone().sub(zeros.clone())?;
    let empty_tail = windows::direct_equality(path, &tail, &Linear::constant(0))?;
    if (!empty_tail
        && !windows::current_windows_equal(
            path,
            (last.origin, &last.start),
            (spec.message.origin, &message_tail),
            &tail,
        )?)
        || !current_value(
            path,
            last.origin,
            &marker,
            &Linear::constant(i128::from(spec.delimiter)),
        )?
        || !prefixes::known_zero(path, last.origin, &zeros, &zero_extent)?
        || !fold::encoded_cell(
            path,
            last.origin,
            &trailer,
            (u64::from(spec.trailer), 256, 0),
            spec.value,
        )?
    {
        return Ok(false);
    }
    record_goal(roots, &path.facts, tail)?;
    record_goal(roots, &path.facts, zero_extent)?;
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn check_padded(
    path: &mut Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
    spec: &BlockHistorySpec,
    seed: &Span,
    output: &Span,
    stride: u64,
    padding: &HistoryPaddingSpec,
    count: &Linear,
    extent: &Linear,
) -> Check<bool> {
    let message = current_window(&padding.message, path, entry, remaining, roots)?;
    let padded = evaluate_term(&padding.padded_length, path, entry, false, remaining, roots)?;
    let value = evaluate_term(&padding.value, path, entry, false, remaining, roots)?;
    let wanted = Padding {
        message: &message,
        extent: &padded,
        delimiter: padding.delimiter,
        trailer: padding.trailer_bytes,
        value: &value,
    };
    equality_bounds(path, &padded, extent, roots)?;
    trailer_bounds(path, &value, padding.trailer_bytes, roots)?;
    for known in &path.histories {
        if matches_packed(path, known, spec, seed, output, count, stride)?
            && padding_matches(path, known, &wanted, roots)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.digests
        .retain(|fact| !fact.message.touches(origin) && fact.digest.origin != origin);
}

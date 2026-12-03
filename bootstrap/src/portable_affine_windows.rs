// Copyright Bret Taylor

//! Exact relations between byte views. Bounds and arithmetic leaves are
//! checked in the same environment as the executable indexed operations.

use super::{
    Check, Conditions, Judgment, Key, LITERAL_ORIGIN, OUTSIDE, Path, Slice, Value, evaluate_term,
    record_goal, regions, slot_value, stable_file,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{Predicate, ProofSequence},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct EqualWindow {
    first: WindowPosition,
    second: WindowPosition,
    count: Linear,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct WindowPosition {
    origin: usize,
    entry: bool,
    offset: Linear,
}

const SNAPSHOT_WRITES: usize = 16;

#[derive(Clone)]
pub(super) struct WriteWindow {
    pub(super) origin: usize,
    pub(super) offset: Linear,
    pub(super) count: Linear,
}

/// Facts invalidated by the declared write scope can still follow from a
/// narrower postcondition that equates the carrying bytes to call entry.
pub(super) struct CallFacts {
    writes_before: Option<usize>,
    histories: Vec<super::history::Fact>,
    windows: Vec<EqualWindow>,
    patterns: Vec<super::byte_pattern::Fact>,
    folds: Vec<super::fold::Fold>,
    fold_prefixes: Vec<super::fold_prefix::Fact>,
}

impl CallFacts {
    pub(super) fn capture(path: &Path) -> Option<Self> {
        if path.windows.is_empty()
            && path.byte_patterns.is_empty()
            && path.folds.is_empty()
            && path.fold_prefixes.is_empty()
            && path.histories.is_empty()
        {
            return None;
        }
        Some(Self {
            writes_before: path.frame_writes.as_ref().map(Vec::len),
            histories: path.histories.clone(),
            windows: path.windows.clone(),
            patterns: path.byte_patterns.clone(),
            folds: path.folds.clone(),
            fold_prefixes: path.fold_prefixes.clone(),
        })
    }

    pub(super) fn restore(&self, path: &mut Path) -> Check<()> {
        for fact in &self.histories {
            fact.restore_packed(path, self.writes_before)?;
        }
        for fact in &self.fold_prefixes {
            fact.restore_after_call(path, self.writes_before)?;
        }
        for fact in &self.folds {
            if !path.folds.contains(fact)
                && call_preserves_range(path, fact.origin, &fact.start, &fact.count)?
            {
                if path.folds.len() >= 16 {
                    return Err("portable fold fact budget exhausted".into());
                }
                path.folds.push(fact.clone());
            }
        }
        for fact in &self.patterns {
            if !path.byte_patterns.contains(fact)
                && fact.preserved_after_call(path, self.writes_before)?
            {
                super::byte_pattern::keep(path, fact.clone())?;
            }
        }
        // Restore window relations only after checking their old premises
        // against freshly admitted frame evidence.
        let mut restored = Vec::new();
        for fact in &self.windows {
            if !path.windows.contains(fact)
                && self.position_preserved(path, &fact.first, &fact.count)?
                && self.position_preserved(path, &fact.second, &fact.count)?
            {
                restored.push(fact.clone());
            }
        }
        path.windows.extend(restored);
        Ok(())
    }

    fn position_preserved(
        &self,
        path: &Path,
        point: &WindowPosition,
        count: &Linear,
    ) -> Check<bool> {
        if point.entry {
            return Ok(true);
        }
        preserved_after_call(path, self.writes_before, point.origin, &point.offset, count)
    }
}

pub(super) fn preserved_after_call(
    path: &Path,
    writes_before: Option<usize>,
    origin: usize,
    offset: &Linear,
    count: &Linear,
) -> Check<bool> {
    if super::capture::is_origin(origin) || path.immutable_slices.contains(&origin) {
        return Ok(true);
    }
    if origin >= LITERAL_ORIGIN {
        return Ok(false);
    }
    if call_preserves_range(path, origin, offset, count)? {
        return Ok(true);
    }
    let Some(writes_before) = writes_before else {
        return Ok(false);
    };
    let Some(writes) = path
        .frame_writes
        .as_ref()
        .and_then(|writes| writes.get(writes_before..))
    else {
        return Ok(false);
    };
    let point = WindowPosition {
        origin,
        entry: false,
        offset: offset.clone(),
    };
    let previous = WindowPosition {
        entry: true,
        ..point.clone()
    };
    for write in writes {
        if origin == write.origin && !disjoint_range(path, write, offset, count)? {
            return contained_window(path, &point, &previous, count);
        }
    }
    Ok(true)
}

impl EqualWindow {
    fn touches(&self, origin: usize) -> bool {
        (self.first.origin == origin && !self.first.entry)
            || (self.second.origin == origin && !self.second.entry)
    }

    fn is_entry_frame(&self) -> bool {
        self.first.origin == self.second.origin && self.first.entry != self.second.entry
    }
}

pub(super) fn observe_file(path: &mut Path, destination: Slice, offset: Linear, count: Linear) {
    path.windows.push(EqualWindow {
        first: WindowPosition {
            origin: destination.origin,
            entry: false,
            offset: destination.offset,
        },
        second: WindowPosition {
            origin: stable_file::IMAGE_ORIGIN,
            entry: false,
            offset,
        },
        count,
    });
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.fixed_record_cells.remove(&origin);
    super::row_prefix::change(path, origin, None);
    path.uniform_arrays.remove(&origin);
    super::history::forget(path, origin);
    super::prefixes::forget(path, origin);
    super::byte_pattern::forget(path, origin);
    super::deferred_bytes::forget(path, origin);
    regions::mark_write(path, origin);
    if origin < LITERAL_ORIGIN {
        path.has_written = true;
        path.frame_writes = None;
    }
    path.windows.retain(|window| !window.touches(origin));
    path.folds.retain(|fold| fold.origin != origin);
    super::fold_prefix::forget(path, origin);
    path.reads.retain(|(source, _), _| *source != origin);
}

fn remember_write(path: &mut Path, write: WriteWindow) {
    if path.row_changes.is_some() {
        super::row_prefix::change(path, write.origin, Some(write.clone()));
    }
    regions::mark_write(path, write.origin);
    if write.origin >= LITERAL_ORIGIN {
        return;
    }
    path.has_written = true;
    if let Some(writes) = &mut path.frame_writes {
        if writes.len() == SNAPSHOT_WRITES {
            path.frame_writes = None;
        } else {
            writes.push(write);
        }
    }
}

// The checked exclusive view bounds every write performed by the callee.
pub(super) fn forget_view(path: &mut Path, slice: Slice) -> Check<()> {
    path.heap_edges.retain(|fact| fact.origin != slice.origin);
    let write = WriteWindow {
        origin: slice.origin,
        offset: slice.offset,
        count: slice.length,
    };
    let tracks_uniform_memory = super::prefixes::tracks_writable_backing(path, write.origin);
    path.uniform_arrays.remove(&write.origin);
    super::history::forget(path, write.origin);
    super::prefixes::write(path, &write)?;
    super::fold_prefix::write(path, &write)?;
    super::byte_pattern::forget_range(path, &write)?;
    super::deferred_bytes::forget(path, write.origin);
    for window in std::mem::take(&mut path.windows) {
        let mut keep = true;
        for position in [&window.first, &window.second] {
            if position.origin == write.origin && !position.entry {
                keep &= if tracks_uniform_memory {
                    proved_disjoint_range(path, &write, &position.offset, &window.count)?
                } else {
                    disjoint_range(path, &write, &position.offset, &window.count)?
                };
            }
        }
        if keep {
            path.windows.push(window);
        }
    }
    if tracks_uniform_memory {
        for ((origin, observed), value) in std::mem::take(&mut path.reads) {
            if origin != write.origin
                || proved_disjoint_range(path, &write, &observed, &Linear::constant(1))?
            {
                path.reads.insert((origin, observed), value);
            }
        }
    } else {
        path.reads.retain(|(source, _), _| *source != write.origin);
    }
    path.folds.retain(|fold| fold.origin != write.origin);
    remember_write(path, write);
    Ok(())
}

pub(super) fn mark_record_write(path: &mut Path, origin: usize, index: &Linear) {
    remember_write(
        path,
        WriteWindow {
            origin,
            offset: index.clone(),
            count: Linear::constant(1),
        },
    );
}

pub(super) fn separate_points(path: &Path, first: &Linear, second: &Linear) -> Check<bool> {
    let write = WriteWindow {
        origin: 0,
        offset: first.clone(),
        count: Linear::constant(1),
    };
    disjoint_range(path, &write, second, &Linear::constant(1))
}

pub(super) fn initialized_ends(path: &Path, origin: usize) -> Check<BTreeSet<Linear>> {
    let mut ends = BTreeSet::new();
    for window in &path.windows {
        for point in [&window.first, &window.second] {
            if point.origin == origin && !point.entry {
                ends.insert(point.offset.clone().add(window.count.clone())?);
            }
        }
    }
    Ok(ends)
}

pub(super) fn store(path: &mut Path, origin: usize, index: &Linear, value: &Linear) -> Check<()> {
    path.heap_edges.retain(|fact| fact.origin != origin);
    let write = WriteWindow {
        origin,
        offset: index.clone(),
        count: Linear::constant(1),
    };
    path.uniform_arrays.remove(&write.origin);
    super::history::forget(path, write.origin);
    super::prefixes::write(path, &write)?;
    super::fold_prefix::write(path, &write)?;
    super::byte_pattern::forget_range(path, &write)?;
    super::deferred_bytes::forget(path, write.origin);
    for ((source, observed), byte) in std::mem::take(&mut path.reads) {
        if source != origin || disjoint_range(path, &write, &observed, &Linear::constant(1))? {
            path.reads.insert((source, observed), byte);
        }
    }
    path.reads.insert((origin, index.clone()), value.clone());
    for fold in std::mem::take(&mut path.folds) {
        if fold.origin != origin || disjoint_range(path, &write, &fold.start, &fold.count)? {
            path.folds.push(fold);
        }
    }
    for window in std::mem::take(&mut path.windows) {
        if !window.touches(origin) {
            path.windows.push(window);
            continue;
        }
        if window.is_entry_frame() {
            let (current, entry) = if window.first.entry {
                (&window.second, &window.first)
            } else {
                (&window.first, &window.second)
            };
            let mut keep = disjoint_range(path, &write, &current.offset, &window.count)?;
            if !keep {
                let after = index
                    .clone()
                    .sub(current.offset.clone())?
                    .sub(window.count.clone())?;
                keep = nonnegative_sum(path, &after);
            }
            if path.storage_origin == Some(origin) {
                let end = current.offset.clone().add(window.count.clone())?;
                if window_bound(path, &index.clone().sub(end)?)?
                    || window_bound(
                        path,
                        &current
                            .offset
                            .clone()
                            .sub(index.clone())?
                            .sub(Linear::constant(1))?,
                    )?
                {
                    keep = true;
                }
                let entry_end = entry.offset.clone().add(window.count.clone())?;
                if direct_equality(
                    path,
                    index,
                    &current.offset.clone().add(window.count.clone())?,
                )? && let Some(prior) = path.entry_reads.get(&(entry.origin, entry_end))
                    && direct_equality(path, value, prior)?
                {
                    path.windows.push(EqualWindow {
                        count: window.count.clone().add(Linear::constant(1))?,
                        ..window.clone()
                    });
                }
            }
            if keep {
                path.windows.push(window);
            }
            continue;
        }
        let (destination, source) = match (
            window.first.origin == origin,
            window.second.origin == origin,
        ) {
            (true, false) => (&window.first, &window.second),
            (false, true) => (&window.second, &window.first),
            (true, true) => {
                // Both views describe the current bytes. Preserve their equality
                // only when this store is outside both windows, even if the
                // windows overlap each other.
                if proved_disjoint_range(path, &write, &window.first.offset, &window.count)?
                    && proved_disjoint_range(path, &write, &window.second.offset, &window.count)?
                {
                    path.windows.push(window);
                }
                continue;
            }
            (false, false) => {
                path.windows.push(window);
                continue;
            }
        };
        let end = destination.offset.clone().add(window.count.clone())?;
        if direct_equality(path, index, &end)? {
            let at = source.offset.clone().add(window.count.clone())?;
            if !source.entry
                && let Some(observed) = path.reads.get(&(source.origin, at))
                && direct_equality(path, value, observed)?
            {
                path.windows.push(EqualWindow {
                    count: window.count.clone().add(Linear::constant(1))?,
                    ..window.clone()
                });
            }
            path.windows.push(window);
        }
    }
    remember_write(path, write);
    Ok(())
}

pub(super) fn unchanged(path: Path, slice: &Slice) -> Check<Conditions> {
    if slice.origin < LITERAL_ORIGIN && slice.element == Ty::Unsigned(8) && slice.mutable {
        let before = WindowPosition {
            origin: slice.origin,
            entry: true,
            offset: slice.offset.clone(),
        };
        if !path.source_frames
            && path
                .call_entry_writes
                .as_ref()
                .zip(path.frame_writes.as_ref())
                .is_some_and(|(entry, current)| entry.len() == current.len())
        {
            return Ok(vec![(path, true)]);
        }
        if path.source_frames || call_entry_matches(&path, &before, &slice.length)? {
            let current = WindowPosition {
                entry: false,
                ..before.clone()
            };
            let window = EqualWindow {
                first: current,
                second: before,
                count: slice.length.clone(),
            };
            return window_conditions(path, window);
        }
    }
    if slice.origin >= LITERAL_ORIGIN || slice.mutable && path.has_written {
        if !path.source_frames {
            // A checked call may constrain truth without establishing a frame
            // relative to the caller's own entry.
            return Ok(vec![(path.clone(), true), (path, false)]);
        }
        return Err(OUTSIDE.into());
    }
    Ok(vec![(path, true)])
}

pub(super) fn evaluate(
    predicate: &Predicate,
    path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    evaluate_window(predicate, path, entry, old, false, remaining, roots)
}

/// A positive equality in a separately checked postcondition also
/// establishes that each operand denotes an in-bounds byte window.
pub(super) fn assume(
    predicate: &Predicate,
    path: Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    Ok(
        evaluate_window(predicate, path, entry, false, true, remaining, roots)?
            .into_iter()
            .filter_map(|(path, holds)| holds.then_some(path))
            .collect(),
    )
}

fn evaluate_window(
    predicate: &Predicate,
    mut path: Path,
    entry: &[Value],
    old: bool,
    assumed: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let Predicate::SameBytes {
        destination,
        at,
        source,
        offset,
        count,
    } = predicate
    else {
        return Err(OUTSIDE.into());
    };
    let (destination, destination_entry) = view(*destination, &path, entry, old)?;
    let (source, source_entry) = view(*source, &path, entry, old)?;
    let at = evaluate_term(at, &mut path, entry, old, remaining, roots)?;
    let offset = evaluate_term(offset, &mut path, entry, old, remaining, roots)?;
    let count = evaluate_term(count, &mut path, entry, old, remaining, roots)?;
    let destination_extent = destination
        .length
        .clone()
        .sub(at.clone())?
        .sub(count.clone())?;
    let source_extent = source
        .length
        .clone()
        .sub(offset.clone())?
        .sub(count.clone())?;
    for bound in [&at, &offset, &count, &destination_extent, &source_extent] {
        if assumed {
            let Some(accepted) = path.fact(bound.clone())? else {
                return Ok(Vec::new());
            };
            path = accepted;
        } else {
            record_goal(roots, &path.facts, bound.clone())?;
        }
    }
    if destination_entry && source_entry && destination.origin != source.origin {
        return Err(OUTSIDE.into());
    }
    let mut first = WindowPosition {
        origin: destination.origin,
        entry: destination_entry,
        offset: destination.offset.add(at)?,
    };
    let mut second = WindowPosition {
        origin: source.origin,
        entry: source_entry,
        offset: source.offset.add(offset)?,
    };
    if !path.source_frames
        && (!call_entry_matches(&path, &first, &count)?
            || !call_entry_matches(&path, &second, &count)?)
    {
        if path.call_preserved_ranges.is_none()
            || first.entry == second.entry
            || first.origin != second.origin
            || !direct_equality(&path, &first.offset, &second.offset)?
        {
            return Err(OUTSIDE.into());
        }
        if call_preserves_range(&path, first.origin, &first.offset, &count)? {
            return Ok(vec![(path, true)]);
        }
        // This postcondition compares with this call's own entry. The
        // equality can restore current facts without mentioning caller entry.
        let mut accepted = path.clone();
        let spans = accepted.call_preserved_ranges.as_mut().ok_or(OUTSIDE)?;
        if spans.len() == SNAPSHOT_WRITES {
            return Err("checked call frame exceeds its range budget".into());
        }
        spans.push(WriteWindow {
            origin: first.origin,
            offset: first.offset,
            count,
        });
        return Ok(vec![(accepted, true), (path, false)]);
    }
    if first > second {
        std::mem::swap(&mut first, &mut second);
    }
    let window = EqualWindow {
        first,
        second,
        count,
    };
    if window.is_entry_frame()
        && path.storage_origin != Some(window.first.origin)
        && !direct_equality(&path, &window.first.offset, &window.second.offset)?
    {
        return Err(OUTSIDE.into());
    }
    window_conditions(path, window)
}

fn entry_frame(origin: usize, offset: Linear, count: Linear) -> EqualWindow {
    let current = WindowPosition {
        origin,
        entry: false,
        offset,
    };
    let entry = WindowPosition {
        entry: true,
        ..current.clone()
    };
    EqualWindow {
        first: current,
        second: entry,
        count,
    }
}

pub(super) fn word_frame_known(
    path: &Path,
    origin: usize,
    offset: &Linear,
    count: &Linear,
) -> Check<bool> {
    let window = entry_frame(origin, offset.clone(), count.clone());
    if contained_window(path, &window.first, &window.second, count)? {
        return Ok(true);
    }
    let Some(writes) = &path.frame_writes else {
        return Ok(false);
    };
    for write in writes {
        if write.origin == origin && !disjoint_range(path, write, offset, count)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn word_call_frame(
    path: Path,
    origin: usize,
    offset: Linear,
    count: Linear,
) -> Check<Conditions> {
    let mut preserved = path.clone();
    let frame = entry_frame(origin, offset.clone(), count.clone());
    if call_entry_matches(&path, &frame.second, &count)? {
        preserved.windows.push(frame);
    }
    let ranges = preserved.call_preserved_ranges.as_mut().ok_or(OUTSIDE)?;
    if ranges.len() == SNAPSHOT_WRITES {
        return Err("checked call frame exceeds its range budget".into());
    }
    ranges.push(WriteWindow {
        origin,
        offset,
        count,
    });
    Ok(vec![(preserved, true), (path, false)])
}

fn window_conditions(mut path: Path, window: EqualWindow) -> Check<Conditions> {
    match established(&path, &window)? {
        WindowProof::Known => return Ok(vec![(path, true)]),
        WindowProof::Derived => {
            path.windows.push(window);
            return Ok(vec![(path, true)]);
        }
        WindowProof::Unknown => {}
    }
    let mut equal = path.clone();
    equal.windows.push(window);
    Ok(vec![(equal, true), (path, false)])
}

pub(super) fn view(
    sequence: ProofSequence,
    path: &Path,
    entry: &[Value],
    old: bool,
) -> Check<(Slice, bool)> {
    let snapshot = old || sequence.old;
    if let Some(slot) = sequence.capture {
        if snapshot
            || sequence.file_image
            || sequence.storage
            || sequence.region_offset.is_some()
            || sequence.inline_bytes.is_some()
        {
            return Err(OUTSIDE.into());
        }
        return Ok((super::capture::body_view(path, slot)?, false));
    }
    if sequence.region_offset.is_some() && !(sequence.storage || sequence.inline_bytes.is_some()) {
        return Err(OUTSIDE.into());
    }
    if sequence.file_image {
        if snapshot {
            return Err(OUTSIDE.into());
        }
        return Ok((stable_file::image(path, sequence.local)?, false));
    }
    let value = slot_value(sequence.local, path, entry, snapshot)?;
    if let Some(length) = sequence.inline_bytes {
        let slice = value.inline_bytes(sequence.region_offset.ok_or(OUTSIDE)?, length)?;
        let snapshot = slice.mutable && snapshot;
        return Ok((slice, snapshot));
    }
    if sequence.storage {
        return Ok((value.storage_at(sequence.region_offset)?.view(), snapshot));
    }
    if let Value::Region(region) = value {
        return Ok((regions::view(path, &region, false, snapshot)?, false));
    }
    let slice = value.slice()?;
    if slice.element != Ty::Unsigned(8) {
        return Err(OUTSIDE.into());
    }
    let snapshot = slice.mutable && snapshot;
    Ok((slice, snapshot))
}

pub(super) fn entry_byte_matches_call(path: &Path, origin: usize, offset: &Linear) -> Check<bool> {
    let position = WindowPosition {
        origin,
        entry: true,
        offset: offset.clone(),
    };
    call_entry_matches(path, &position, &Linear::constant(1))
}

pub(super) fn entry_byte_preserved(path: &Path, origin: usize, offset: &Linear) -> Check<bool> {
    let Some(writes) = &path.frame_writes else {
        return Ok(false);
    };
    for write in writes {
        if write.origin == origin && !disjoint_range(path, write, offset, &Linear::constant(1))? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn call_preserves_range(
    path: &Path,
    origin: usize,
    offset: &Linear,
    count: &Linear,
) -> Check<bool> {
    let Some(frames) = &path.call_preserved_ranges else {
        return Ok(false);
    };
    for frame in frames.iter().filter(|frame| frame.origin == origin) {
        let start = offset.clone().sub(frame.offset.clone())?;
        let remaining = frame.count.clone().sub(start.clone())?.sub(count.clone())?;
        if call_frame_bound(path, &start)? && call_frame_bound(path, &remaining)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn call_frame_bound(path: &Path, bound: &Linear) -> Check<bool> {
    if window_bound(path, bound)? {
        return Ok(true);
    }
    for equality in path.facts.iter().filter(|row| row.terms.len() == 1) {
        let Some((&symbol, &1)) = equality.terms.first_key_value() else {
            continue;
        };
        let Some(&factor) = bound.terms.get(&symbol) else {
            continue;
        };
        if path.facts.contains(&equality.clone().scale(-1)?) {
            let reduced = bound.clone().sub(equality.clone().scale(factor)?)?;
            if window_bound(path, &reduced)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn call_entry_matches(path: &Path, point: &WindowPosition, count: &Linear) -> Check<bool> {
    if !point.entry || direct_equality(path, count, &Linear::constant(0))? {
        return Ok(true);
    }
    let Some(writes) = &path.call_entry_writes else {
        return Ok(false);
    };
    for write in writes {
        if write.origin == point.origin
            && !separation_bounds(write, &point.offset, count)?
                .iter()
                .any(|bound| {
                    bound.terms.is_empty() && bound.constant >= 0
                        || path.facts.iter().any(|fact| {
                            fact.terms == bound.terms && fact.constant <= bound.constant
                        })
                })
        {
            return Ok(false);
        }
    }
    Ok(true)
}

// A store after a snapshot frame is disjoint when all terms of the
// distance from its end are nonnegative on this path.
fn nonnegative_sum(path: &Path, row: &Linear) -> bool {
    row.constant >= 0
        && row.terms.len() > 1
        && row
            .terms
            .iter()
            .all(|(symbol, scale)| *scale > 0 && path.facts.contains(&Linear::symbol(*symbol)))
}

pub(super) fn disjoint_range(
    path: &Path,
    write: &WriteWindow,
    start: &Linear,
    count: &Linear,
) -> Check<bool> {
    Ok(separation_bounds(write, start, count)?
        .iter()
        .any(|row| row.terms.is_empty() && row.constant >= 0 || path.facts.contains(row)))
}

fn proved_disjoint_range(
    path: &Path,
    write: &WriteWindow,
    start: &Linear,
    count: &Linear,
) -> Check<bool> {
    Ok(separation_bounds(write, start, count)?
        .iter()
        .any(|row| super::known_inequality(&path.facts, row)))
}

fn separation_bounds(write: &WriteWindow, start: &Linear, count: &Linear) -> Check<[Linear; 2]> {
    let before = start
        .clone()
        .sub(write.offset.clone())?
        .sub(write.count.clone())?;
    let after = write
        .offset
        .clone()
        .sub(start.clone())?
        .sub(count.clone())?;
    Ok([before, after])
}

pub(super) fn direct_equality(path: &Path, first: &Linear, second: &Linear) -> Check<bool> {
    if first == second {
        return Ok(true);
    }
    let difference = first.clone().sub(second.clone())?;
    Ok(path.facts.contains(&difference) && path.facts.contains(&difference.scale(-1)?))
}

pub(super) fn known_window(
    path: &Path,
    first: (usize, bool, &Linear),
    second: (usize, bool, &Linear),
    count: &Linear,
) -> Check<bool> {
    let position = |point: (usize, bool, &Linear)| WindowPosition {
        origin: point.0,
        entry: point.1,
        offset: point.2.clone(),
    };
    let (mut first, mut second) = (position(first), position(second));
    if first > second {
        std::mem::swap(&mut first, &mut second);
    }
    let window = EqualWindow {
        first,
        second,
        count: count.clone(),
    };
    Ok(!matches!(established(path, &window)?, WindowProof::Unknown))
}

pub(super) fn current_windows_equal(
    path: &Path,
    left: (usize, &Linear),
    right: (usize, &Linear),
    count: &Linear,
) -> Check<bool> {
    for known in &path.windows {
        if known.first.entry || known.second.entry || !direct_equality(path, &known.count, count)? {
            continue;
        }
        let matches = |point: &WindowPosition, request: (usize, &Linear)| -> Check<bool> {
            Ok(point.origin == request.0 && direct_equality(path, &point.offset, request.1)?)
        };
        if matches(&known.first, left)? && matches(&known.second, right)?
            || matches(&known.first, right)? && matches(&known.second, left)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn window_bound(path: &Path, goal: &Linear) -> Check<bool> {
    if super::known_inequality(&path.facts, goal) {
        return Ok(true);
    }
    if super::byte_pattern::window_bound(path, goal)? {
        return Ok(true);
    }
    // A checked cursor may have a three-term update equality, for
    // example next = start + copied. Cancel a paired equality from a
    // relative window bound and then check the smaller inequality.
    for equality in path.facts.iter().filter(|row| row.terms.len() >= 3) {
        if !equality
            .terms
            .iter()
            .any(|(id, sign)| goal.terms.get(id) == Some(sign))
        {
            continue;
        }
        let simplified = goal.clone().sub(equality.clone())?;
        if simplified.terms.len() < goal.terms.len()
            && super::known_inequality(&path.facts, &simplified)
            && path.facts.contains(&equality.clone().scale(-1)?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn relative_window(
    path: &Path,
    point: &WindowPosition,
    known: &WindowPosition,
    known_count: &Linear,
    count: &Linear,
) -> Check<Option<Linear>> {
    if point.origin != known.origin || point.entry != known.entry {
        return Ok(None);
    }
    let offset = point.offset.clone().sub(known.offset.clone())?;
    let remaining = known_count
        .clone()
        .sub(offset.clone())?
        .sub(count.clone())?;
    let fits = |goal: &Linear| -> Check<bool> {
        if window_bound(path, goal)? {
            return Ok(true);
        }
        if !super::capture::is_origin(point.origin) {
            return Ok(false);
        }
        for fact in path
            .facts
            .iter()
            .filter(|fact| fact.constant == goal.constant)
        {
            if composed_symbol_equality(path, goal, fact)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    if fits(&offset)? && fits(&remaining)? {
        Ok(Some(offset))
    } else {
        Ok(None)
    }
}

/// Read an immutable byte through a checked equal current window. An
/// existing symbolic observation can be refined to its earlier representative.
pub(super) fn read_byte(
    path: &Path,
    origin: usize,
    index: &Linear,
    mut observed: Option<Linear>,
) -> Check<Option<Linear>> {
    let point = WindowPosition {
        origin,
        entry: false,
        offset: index.clone(),
    };
    let count = Linear::constant(1);
    let observation_rank = |value: &Linear| {
        if value.terms.is_empty() {
            (0, 0, value.constant)
        } else if value.constant == 0
            && value.terms.len() == 1
            && let Some((&symbol, &1)) = value.terms.first_key_value()
        {
            (1, symbol, 0)
        } else {
            (2, 0, 0)
        }
    };
    for window in &path.windows {
        for (a, b) in [
            (&window.first, &window.second),
            (&window.second, &window.first),
        ] {
            if a.entry || b.entry {
                continue;
            }
            if let Some(offset) = relative_window(path, &point, a, &window.count, &count)? {
                let counterpart = b.offset.clone().add(offset)?;
                for ((other_origin, other_index), value) in &path.reads {
                    if *other_origin != b.origin
                        || observed
                            .as_ref()
                            .is_some_and(|prior| observation_rank(prior) <= observation_rank(value))
                    {
                        continue;
                    }
                    let difference = counterpart.clone().sub(other_index.clone())?;
                    if window_bound(path, &difference)?
                        && window_bound(path, &difference.scale(-1)?)?
                    {
                        observed = Some(value.clone());
                    }
                }
            }
        }
    }
    Ok(observed)
}

fn corresponding_window(
    path: &Path,
    from: &WindowPosition,
    to: &WindowPosition,
    count: &Linear,
    span: &EqualWindow,
) -> Check<bool> {
    for (a, b) in [(&span.first, &span.second), (&span.second, &span.first)] {
        if to.origin != b.origin || to.entry != b.entry {
            continue;
        }
        if let Some(offset) = relative_window(path, from, a, &span.count, count)? {
            let delta = b.offset.clone().add(offset)?.sub(to.offset.clone())?;
            if window_bound(path, &delta)? && window_bound(path, &delta.scale(-1)?)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn contained_window(
    path: &Path,
    from: &WindowPosition,
    to: &WindowPosition,
    count: &Linear,
) -> Check<bool> {
    if direct_equality(path, count, &Linear::constant(0))?
        || from.origin == to.origin
            && from.entry == to.entry
            && direct_equality(path, &from.offset, &to.offset)?
    {
        return Ok(true);
    }
    for span in &path.windows {
        if corresponding_window(path, from, to, count, span)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// Capture bytes are immutable evidence, with the two exact contents from
// its source expression. A new binding never repurposes an old origin.
pub(super) fn capture_component(
    path: &mut Path,
    capture: usize,
    start: Linear,
    item: super::history::Span,
) {
    let first = WindowPosition {
        origin: capture,
        entry: false,
        offset: start,
    };
    let second = WindowPosition {
        origin: item.origin,
        entry: false,
        offset: item.start,
    };
    let (first, second) = if first < second {
        (first, second)
    } else {
        (second, first)
    };
    path.windows.push(EqualWindow {
        first,
        second,
        count: item.length,
    });
}

pub(super) fn pattern_ranges_equal(
    path: &Path,
    left: (usize, &Linear),
    right: (usize, &Linear),
    count: &Linear,
) -> Check<bool> {
    let left = WindowPosition {
        origin: left.0,
        offset: left.1.clone(),
        entry: false,
    };
    let right = WindowPosition {
        origin: right.0,
        offset: right.1.clone(),
        entry: false,
    };
    contained_window(path, &left, &right, count)
}

// Follow at most one intermediate checked byte view. Both edges
// cover the same count at the computed positions.
fn connected_window(
    path: &Path,
    from: &WindowPosition,
    to: &WindowPosition,
    count: &Linear,
) -> Check<bool> {
    if contained_window(path, from, to, count)? {
        return Ok(true);
    }
    for span in &path.windows {
        for (a, b) in [(&span.first, &span.second), (&span.second, &span.first)] {
            if a.entry || b.entry {
                continue;
            }
            if let Some(offset) = relative_window(path, from, a, &span.count, count)? {
                let middle = WindowPosition {
                    offset: b.offset.clone().add(offset)?,
                    ..b.clone()
                };
                if contained_window(path, &middle, to, count)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

// A single exact split joins a checked prefix and an adjacent suffix.
// The suffix can reach its counterpart through a checked copy window.
fn composed_window(path: &Path, wanted: &EqualWindow) -> Check<bool> {
    if connected_window(path, &wanted.first, &wanted.second, &wanted.count)? {
        return Ok(true);
    }
    for span in &path.windows {
        for (a, b) in [(&span.first, &span.second), (&span.second, &span.first)] {
            if a.entry
                || b.entry
                || wanted.first.origin != a.origin
                || wanted.second.origin != b.origin
                || !direct_equality(path, &wanted.first.offset, &a.offset)?
                || !direct_equality(path, &wanted.second.offset, &b.offset)?
            {
                continue;
            }
            let remainder = wanted.count.clone().sub(span.count.clone())?;
            if !window_bound(path, &remainder)? {
                continue;
            }
            let left = WindowPosition {
                offset: a.offset.clone().add(span.count.clone())?,
                ..a.clone()
            };
            let right = WindowPosition {
                offset: b.offset.clone().add(span.count.clone())?,
                ..b.clone()
            };
            if connected_window(path, &left, &right, &remainder)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub(super) fn remember_storage_snapshot_point(
    path: &mut Path,
    origin: usize,
    offset: &Linear,
    value: &Linear,
) -> Check<()> {
    let point = WindowPosition {
        origin,
        entry: false,
        offset: offset.clone(),
    };
    let one = Linear::constant(1);
    let mut entries = BTreeSet::new();
    for window in &path.windows {
        if !window.is_entry_frame() {
            continue;
        }
        let (live, entry) = if window.first.entry {
            (&window.second, &window.first)
        } else {
            (&window.first, &window.second)
        };
        if let Some(relative) = relative_window(path, &point, live, &window.count, &one)? {
            entries.insert(entry.offset.clone().add(relative)?);
        }
    }
    for entry in entries {
        if let Some(old) = path.entry_reads.get(&(origin, entry.clone())) {
            if old != value {
                let difference = value.clone().sub(old.clone())?;
                path.facts.push(difference.clone().scale(-1)?);
                path.facts.push(difference);
            }
        } else {
            path.entry_reads.insert((origin, entry), value.clone());
        }
    }
    Ok(())
}

// Compare already checked current observations through a byte window.
// A derived equality does not change their identities or entry snapshots.
pub(super) fn observations_equal(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    if path.windows.is_empty() || left == right {
        return Ok(false);
    }
    let position = |origin, index: &Linear| WindowPosition {
        origin,
        entry: false,
        offset: index.clone(),
    };
    let count = Linear::constant(1);
    for ((left_origin, left_index), value) in &path.reads {
        if value != left {
            continue;
        }
        for ((right_origin, right_index), value) in &path.reads {
            if value == right
                && contained_window(
                    path,
                    &position(*left_origin, left_index),
                    &position(*right_origin, right_index),
                    &count,
                )?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn observed_equal(path: &Path, window: &EqualWindow, at: &Linear) -> Check<bool> {
    let read = |point: &WindowPosition| -> Check<Option<&Linear>> {
        let position = point.offset.clone().add(at.clone())?;
        let observations = if point.entry {
            &path.entry_reads
        } else {
            &path.reads
        };
        Ok(observations.get(&(point.origin, position)))
    };
    if let (Some(first), Some(second)) = (read(&window.first)?, read(&window.second)?) {
        return direct_equality(path, first, second);
    }
    Ok(false)
}

enum WindowProof {
    Unknown,
    Known,
    Derived,
}

fn zero_from_terms(path: &Path, extent: &Linear) -> Check<bool> {
    if extent.constant != 0 {
        return Ok(false);
    }
    for &id in extent.terms.keys() {
        let term = Linear::symbol(id);
        if !path.facts.contains(&term) || !path.facts.contains(&term.scale(-1)?) {
            return Ok(false);
        }
    }
    Ok(true)
}

// Every cancellation removes both terms, so it does not search for a proof.
pub(super) fn composed_symbol_equality(
    path: &Path,
    first: &Linear,
    second: &Linear,
) -> Check<bool> {
    let mut difference = first.clone().sub(second.clone())?;
    if difference.constant != 0 {
        return Ok(false);
    }
    while !difference.terms.is_empty() {
        let mut removed = false;
        for equality in &path.facts {
            if equality.constant != 0 || !(1..=2).contains(&equality.terms.len()) {
                continue;
            }
            let Some((&left, &1)) = equality.terms.first_key_value() else {
                continue;
            };
            let Some(&factor) = difference.terms.get(&left) else {
                continue;
            };
            let right = if equality.terms.len() == 2 {
                let Some((&right, &-1)) = equality.terms.last_key_value() else {
                    continue;
                };
                if !factor
                    .checked_neg()
                    .is_some_and(|opposite| difference.terms.get(&right) == Some(&opposite))
                {
                    continue;
                }
                Some(right)
            } else {
                None
            };
            if !path.facts.contains(&equality.clone().scale(-1)?) {
                continue;
            }
            difference.terms.remove(&left);
            if let Some(right) = right {
                difference.terms.remove(&right);
            }
            removed = true;
            break;
        }
        if !removed {
            return Ok(false);
        }
    }
    Ok(true)
}

fn established(path: &Path, window: &EqualWindow) -> Check<WindowProof> {
    if direct_equality(path, &window.count, &Linear::constant(0))?
        || zero_from_terms(path, &window.count)?
        || window.first.origin == window.second.origin
            && window.first.entry == window.second.entry
            && direct_equality(path, &window.first.offset, &window.second.offset)?
    {
        return Ok(WindowProof::Known);
    }
    if window.is_entry_frame()
        && direct_equality(path, &window.first.offset, &window.second.offset)?
        && let Some(writes) = &path.frame_writes
    {
        let mut outside = true;
        for write in writes {
            if write.origin == window.first.origin {
                outside &= disjoint_range(path, write, &window.first.offset, &window.count)?;
            }
        }
        if outside {
            return Ok(WindowProof::Known);
        }
    }

    let zero = Linear::constant(0);
    let previous = window.count.clone().sub(Linear::constant(1))?;
    let current = !window.first.entry && !window.second.entry;
    let storage = window.is_entry_frame() && path.storage_origin == Some(window.first.origin);
    if (current || storage)
        && direct_equality(path, &previous, &zero)?
        && observed_equal(path, window, &zero)?
    {
        return Ok(WindowProof::Derived);
    }
    let stable = [window.first.origin, window.second.origin]
        .into_iter()
        .any(|origin| super::capture::is_origin(origin) || path.immutable_slices.contains(&origin));
    let equal = |first: &Linear, second: &Linear| -> Check<bool> {
        Ok(direct_equality(path, first, second)?
            || stable && composed_symbol_equality(path, first, second)?)
    };
    for admitted in &path.windows {
        let same_origins = admitted.first.origin == window.first.origin
            && admitted.second.origin == window.second.origin
            && admitted.first.entry == window.first.entry
            && admitted.second.entry == window.second.entry;
        if !same_origins
            || !equal(&admitted.first.offset, &window.first.offset)?
            || !equal(&admitted.second.offset, &window.second.offset)?
        {
            continue;
        }
        if equal(&admitted.count, &window.count)? {
            return Ok(WindowProof::Known);
        }
        if (current || storage)
            && direct_equality(path, &admitted.count, &previous)?
            && observed_equal(path, window, &previous)?
        {
            return Ok(WindowProof::Derived);
        }
    }
    // Compare a copied window to an entry snapshot only after checking that
    // the source has not changed since entry. The result records an entry
    // position, so later stores to the source cannot reinterpret this fact.
    if window.first.origin != window.second.origin && window.first.entry != window.second.entry {
        let (current, snapshot) = if window.first.entry {
            (&window.second, &window.first)
        } else {
            (&window.first, &window.second)
        };
        if let Some(writes) = &path.frame_writes {
            let mut untouched = true;
            for write in writes
                .iter()
                .filter(|write| write.origin == snapshot.origin)
            {
                untouched &= proved_disjoint_range(path, write, &snapshot.offset, &window.count)?;
            }
            if untouched
                && current_windows_equal(
                    path,
                    (current.origin, &current.offset),
                    (snapshot.origin, &snapshot.offset),
                    &window.count,
                )?
            {
                return Ok(WindowProof::Derived);
            }
        }
    }
    if current
        && (composed_window(path, window)?
            || super::history::packed_equal(
                path,
                (window.first.origin, &window.first.offset),
                (window.second.origin, &window.second.offset),
                &window.count,
            )?)
        || storage && contained_window(path, &window.first, &window.second, &window.count)?
    {
        return Ok(WindowProof::Derived);
    }
    Ok(WindowProof::Unknown)
}

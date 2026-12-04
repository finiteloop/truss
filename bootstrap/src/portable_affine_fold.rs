// Copyright Bret Taylor

//! Inductively checked folds over stable, typed byte ranges.

use std::collections::BTreeMap;

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Value, compare, evaluate_term, record_goal,
    slot_value, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{Comparison, FoldAlphabet, FoldPairSpec, FoldSpec},
};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fold {
    pub(super) origin: usize,
    pub(super) start: Linear,
    pub(super) count: Linear,
    end: Linear,
    initial: Linear,
    radix: u64,
    alphabet: FoldAlphabet,
    expected: Linear,
}

pub(super) fn evaluate(
    spec: &FoldSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if spec.local >= entry.len() && spec.inline_bytes.is_none() {
        return Err(OUTSIDE.into());
    }
    let value = slot_value(spec.local, &path, entry, old)?;
    let slice = match spec.inline_bytes {
        Some((offset, length)) => value.inline_bytes(offset, length)?,
        None => value.slice()?,
    };
    if spec.radix < 2
        || slice.element != Ty::Unsigned(8)
        || matches!(spec.alphabet, FoldAlphabet::Fnv1a64)
        || spec.alphabet == FoldAlphabet::AsciiHex && spec.radix != 16
        || spec.alphabet == FoldAlphabet::AsciiBase64 && spec.radix != 64
        || old
    {
        return Err(OUTSIDE.into());
    }

    let start = evaluate_term(&spec.start, &mut path, entry, old, remaining, roots)?;
    let end = evaluate_term(&spec.end, &mut path, entry, old, remaining, roots)?;
    let initial = evaluate_term(&spec.initial, &mut path, entry, old, remaining, roots)?;
    let expected = evaluate_term(&spec.expected, &mut path, entry, old, remaining, roots)?;
    let count = end.clone().sub(start.clone())?;
    for bound in [&start, &count, &slice.length.sub(end.clone())?] {
        if !path.facts.contains(bound) {
            record_goal(roots, &path.facts, bound.clone())?;
        }
    }

    let wanted = Fold {
        origin: slice.origin,
        start: slice.offset.clone().add(start)?,
        count,
        end: slice.offset.add(end)?,
        initial,
        radix: spec.radix,
        alphabet: spec.alphabet,
        expected,
    };
    if windows::direct_equality(&path, &wanted.count, &Linear::constant(0))? {
        return compare(path, wanted.initial, wanted.expected, Comparison::Equal);
    }
    if path.folds.contains(&wanted) {
        return Ok(vec![(path, true)]);
    }
    let observe_digit = !slice.mutable || !wanted.alphabet.domains().is_empty();
    if check_step(&path, &wanted, roots, observe_digit)? {
        if observe_digit {
            if path.folds.len() == 16 {
                return Err("portable fold fact budget exhausted".into());
            }
            path.folds.push(wanted);
        }
        return Ok(vec![(path, true)]);
    }
    if path.folds.len() == 16 {
        return Err("portable fold fact budget exhausted".into());
    }
    let mut admitted = path.clone();
    admitted.folds.push(wanted);
    Ok(vec![(admitted, true), (path, false)])
}

// A deterministic fold over the same current byte range and initial value
// has one result. Write and call rules invalidate affected observations.
pub(super) fn same_results(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    if left == right {
        return Ok(false);
    }
    for first in path.folds.iter().filter(|fold| &fold.expected == left) {
        for second in path.folds.iter().filter(|fold| &fold.expected == right) {
            if first.origin == second.origin
                && first.radix == second.radix
                && first.alphabet == second.alphabet
                && windows::direct_equality(path, &first.start, &second.start)?
                && windows::direct_equality(path, &first.end, &second.end)?
                && windows::direct_equality(path, &first.initial, &second.initial)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn check_step(
    path: &Path,
    wanted: &Fold,
    roots: &mut BTreeMap<Key, Judgment>,
    observe_digit: bool,
) -> Check<bool> {
    let more = Linear::constant(1);
    let successor = wanted.start.clone().add(more.clone())?;
    let predecessor = wanted.end.clone().sub(more)?;
    // Prefer an already checked full Base64 fold to an optional digit step
    // from an earlier prefix. A caller can know that the expected bytes fit
    // the full fold without retaining its many local alphabet paths.
    if wanted.alphabet == FoldAlphabet::AsciiBase64 {
        for prior in &path.folds {
            if prior.origin == wanted.origin
                && prior.radix == wanted.radix
                && prior.alphabet == wanted.alphabet
                && windows::direct_equality(path, &prior.start, &wanted.start)?
                && windows::direct_equality(path, &prior.end, &wanted.end)?
                && windows::direct_equality(path, &prior.initial, &wanted.initial)?
                && windows::direct_equality(path, &prior.expected, &wanted.expected)?
            {
                return Ok(true);
            }
        }
    }
    for prior in &path.folds {
        if prior.radix != wanted.radix || prior.alphabet != wanted.alphabet {
            continue;
        }
        let equal = |left, right| windows::direct_equality(path, left, right);
        if equal(&prior.count, &wanted.count)?
            && equal(&prior.initial, &wanted.initial)?
            && equal(&prior.expected, &wanted.expected)?
            && windows::current_windows_equal(
                path,
                (prior.origin, &prior.start),
                (wanted.origin, &wanted.start),
                &wanted.count,
            )?
        {
            return Ok(true);
        }
        if prior.origin != wanted.origin {
            continue;
        }
        let same_start = equal(&prior.start, &wanted.start)?;
        let same_end = equal(&prior.end, &wanted.end)?;
        if same_start
            && same_end
            && equal(&prior.initial, &wanted.initial)?
            && (equal(&prior.expected, &wanted.expected)?
                || windows::composed_symbol_equality(path, &prior.expected, &wanted.expected)?)
        {
            return Ok(true);
        }

        let (index, from, to) = if same_end
            && equal(&prior.start, &successor)?
            && equal(&prior.expected, &wanted.expected)?
        {
            (&wanted.start, &wanted.initial, &prior.initial)
        } else if same_start
            && equal(&prior.end, &predecessor)?
            && equal(&prior.initial, &wanted.initial)?
        {
            (&prior.end, &prior.expected, &wanted.expected)
        } else {
            continue;
        };
        let Some(byte) = path.reads.get(&(wanted.origin, index.clone())) else {
            continue;
        };
        return prove_step(path, wanted, roots, byte, from, to);
    }
    if observe_digit
        && windows::direct_equality(path, &wanted.count, &Linear::constant(1))?
        && let Some(byte) = path.reads.get(&(wanted.origin, wanted.start.clone()))
    {
        return prove_step(path, wanted, roots, byte, &wanted.initial, &wanted.expected);
    }
    Ok(false)
}

fn prove_step(
    path: &Path,
    wanted: &Fold,
    roots: &mut BTreeMap<Key, Judgment>,
    byte: &Linear,
    from: &Linear,
    to: &Linear,
) -> Check<bool> {
    let product = from.clone().scale(i128::from(wanted.radix))?;
    let (low, high, bias) = match wanted.alphabet {
        FoldAlphabet::Consecutive(bias) => {
            let floor = i128::from(bias);
            (floor, floor + i128::from(wanted.radix - 1), floor)
        }
        FoldAlphabet::AsciiHex | FoldAlphabet::AsciiBase64 => {
            let inferred = byte.clone().sub(to.clone().sub(product.clone())?)?;
            alphabet_bias(path, wanted.alphabet, &inferred)?.ok_or(OUTSIDE)?
        }
        FoldAlphabet::Fnv1a64 => return Err(OUTSIDE.into()),
    };
    let digit = byte.clone().sub(Linear::constant(bias))?;
    let equal_to_next = product.add(digit)?.sub(to.clone())?;
    for goal in [
        byte.clone().sub(Linear::constant(low))?,
        Linear::constant(high).sub(byte.clone())?,
        equal_to_next.clone(),
        equal_to_next.scale(-1)?,
    ] {
        if !path.facts.contains(&goal) {
            record_goal(roots, &path.facts, goal)?;
        }
    }
    Ok(true)
}

fn alphabet_bias(
    path: &Path,
    alphabet: FoldAlphabet,
    inferred: &Linear,
) -> Check<Option<(i128, i128, i128)>> {
    for &domain in alphabet.domains() {
        if windows::direct_equality(path, inferred, &Linear::constant(domain.2))? {
            return Ok(Some(domain));
        }
    }
    Ok(None)
}

#[derive(Clone)]
pub(super) struct FoldPair {
    origin: usize,
    starts: [Linear; 2],
    width: u64,
    radix: u64,
    alphabet: FoldAlphabet,
    span: u64,
    minima: [u64; 2],
    expected: Linear,
}

impl FoldPair {
    fn equal(&self, other: &Self, path: &Path) -> Check<bool> {
        Ok(self.origin == other.origin
            && self.width == other.width
            && self.radix == other.radix
            && self.alphabet == other.alphabet
            && self.span == other.span
            && self.minima == other.minima
            && windows::direct_equality(path, &self.starts[0], &other.starts[0])?
            && windows::direct_equality(path, &self.starts[1], &other.starts[1])?
            && windows::direct_equality(path, &self.expected, &other.expected)?)
    }
}

pub(super) fn evaluate_pair(
    spec: &FoldPairSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if spec.local >= entry.len()
        || old
        || spec.width == 0
        || spec.span == 0
        || spec.radix < 2
        || matches!(
            spec.alphabet,
            FoldAlphabet::Fnv1a64 | FoldAlphabet::AsciiBase64
        )
        || spec.alphabet == FoldAlphabet::AsciiHex && spec.radix != 16
    {
        return Err(OUTSIDE.into());
    }
    let view = slot_value(spec.local, &path, entry, old)?.slice()?;
    if view.mutable || view.origin >= super::LITERAL_ORIGIN || view.element != Ty::Unsigned(8) {
        return Err(OUTSIDE.into());
    }
    let expected = evaluate_term(&spec.expected, &mut path, entry, old, remaining, roots)?;
    let first = evaluate_term(&spec.start[0], &mut path, entry, old, remaining, roots)?;
    let second = evaluate_term(&spec.start[1], &mut path, entry, old, remaining, roots)?;
    let width = Linear::constant(i128::from(spec.width));
    let mut starts = [first, second];
    for start in &mut starts {
        record_goal(roots, &path.facts, start.clone())?;
        let available = view.length.clone().sub(start.clone())?.sub(width.clone())?;
        record_goal(roots, &path.facts, available)?;
        *start = view.offset.clone().add(start.clone())?;
    }
    let pair = FoldPair {
        origin: view.origin,
        starts,
        width: spec.width,
        radix: spec.radix,
        alphabet: spec.alphabet,
        span: spec.span,
        minima: spec.minimum,
        expected,
    };
    for known in &path.fold_pairs {
        if known.equal(&pair, &path)? {
            return Ok(vec![(path, true)]);
        }
    }
    let first = zero_seeded_operand(&path, spec, view.origin, &pair.starts[0], &width)?;
    let second = zero_seeded_operand(&path, spec, view.origin, &pair.starts[1], &width)?;
    if let (Some(first), Some(second)) = (first, second) {
        check_pair(&path, &pair, [first, second], roots)?;
        return Ok(vec![(path, true)]);
    }
    if path.fold_pairs.len() == 16 {
        return Err("portable fold pair fact budget exhausted".into());
    }
    // An assumed checked summary can carry the whole proposition. It does
    // not introduce unrelated facts about either component of the fold.
    let mut assumed = path.clone();
    assumed.fold_pairs.push(pair);
    Ok(vec![(assumed, true), (path, false)])
}

fn check_pair(
    path: &Path,
    pair: &FoldPair,
    folded: [Linear; 2],
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    let maximum = Linear::constant(i128::from(pair.span) - 1);
    let mut value = Linear::constant(0);
    for (folded, minimum) in folded.into_iter().zip(pair.minima) {
        let residue = folded.sub(Linear::constant(i128::from(minimum)))?;
        record_goal(roots, &path.facts, residue.clone())?;
        record_goal(roots, &path.facts, maximum.clone().sub(residue.clone())?)?;
        value = value.scale(i128::from(pair.span))?.add(residue)?;
    }
    let difference = value.sub(pair.expected.clone())?;
    record_goal(roots, &path.facts, difference.clone())?;
    record_goal(roots, &path.facts, difference.scale(-1)?)
}

fn zero_seeded_operand(
    path: &Path,
    spec: &FoldPairSpec,
    origin: usize,
    start: &Linear,
    width: &Linear,
) -> Check<Option<Linear>> {
    let zero = Linear::constant(0);
    for fact in path.folds.iter().rev() {
        if fact.origin == origin
            && fact.radix == spec.radix
            && fact.alphabet == spec.alphabet
            && windows::direct_equality(path, &fact.start, start)?
            && windows::direct_equality(path, &fact.count, width)?
            && windows::direct_equality(path, &fact.initial, &zero)?
        {
            return Ok(Some(fact.expected.clone()));
        }
    }
    Ok(None)
}

pub(super) fn instantiate(
    path: &mut Path,
    origin: usize,
    start: Linear,
    layout: (u64, u64, u64),
    expected: Linear,
) -> Check<()> {
    let (stride, radix, bias) = layout;
    let (radix, alphabet) = if radix == 0 {
        (64, FoldAlphabet::AsciiBase64)
    } else {
        (radix, FoldAlphabet::Consecutive(bias))
    };
    let count = Linear::constant(i128::from(stride));
    let end = start.clone().add(count.clone())?;
    let fact = Fold {
        origin,
        start,
        count,
        end,
        initial: Linear::constant(0),
        radix,
        alphabet,
        expected,
    };
    if path.folds.contains(&fact) {
        return Ok(());
    }
    if path.folds.len() >= 16 {
        return Err("portable fold fact budget exhausted".into());
    }
    path.folds.push(fact);
    Ok(())
}

pub(super) fn encoded_cell(
    path: &Path,
    origin: usize,
    start: &Linear,
    layout: (u64, u64, u64),
    value: &Linear,
) -> Check<bool> {
    let (stride, radix, bias) = layout;
    let (radix, alphabet) = if radix == 0 {
        (64, FoldAlphabet::AsciiBase64)
    } else {
        (radix, FoldAlphabet::Consecutive(bias))
    };
    for fold in &path.folds {
        if fold.origin == origin
            && fold.radix == radix
            && fold.alphabet == alphabet
            && windows::direct_equality(path, &fold.initial, &Linear::constant(0))?
            && windows::direct_equality(path, &fold.count, &Linear::constant(i128::from(stride)))?
            && windows::direct_equality(path, &fold.start, start)?
            && windows::direct_equality(path, &fold.expected, value)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

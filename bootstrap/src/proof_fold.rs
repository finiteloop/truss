// Copyright Bret Taylor

//! Erased folds over bounded, versioned byte windows.

use crate::{
    diagnostic::{Code, Diagnostic},
    ir::Ty,
    linear::Linear,
};

use super::{Check, Checker, RangeEquality, SequencePoint, State, Term};

const MAX_FOLD_EVIDENCE: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldAlphabet {
    Consecutive(u64),
    AsciiHex,
    AsciiBase64,
    Fnv1a64,
}

impl FoldAlphabet {
    pub(crate) fn domains(self) -> &'static [(i128, i128, i128)] {
        match self {
            Self::AsciiHex => &[(48, 57, 48), (65, 70, 55), (97, 102, 87)],
            Self::AsciiBase64 => &[
                (65, 90, 65),
                (97, 122, 71),
                (48, 57, -4),
                (43, 43, -19),
                (47, 47, -16),
            ],
            _ => &[],
        }
    }
}

#[derive(Debug)]
pub struct FoldSpec {
    pub local: usize,
    pub inline_bytes: Option<(usize, usize)>,
    pub start: Term,
    pub end: Term,
    pub initial: Term,
    pub radix: u64,
    pub alphabet: FoldAlphabet,
    pub expected: Term,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct FoldEvidence {
    pub(super) point: SequencePoint,
    pub(super) count: Linear,
    pub(super) initial: Linear,
    pub(super) radix: u64,
    pub(super) alphabet: FoldAlphabet,
    pub(super) expected: Linear,
}

impl Checker<'_> {
    pub(super) fn apply_fold(
        &mut self,
        mut state: State,
        spec: &FoldSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let view = if let Some((offset, len)) = spec.inline_bytes {
            state.inline_bytes_view(spec.local, offset, len, old)?
        } else {
            state.local_at(spec.local, old)?.sequence_view()?
        };
        let start = self.proof_term(&mut state, &spec.start, old)?;
        let end = self.proof_term(&mut state, &spec.end, old)?;
        let count = end.clone().sub(start.clone())?;
        let remaining = view.length.clone().sub(end)?;
        for bound in [&start, &count, &remaining] {
            if truth {
                let Some(next) = state.add_fact(bound.clone()) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.implies(&state.facts, bound)? {
                return Ok(vec![state]);
            }
        }
        let point = state
            .sequence_point(&view, start.clone(), old)?
            .ok_or("radix_fold needs a tracked byte slice")?;
        let fold = FoldEvidence {
            point,
            count,
            initial: self.proof_term(&mut state, &spec.initial, old)?,
            radix: spec.radix,
            alphabet: spec.alphabet,
            expected: self.proof_term(&mut state, &spec.expected, old)?,
        };
        if fold.alphabet == FoldAlphabet::Fnv1a64 {
            let room = Linear::constant(i128::from(u64::MAX)).sub(fold.expected.clone())?;
            for bound in [&fold.expected, &room] {
                if truth {
                    let Some(next) = state.add_fact(bound.clone()) else {
                        return Ok(vec![]);
                    };
                    state = next;
                } else if !self.cache.implies(&state.facts, bound)? {
                    return Ok(vec![state]);
                }
            }
            let mut paths = self.apply_historical_fingerprint(
                state,
                fold.point.clone(),
                fold.count.clone(),
                fold.expected.clone(),
                truth,
            )?;
            if truth {
                for path in &mut paths {
                    path.add_range(RangeEquality::bytes(
                        fold.point.clone(),
                        fold.point.clone(),
                        fold.count.clone(),
                    ))?;
                }
            }
            return Ok(paths);
        }
        if truth {
            self.remember_fold(&mut state, fold)?;
            return Ok(vec![state]);
        }

        if self.fold_holds(&state, &fold)? {
            return Ok(vec![]);
        }
        let one = Linear::constant(1);
        let shorter = fold.count.clone().sub(one.clone())?;
        if !self.cache.implies(&state.facts, &shorter)? {
            return Ok(vec![state]);
        }
        if let FoldAlphabet::Consecutive(bias) = fold.alphabet {
            // Preserve first-byte derivation before trying a right append.
            let first =
                self.read_sequence(&mut state, &view, start.clone(), Ty::Unsigned(8), old)?;
            if let Some(digit) = self.fold_digit(&state, fold.radix, bias, first)? {
                let mut suffix = fold.clone();
                suffix.initial = suffix.initial.scale(i128::from(fold.radix))?.add(digit)?;
                suffix.point.index = suffix.point.index.add(one)?;
                suffix.count = shorter.clone();
                if self.fold_holds(&state, &suffix)? {
                    return Ok(vec![]);
                }
            }
        }

        let last = self.read_sequence(
            &mut state,
            &view,
            start.add(shorter.clone())?,
            Ty::Unsigned(8),
            old,
        )?;
        let last = match fold.alphabet {
            FoldAlphabet::Consecutive(bias) => {
                let Some(digit) = self.fold_digit(&state, fold.radix, bias, last)? else {
                    return Ok(vec![state]);
                };
                digit
            }
            FoldAlphabet::AsciiHex | FoldAlphabet::AsciiBase64 => last,
            FoldAlphabet::Fnv1a64 => unreachable!("handled by ranked proof lowering"),
        };
        Ok(if self.fold_append_holds(&state, &fold, &shorter, &last)? {
            vec![]
        } else {
            vec![state]
        })
    }

    fn fold_digit(
        &mut self,
        state: &State,
        radix: u64,
        bias: u64,
        byte: Linear,
    ) -> Check<Option<Linear>> {
        let digit = byte.sub(Linear::constant(i128::from(bias)))?;
        let maximum = Linear::constant(i128::from(radix - 1));
        if !self.cache.search_implication(&state.facts, &digit)?
            || !self
                .cache
                .search_implication(&state.facts, &maximum.sub(digit.clone())?)?
        {
            return Ok(None);
        }
        Ok(Some(digit))
    }

    fn fold_append_holds(
        &mut self,
        state: &State,
        goal: &FoldEvidence,
        count: &Linear,
        last: &Linear,
    ) -> Check<bool> {
        if !goal.alphabet.domains().is_empty()
            && self.equal_index(state, count, &Linear::constant(0))?
            && self.fold_step_holds(state, goal, &goal.initial, last)?
        {
            return Ok(true);
        }
        for known in &state.folds {
            self.step()?;
            if goal.radix != known.radix
                || goal.alphabet != known.alphabet
                || !self.equal_index(state, &goal.initial, &known.initial)?
                || !self.equal_index(state, count, &known.count)?
                || !self.range_holds(
                    state,
                    &RangeEquality::bytes(goal.point.clone(), known.point.clone(), count.clone()),
                )?
            {
                continue;
            }
            if self.fold_step_holds(state, goal, &known.expected, last)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn fold_step_holds(
        &mut self,
        state: &State,
        goal: &FoldEvidence,
        prefix: &Linear,
        last: &Linear,
    ) -> Check<bool> {
        let product = prefix.clone().scale(i128::from(goal.radix))?;
        match goal.alphabet {
            FoldAlphabet::Consecutive(_) => {
                self.equal_index(state, &goal.expected, &product.add(last.clone())?)
            }
            FoldAlphabet::AsciiHex | FoldAlphabet::AsciiBase64 => {
                let digit = goal.expected.clone().sub(product)?;
                self.fold_alphabet_digit(state, goal.alphabet, last, &digit)
            }
            FoldAlphabet::Fnv1a64 => unreachable!("handled by ranked proof lowering"),
        }
    }

    pub(super) fn fold_values_equal(
        &mut self,
        state: &State,
        left: &Linear,
        right: &Linear,
    ) -> Check<bool> {
        for first in state.folds.iter().filter(|fold| &fold.expected == left) {
            for second in state.folds.iter().filter(|fold| &fold.expected == right) {
                if first.radix == second.radix
                    && first.alphabet == second.alphabet
                    && self.equal_index(state, &first.initial, &second.initial)?
                    && self.equal_index(state, &first.count, &second.count)?
                    && self.range_holds(
                        state,
                        &RangeEquality::bytes(
                            first.point.clone(),
                            second.point.clone(),
                            first.count.clone(),
                        ),
                    )?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn fold_alphabet_digit(
        &mut self,
        state: &State,
        alphabet: FoldAlphabet,
        byte: &Linear,
        digit: &Linear,
    ) -> Check<bool> {
        for &(low, high, bias) in alphabet.domains() {
            let lower = byte.clone().sub(Linear::constant(low))?;
            let upper = Linear::constant(high).sub(byte.clone())?;
            if self.cache.search_implication(&state.facts, &lower)?
                && self.cache.search_implication(&state.facts, &upper)?
            {
                return self.equal_index(state, digit, &byte.clone().sub(Linear::constant(bias))?);
            }
        }
        Ok(false)
    }

    pub(super) fn remember_fold(&mut self, state: &mut State, fold: FoldEvidence) -> Check<()> {
        if !state.folds.contains(&fold) {
            if state.folds.len() >= MAX_FOLD_EVIDENCE {
                return Err(Diagnostic::new(
                    Code::Budget,
                    "radix fold evidence budget exhausted",
                ));
            }
            // A subsequently proved disjoint write transports this window.
            state.add_range(RangeEquality::bytes(
                fold.point.clone(),
                fold.point.clone(),
                fold.count.clone(),
            ))?;
            state.folds.push(fold);
        }
        Ok(())
    }

    pub(super) fn fold_holds(&mut self, state: &State, goal: &FoldEvidence) -> Check<bool> {
        if goal.alphabet == FoldAlphabet::Fnv1a64 {
            let paths = self.apply_historical_fingerprint(
                state.clone(),
                goal.point.clone(),
                goal.count.clone(),
                goal.expected.clone(),
                false,
            )?;
            for path in paths {
                if !self
                    .cache
                    .search_implication(&path.facts, &Linear::constant(-1))?
                {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if self.equal_index(state, &goal.count, &Linear::constant(0))?
            && self.equal_index(state, &goal.initial, &goal.expected)?
        {
            return Ok(true);
        }
        for known in &state.folds {
            self.step()?;
            if goal.radix == known.radix
                && goal.alphabet == known.alphabet
                && self.equal_index(state, &goal.initial, &known.initial)?
                && self.equal_index(state, &goal.expected, &known.expected)?
                && self.equal_index(state, &goal.count, &known.count)?
                && self.range_holds(
                    state,
                    &RangeEquality::bytes(
                        goal.point.clone(),
                        known.point.clone(),
                        goal.count.clone(),
                    ),
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

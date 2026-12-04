// Copyright Bret Taylor

//! Bounded framed radix records and fixed-width digit windows.

use crate::{ir::Ty, linear::Linear};

use super::sequence::RangeKind;
use super::{
    Check, Checker, Comparison, FoldAlphabet, FoldEvidence, PrefixProjection, ProofStorage, Prop,
    RangeEquality, Sequence, SequencePoint, State, Term,
};

#[derive(Debug)]
pub struct FoldPrefixSpec {
    pub bytes: usize,
    pub values: usize,
    pub storage_offset: Option<usize>,
    pub projection: PrefixProjection,
    pub bound: Term,
    pub witness: Option<Term>,
    pub stride: u64,
    pub maximum_width: u64,
    pub radix: u64,
    pub bias: u64,
    pub separator: u8,
    pub fixed_base: Option<Box<Term>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct RadixLayout {
    stride: u64,
    maximum_width: u64,
    radix: u64,
    bias: u64,
    separator: u8,
    projection: PrefixProjection,
    fixed: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct FoldPrefixEvidence {
    bytes: SequencePoint,
    values: SequencePoint,
    bound: Linear,
    layout: RadixLayout,
}

impl RadixLayout {
    // Only the fixed 4-to-3 Base64 profile uses the mapped-alphabet sentinel.
    fn packed_base64(self) -> bool {
        self.fixed && self.radix == 0
    }
    fn values_extent(self, ranks: Linear) -> Check<Linear> {
        Ok(ranks.scale(if self.packed_base64() { 3 } else { 1 })?)
    }
}

struct RadixRow {
    fold: FoldEvidence,
    framing: Option<RadixFraming>,
}

struct RadixFraming {
    separator: Linear,
    first: Linear,
}

impl RadixRow {
    fn facts(&self, layout: RadixLayout) -> Check<Option<[Prop; 4]>> {
        let Some(framing) = &self.framing else {
            return Ok(None);
        };
        let width = &self.fold.count;
        let constant = |word| Linear::constant(i128::from(word));
        let nonempty = Prop::Compare(Comparison::Greater, width.clone());
        let fits = Prop::Compare(
            Comparison::LessEqual,
            width.clone().sub(constant(layout.maximum_width))?,
        );
        let separator = Prop::Compare(
            Comparison::Equal,
            framing
                .separator
                .clone()
                .sub(constant(u64::from(layout.separator)))?,
        );
        let single = Prop::Compare(Comparison::LessEqual, width.clone().sub(constant(1))?);
        let nonzero = Prop::Compare(
            Comparison::Greater,
            framing.first.clone().sub(constant(layout.bias))?,
        );
        Ok(Some([
            nonempty,
            fits,
            separator,
            Prop::Or(Box::new(single), Box::new(nonzero)),
        ]))
    }
}

impl Checker<'_> {
    pub(super) fn apply_fold_prefix(
        &mut self,
        mut state: State,
        spec: &FoldPrefixSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let bound = self.proof_term(&mut state, &spec.bound, old)?;
        let witness = spec
            .witness
            .as_ref()
            .map(|term| self.proof_term(&mut state, term, old))
            .transpose()?;
        let one = Linear::constant(1);
        if let Some(witness) = &witness {
            if !self.cache.search_implication(&state.facts, witness)?
                || !self.cache.search_implication(
                    &state.facts,
                    &bound.clone().sub(witness.clone())?.sub(one)?,
                )?
            {
                return if truth {
                    Err("radix record witness may be out of bounds".into())
                } else {
                    Ok(vec![state])
                };
            }
        } else if self
            .cache
            .search_implication(&state.facts, &bound.clone().scale(-1)?)?
        {
            return Ok(if truth { vec![state] } else { vec![] });
        }
        let bytes = state.local_at(spec.bytes, old)?.sequence_view()?;
        let (bytes, base) = match &spec.fixed_base {
            Some(term) => {
                let base = self.proof_term(&mut state, term, old)?;
                let view = bytes.subview(&base, bytes.length.clone().sub(base.clone())?)?;
                (view, base)
            }
            None => (bytes, Linear::constant(0)),
        };
        let element = spec.projection.element()?;
        let values = match spec.storage_offset {
            Some(offset) => {
                state
                    .storage_owner(
                        ProofStorage {
                            local: spec.values,
                            offset: Some(offset),
                            old,
                        },
                        element,
                    )?
                    .initialized
            }
            None => state.local_at(spec.values, old)?.sequence_view()?,
        };
        let zero = Linear::constant(0);
        let footprint = bound.clone().scale(i128::from(spec.stride))?;
        for fit in [
            bound.clone(),
            base,
            bytes.length.clone().sub(footprint.clone())?,
            values
                .length
                .clone()
                .sub(bound.clone().scale(if spec.radix == 0 { 3 } else { 1 })?)?,
        ] {
            if truth {
                let Some(next) = state.add_fact(fit) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.search_implication(&state.facts, &fit)? {
                return Ok(vec![state]);
            }
        }
        let layout = RadixLayout {
            stride: spec.stride,
            maximum_width: spec.maximum_width,
            radix: spec.radix,
            bias: spec.bias,
            separator: spec.separator,
            projection: spec.projection,
            fixed: spec.fixed_base.is_some(),
        };
        let goal = FoldPrefixEvidence {
            bytes: state
                .sequence_point(&bytes, zero.clone(), old)?
                .ok_or("radix records require tracked bytes")?,
            values: state
                .sequence_point(&values, zero, old)?
                .ok_or("radix records require tracked values")?,
            bound,
            layout,
        };
        if !truth {
            return Ok(
                if self.fold_prefix_holds(&state, &goal, &bytes, &values, old)? {
                    vec![]
                } else {
                    vec![state]
                },
            );
        }
        if let Some(witness) = witness {
            let row = self.fold_prefix_point(&mut state, &goal, &bytes, &values, witness, old)?;
            // Reusing verified point facts here also installs the exact ordinary fold
            // so later byte-window frame checks can carry it to a borrowed view.
            self.remember_fold(&mut state, row.fold.clone())?;
            let mut paths = vec![state];
            for condition in row.facts(layout)?.into_iter().flatten() {
                let mut next = Vec::new();
                for path in paths {
                    next.extend(self.assume(path, &condition, true)?);
                }
                paths = next;
            }
            return Ok(paths);
        }
        if !state.fold_prefixes.contains(&goal) {
            if state.fold_prefixes.len() >= 32 {
                return Err("radix record prefix fact budget exhausted".into());
            }
            state.add_range(RangeEquality::bytes(
                goal.bytes.clone(),
                goal.bytes.clone(),
                footprint,
            ))?;
            state.add_range(RangeEquality {
                kind: RangeKind::Elements(element),
                destination: goal.values.clone(),
                source: goal.values.clone(),
                count: layout.values_extent(goal.bound.clone())?,
            })?;
            state.fold_prefixes.push(goal);
        }
        Ok(vec![state])
    }

    // Fixed-length radix encodings are injective. Use only the ordinary
    // frame checker for the premise, so the two directions cannot prove
    // each other without an existing byte or element equality.
    pub(super) fn fixed_fold_transport(
        &mut self,
        state: &State,
        goal: &RangeEquality,
    ) -> Check<bool> {
        let encoded = match goal.kind {
            RangeKind::Bytes => true,
            RangeKind::Elements(_) | RangeKind::PreservedElements(_) => false,
            _ => return Ok(false),
        };
        for left in &state.fold_prefixes {
            if !left.layout.fixed
                || left.layout.packed_base64()
                || !self.fixed_fold_side(state, goal, left, encoded, true)?
            {
                continue;
            }
            for right in &state.fold_prefixes {
                if right.layout != left.layout
                    || !self.fixed_fold_side(state, goal, right, encoded, false)?
                {
                    continue;
                }
                let premise = if encoded {
                    RangeEquality {
                        kind: RangeKind::PreservedElements(left.layout.projection.element()?),
                        destination: left.values.clone(),
                        source: right.values.clone(),
                        count: left.bound.clone(),
                    }
                } else {
                    RangeEquality::bytes(
                        left.bytes.clone(),
                        right.bytes.clone(),
                        goal.count.clone().scale(i128::from(left.layout.stride))?,
                    )
                };
                if self.frame_range_holds(state, premise)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn fixed_fold_side(
        &mut self,
        state: &State,
        goal: &RangeEquality,
        evidence: &FoldPrefixEvidence,
        encoded: bool,
        destination: bool,
    ) -> Check<bool> {
        let query = if destination {
            &goal.destination
        } else {
            &goal.source
        };
        let point = if encoded {
            &evidence.bytes
        } else {
            &evidence.values
        };
        if query.version != point.version || !self.equal_index(state, &query.index, &point.index)? {
            return Ok(false);
        }
        if encoded {
            let length = evidence
                .bound
                .clone()
                .scale(i128::from(evidence.layout.stride))?;
            return self.equal_index(state, &goal.count, &length);
        }
        let element = evidence.layout.projection.element()?;
        if !matches!(goal.kind, RangeKind::Elements(ty) | RangeKind::PreservedElements(ty) if ty == element)
        {
            return Ok(false);
        }
        self.cache.search_implication(
            &state.facts,
            &evidence.bound.clone().sub(goal.count.clone())?,
        )
    }

    fn fold_prefix_point(
        &mut self,
        state: &mut State,
        goal: &FoldPrefixEvidence,
        bytes: &Sequence,
        values: &Sequence,
        rank: Linear,
        old: bool,
    ) -> Check<RadixRow> {
        let start = rank.clone().scale(i128::from(goal.layout.stride))?;
        if goal.layout.fixed {
            let point = state
                .sequence_point(bytes, start, old)?
                .ok_or("fixed radix windows require tracked bytes")?;
            let PrefixProjection::Integer(ty) = goal.layout.projection else {
                return Err("fixed radix windows require unsigned scalar values".into());
            };
            let expected = if goal.layout.packed_base64() {
                let mut packed = Linear::constant(0);
                let rank = rank.scale(3)?;
                for offset in 0..3 {
                    let index = rank.clone().add(Linear::constant(offset))?;
                    let byte = self.read_projected_storage_point(state, values, index, ty, old)?;
                    packed = packed.scale(256)?.add(byte)?;
                }
                packed
            } else {
                self.read_projected_storage_point(state, values, rank, ty, old)?
            };
            return Ok(RadixRow {
                fold: FoldEvidence {
                    point,
                    count: Linear::constant(i128::from(goal.layout.stride)),
                    initial: Linear::constant(0),
                    radix: if goal.layout.packed_base64() {
                        64
                    } else {
                        goal.layout.radix
                    },
                    alphabet: if goal.layout.packed_base64() {
                        FoldAlphabet::AsciiBase64
                    } else {
                        FoldAlphabet::Consecutive(goal.layout.bias)
                    },
                    expected,
                },
                framing: None,
            });
        }
        let digits = start.clone().add(Linear::constant(1))?;
        let width = self.read_sequence(state, bytes, start, Ty::Unsigned(8), old)?;
        let separator = self.read_sequence(
            state,
            bytes,
            digits.clone().add(width.clone())?,
            Ty::Unsigned(8),
            old,
        )?;
        let first = self.read_sequence(state, bytes, digits.clone(), Ty::Unsigned(8), old)?;
        let record = goal.layout.projection.element()?.ty();
        let record = self.read_record_sequence(state, values, rank, record, old)?;
        let expected = goal.layout.projection.record_value(state, &record)?;
        let point = state
            .sequence_point(bytes, digits, old)?
            .ok_or("radix records require tracked bytes")?;
        Ok(RadixRow {
            fold: FoldEvidence {
                point,
                count: width,
                initial: Linear::constant(0),
                radix: goal.layout.radix,
                alphabet: FoldAlphabet::Consecutive(goal.layout.bias),
                expected,
            },
            framing: Some(RadixFraming { separator, first }),
        })
    }

    fn fold_prefix_holds(
        &mut self,
        state: &State,
        goal: &FoldPrefixEvidence,
        bytes: &Sequence,
        values: &Sequence,
        old: bool,
    ) -> Check<bool> {
        let one = Linear::constant(1);
        let last = goal.bound.clone().sub(one.clone())?;
        let mut extension = self.equal_index(state, &goal.bound, &one)?;
        for known in &state.fold_prefixes {
            self.step()?;
            if known.layout != goal.layout {
                continue;
            }
            let covers = self
                .cache
                .search_implication(&state.facts, &known.bound.clone().sub(goal.bound.clone())?)?;
            let adds_one = !covers && self.equal_index(state, &known.bound, &last)?;
            if !covers && !adds_one {
                continue;
            }
            let count = if covers { &goal.bound } else { &known.bound };
            if !self.frame_range_holds(
                state,
                RangeEquality::bytes(
                    goal.bytes.clone(),
                    known.bytes.clone(),
                    count.clone().scale(i128::from(goal.layout.stride))?,
                ),
            )? || !self.frame_range_holds(
                state,
                RangeEquality {
                    kind: if goal.layout.fixed {
                        RangeKind::PreservedElements(goal.layout.projection.element()?)
                    } else {
                        RangeKind::Elements(goal.layout.projection.element()?)
                    },
                    destination: goal.values.clone(),
                    source: known.values.clone(),
                    count: goal.layout.values_extent(count.clone())?,
                },
            )? {
                continue;
            }
            if covers {
                return Ok(true);
            }
            extension = true;
        }
        if !extension || !self.cache.search_implication(&state.facts, &last)? {
            return Ok(false);
        }
        let mut state = state.clone();
        let row = self.fold_prefix_point(&mut state, goal, bytes, values, last, old)?;
        for condition in row.facts(goal.layout)?.into_iter().flatten() {
            if !self.prefix_implied(&state, &condition)? {
                return Ok(false);
            }
        }
        self.fold_holds(&state, &row.fold)
    }
}

impl Checker<'_> {
    pub(super) fn packed_history_link(
        &mut self,
        state: &State,
        words: &super::sequence::SequenceSpan,
        packed: &super::sequence::SequenceSpan,
        element: crate::ir::Element,
    ) -> Check<bool> {
        let width = u64::from(element.ty().integer_bits().unwrap() / 8);
        for known in &state.fold_prefixes {
            if !known.layout.fixed
                || known.layout.stride != width
                || known.layout.radix != 256
                || known.layout.bias != 0
                || known.layout.projection.element()? != element
                || !self.cache.search_implication(
                    &state.facts,
                    &known.bound.clone().sub(words.count.clone())?,
                )?
            {
                continue;
            }
            if self.frame_range_holds(
                state,
                RangeEquality::bytes(
                    packed.start.clone(),
                    known.bytes.clone(),
                    packed.count.clone(),
                ),
            )? && self.pair_frame_holds(
                state,
                words.start.clone(),
                known.values.clone(),
                words.count.clone(),
                element,
            )? {
                return Ok(true);
            }
        }
        // A small fixed seed may have been checked one packed word at a time.
        // Reuse only observed words from the exact typed seed version.
        let limit = super::sequence::EAGER_LITERAL_READS as i128;
        let cells = if words.count.terms.is_empty() {
            words.count.constant
        } else {
            let mut cells = 0;
            for count in 1..=limit {
                if self.equal_index(state, &words.count, &Linear::constant(count))? {
                    cells = count;
                    break;
                }
            }
            cells
        };
        if !(1..=limit).contains(&cells) {
            return Ok(false);
        }
        let width = i128::from(width);
        let element = element.ty();
        for slot in 0..cells {
            let index = Linear::constant(slot);
            let point = words.start.advance(&index)?;
            let Some(expected) = self.observed_storage_point(state, &point, element)? else {
                return Ok(false);
            };
            let fold = FoldEvidence {
                point: packed.start.advance(&index.scale(width)?)?,
                count: Linear::constant(width),
                initial: Linear::constant(0),
                radix: 256,
                alphabet: FoldAlphabet::Consecutive(0),
                expected,
            };
            if !self.fold_holds(state, &fold)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

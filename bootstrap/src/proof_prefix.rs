// Copyright Bret Taylor

//! Bounded universal comparisons over a versioned sequence prefix.

use crate::{
    diagnostic::{Code, Diagnostic},
    ir::{Element, Ty},
    linear::Linear,
};

use super::lex_rank::LexArena;
use super::sequence::RangeKind;
use super::{
    Check, Checker, Comparison, ProofStorage, Prop, RangeEquality, Sequence, SequencePoint,
    SequenceSpan, State, Term, Word,
};

const MAX_PREFIX_EVIDENCE: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrefixProjection {
    Integer(Ty),
    StridedByte(u64),
    Record {
        offset: usize,
        ty: Ty,
        record: Ty,
    },
    RecordPair {
        first: (usize, Ty),
        second: (usize, Ty),
        record: Ty,
        difference: bool,
    },
    LexRank {
        record: Ty,
        fields: [usize; 3],
        bytes: usize,
    },
}

impl PrefixProjection {
    pub(super) fn is_record(self) -> bool {
        matches!(
            self,
            Self::Record { .. } | Self::RecordPair { .. } | Self::LexRank { .. }
        )
    }

    pub(crate) fn element(self) -> Check<Element> {
        match self {
            Self::Integer(Ty::Unsigned(width)) => Ok(Element::Unsigned(width)),
            Self::Integer(Ty::Signed(width)) => Ok(Element::Signed(width)),
            Self::StridedByte(_) => Ok(Element::Unsigned(8)),
            Self::Record {
                record: Ty::Aggregate { id, words },
                ..
            }
            | Self::RecordPair {
                record: Ty::Aggregate { id, words },
                ..
            }
            | Self::LexRank {
                record: Ty::Aggregate { id, words },
                ..
            } => Ok(Element::Record { id, words }),
            _ => Err("invalid proof storage element".into()),
        }
    }
    fn physical_index(self, index: Linear) -> Check<Linear> {
        match self {
            Self::StridedByte(stride) => Ok(index.scale(i128::from(stride))?),
            _ => Ok(index),
        }
    }

    fn extent(self, count: Linear) -> Check<Linear> {
        match self {
            Self::StridedByte(stride) => Ok(self
                .physical_index(count)?
                .add(Linear::constant(1 - i128::from(stride)))?),
            _ => Ok(count),
        }
    }

    pub(super) fn record_value(self, state: &mut State, words: &[Word]) -> Check<Linear> {
        let mut read = |(offset, ty): (usize, Ty)| {
            let word = words
                .get(offset)
                .ok_or("universal field exceeds its record")?;
            state.integer_word(word.clone(), ty)
        };
        match self {
            Self::Record { offset, ty, .. } => read((offset, ty)),
            Self::RecordPair {
                first,
                second,
                difference,
                ..
            } => {
                let first = read(first)?;
                let second = read(second)?;
                Ok(if difference {
                    first.sub(second)?
                } else {
                    first.add(second)?
                })
            }
            Self::Integer(_) | Self::StridedByte(_) | Self::LexRank { .. } => {
                Err("integer prefix has no record field".into())
            }
        }
    }
}

#[derive(Debug)]
pub enum PrefixRhs {
    Fixed(Term),
    Index,
    Adjacent,
    HeapChild(u8),
    Lookup {
        local: usize,
        storage_offset: Option<usize>,
        projection: PrefixProjection,
        index: PrefixProjection,
        positional: bool,
    },
}

#[derive(Debug)]
pub struct PrefixMaskSpec {
    pub local: usize,
    pub shift: Option<Box<Term>>,
    pub projection: PrefixProjection,
}

#[derive(Clone, PartialEq, Eq)]
struct PrefixMask {
    version: usize,
    displacement: Linear,
    projection: PrefixProjection,
}

#[derive(Debug)]
pub struct PrefixSpec {
    pub local: usize,
    pub storage_offset: Option<usize>,
    pub entry: bool,
    pub bound: Term,
    pub shift: Option<Box<Term>>,
    pub projection: PrefixProjection,
    pub comparison: Comparison,
    pub rhs: PrefixRhs,
    pub lower: Option<Box<Term>>,
    pub excluded: Option<Box<Term>>,
    pub mask: Option<PrefixMaskSpec>,
    pub witness: Option<Term>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct PrefixEvidence {
    version: usize,
    start: Linear,
    end: Linear,
    projection: PrefixProjection,
    lex_arena: Option<LexArena>,
    mask: Option<PrefixMask>,
    comparison: Comparison,
    rhs: Threshold,
    excluded: Option<Linear>,
}

#[derive(Clone, PartialEq, Eq)]
enum Threshold {
    Fixed(Linear),
    Boolean(Prop),
    RelativeTo(Linear),
    Adjacent,
    HeapChild { offset: u8, origin: Linear },
    Lookup(Box<LookupThreshold>),
}

#[derive(Clone, PartialEq, Eq)]
struct LookupThreshold {
    source: SequencePoint,
    length: Linear,
    projection: PrefixProjection,
    index: PrefixProjection,
    rank_origin: Option<Linear>,
}

impl Threshold {
    fn second_index(&self, index: &Linear, origin: &Linear) -> Check<Option<Linear>> {
        Ok(match self {
            Self::Adjacent => Some(index.clone().add(Linear::constant(1))?),
            Self::HeapChild { offset, .. } => Some(
                index
                    .clone()
                    .scale(2)?
                    .sub(origin.clone())?
                    .add(Linear::constant(i128::from(*offset)))?,
            ),
            Self::Fixed(_) | Self::Boolean(_) | Self::RelativeTo(_) | Self::Lookup(_) => None,
        })
    }

    fn origin<'a>(&'a self, start: &'a Linear) -> &'a Linear {
        match self {
            Self::HeapChild { origin, .. } => origin,
            _ => start,
        }
    }

    fn is_pair(&self) -> bool {
        matches!(self, Self::Adjacent | Self::HeapChild { .. })
    }
}

fn heap_child_read_extent(count: Linear, offset: u8) -> Check<Linear> {
    Ok(count
        .scale(2)?
        .add(Linear::constant(i128::from(offset) - 1))?)
}

impl PrefixEvidence {
    fn comparison(&self, point: Linear, value: Linear) -> Check<Prop> {
        let threshold = match &self.rhs {
            Threshold::Fixed(value) => value.clone(),
            Threshold::RelativeTo(start) => point.sub(start.clone())?,
            Threshold::Boolean(_)
            | Threshold::Adjacent
            | Threshold::HeapChild { .. }
            | Threshold::Lookup(_) => {
                return Err("sequence comparison requires another point observation".into());
            }
        };
        Ok(Prop::Compare(self.comparison, value.sub(threshold)?))
    }

    fn admits(&self, index: &Linear) -> Check<Prop> {
        let bounds = inside(index, &self.start, &self.end)?;
        exclude(bounds, index, self.excluded.as_ref())
    }

    fn same_lane_and_comparison(&self, other: &Self) -> bool {
        (self.mask.is_none() || self.mask == other.mask)
            && self.projection == other.projection
            && self.lex_arena == other.lex_arena
            && self.comparison == other.comparison
    }
}

impl State {
    pub(super) fn has_prefix_at_version(&self, version: usize) -> bool {
        self.prefixes.iter().any(|prefix| prefix.version == version)
    }
}

impl Checker<'_> {
    pub(super) fn byte_span_equals(
        &mut self,
        state: &State,
        start: SequencePoint,
        count: Linear,
        value: u8,
    ) -> Check<bool> {
        if self.equal_index(state, &count, &Linear::constant(0))? {
            return Ok(true);
        }
        self.prefix_covered(
            state,
            &PrefixEvidence {
                version: start.version,
                end: start.index.clone().add(count)?,
                start: start.index,
                projection: PrefixProjection::Integer(Ty::Unsigned(8)),
                lex_arena: None,
                mask: None,
                comparison: Comparison::Equal,
                rhs: Threshold::Fixed(Linear::constant(i128::from(value))),
                excluded: None,
            },
        )
    }

    pub(super) fn positive_slot_span_holds(
        &mut self,
        state: &State,
        start: SequencePoint,
        count: Linear,
    ) -> Check<bool> {
        self.prefix_evidence_covered(
            state,
            &PrefixEvidence {
                version: start.version,
                end: start.index.clone().add(count)?,
                start: start.index,
                projection: PrefixProjection::Integer(Ty::Unsigned(64)),
                lex_arena: None,
                mask: None,
                comparison: Comparison::Greater,
                rhs: Threshold::Fixed(Linear::constant(0)),
                excluded: None,
            },
        )
    }
}

impl Checker<'_> {
    /// A scoped universal can observe the same cells as a specialized prefix.
    /// Require the exact view version, lane, comparison, and covered interval.
    pub(super) fn quantified_prefix_holds(
        &mut self,
        state: &State,
        claim: &super::quantified::LogicalBody,
    ) -> Check<bool> {
        use super::quantified::{LogicalBody, LogicalSequence, LogicalTerm};
        let LogicalBody::Quantify {
            existential: false,
            extent,
            body,
        } = claim
        else {
            return Ok(false);
        };
        let LogicalBody::Compare(
            op,
            LogicalTerm::Read {
                sequence,
                index,
                ty,
                projection,
            },
            LogicalTerm::Free(rhs),
        ) = body.as_ref()
        else {
            return Ok(false);
        };
        if !matches!(index.as_ref(), LogicalTerm::Bound(0)) {
            return Ok(false);
        }
        let (point, length) = sequence.parts();
        let bound = match extent {
            LogicalTerm::Free(bound) => bound,
            LogicalTerm::SequenceLength(value) if matches!(value.as_ref(), LogicalSequence::View { place, .. } if place == sequence) => {
                length
            }
            _ => return Ok(false),
        };
        if !self.cache.search_implication(&state.facts, bound)?
            || !self
                .cache
                .search_implication(&state.facts, &length.clone().sub(bound.clone())?)?
        {
            return Ok(false);
        }
        let projection = match projection {
            Some((record, offset)) => PrefixProjection::Record {
                record: *record,
                offset: *offset,
                ty: *ty,
            },
            None => PrefixProjection::Integer(*ty),
        };
        let end = point.index.clone().add(bound.clone())?;
        for known in &state.prefixes {
            if known.version == point.version
                && known.projection == projection
                && known.mask.is_none()
                && known.excluded.is_none()
                && known.comparison == *op
                && matches!(&known.rhs, Threshold::Fixed(value) if value == rhs)
                && self.cache.search_implication(
                    &state.facts,
                    &point.index.clone().sub(known.start.clone())?,
                )?
                && self
                    .cache
                    .search_implication(&state.facts, &known.end.clone().sub(end.clone())?)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn apply_prefix(
        &mut self,
        mut state: State,
        spec: &PrefixSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        // A conditional summary can leave infeasible paths in the worklist.
        // Drop them before instantiation splits a disequality into two arms.
        if spec.witness.is_some()
            && self
                .cache
                .search_implication(&state.facts, &Linear::constant(-1))?
        {
            return Ok(vec![]);
        }
        let entry_view = old || spec.entry;
        let view = if let Some(offset) = spec.storage_offset {
            let element = spec.projection.element()?;
            let place = ProofStorage {
                local: spec.local,
                offset: Some(offset),
                old: entry_view,
            };
            state.storage_owner(place, element)?.initialized
        } else {
            state.local_at(spec.local, entry_view)?.sequence_view()?
        };
        let bound = self.proof_term(&mut state, &spec.bound, old)?;
        let span = spec.projection.extent(bound.clone())?;
        let shift = if let Some(term) = &spec.shift {
            let shift = self.proof_term(&mut state, term, old)?;
            if truth {
                let Some(next) = state.add_fact(shift.clone()) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.implies(&state.facts, &shift)? {
                return Ok(vec![state]);
            }
            Some(shift)
        } else {
            None
        };
        let window = match &shift {
            Some(shift) => shift.clone().add(span.clone())?,
            None => span.clone(),
        };
        let window = match spec.rhs {
            PrefixRhs::Adjacent => window.add(Linear::constant(1))?,
            PrefixRhs::HeapChild(offset) => heap_child_read_extent(window, offset)?,
            _ => window,
        };
        let extent = view.length.clone().sub(window)?;
        if truth {
            let Some(next) = state.add_fact(extent) else {
                return Ok(vec![]);
            };
            state = next;
        } else if !self.cache.implies(&state.facts, &extent)? {
            return Ok(vec![state]);
        }
        let lower = if let Some(term) = &spec.lower {
            let lower = self.proof_term(&mut state, term, old)?;
            if truth {
                let Some(next) = state.add_fact(lower.clone()) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.implies(&state.facts, &lower)? {
                return Ok(vec![state]);
            }
            lower
        } else {
            Linear::constant(0)
        };
        let mask_view = if let Some(mask) = &spec.mask {
            let masked = state.local_at(mask.local, old)?.sequence_view()?;
            let begin = if let Some(term) = &mask.shift {
                self.proof_term(&mut state, term, old)?
            } else {
                Linear::constant(0)
            };
            for obligation in [
                begin.clone(),
                masked
                    .length
                    .clone()
                    .sub(begin.clone())?
                    .sub(bound.clone())?
                    .sub(Linear::constant(1))?,
            ] {
                if truth {
                    let Some(next) = state.add_fact(obligation) else {
                        return Ok(vec![]);
                    };
                    state = next;
                } else if !self.cache.implies(&state.facts, &obligation)? {
                    return Ok(vec![state]);
                }
            }
            Some((masked, begin, mask.projection))
        } else {
            None
        };
        let witness = spec
            .witness
            .as_ref()
            .map(|term| self.proof_term(&mut state, term, old))
            .transpose()?;
        let excluded = spec
            .excluded
            .as_ref()
            .map(|term| self.proof_term(&mut state, term, old))
            .transpose()?;
        if let Some(witness) = &witness {
            let bounds = inside(witness, &lower, &bound)?;
            let in_range = exclude(bounds, witness, excluded.as_ref())?;
            if !self.prefix_implied(&state, &in_range)? {
                return if truth {
                    Err("universal witness may be out of range".into())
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
        let start = state
            .sequence_point(
                &view,
                shift.clone().unwrap_or_else(|| Linear::constant(0)),
                entry_view,
            )?
            .ok_or("universal prefix needs a tracked sequence backing")?;
        let rhs = match &spec.rhs {
            PrefixRhs::Fixed(term)
                if matches!(
                    spec.projection,
                    PrefixProjection::Record { ty: Ty::Bool, .. }
                ) =>
            {
                Threshold::Boolean(self.proof_boolean_term(&mut state, term, old)?)
            }
            PrefixRhs::Fixed(term) => Threshold::Fixed(self.proof_term(&mut state, term, old)?),
            PrefixRhs::Index => Threshold::RelativeTo(start.index.clone()),
            PrefixRhs::Adjacent => Threshold::Adjacent,
            PrefixRhs::HeapChild(offset) => Threshold::HeapChild {
                offset: *offset,
                origin: start.index.clone(),
            },
            PrefixRhs::Lookup {
                local,
                storage_offset,
                projection,
                index,
                positional,
            } => {
                let view = if let Some(offset) = storage_offset {
                    state
                        .storage_owner(
                            ProofStorage {
                                local: *local,
                                offset: Some(*offset),
                                old,
                            },
                            projection.element()?,
                        )?
                        .initialized
                } else {
                    state.local_at(*local, old)?.sequence_view()?
                };
                let source = state
                    .sequence_point(&view, Linear::constant(0), old)?
                    .ok_or("lookup universal requires a tracked source sequence")?;
                if *positional {
                    let fits = view.length.clone().sub(bound.clone())?;
                    if truth {
                        let Some(next) = state.add_fact(fits) else {
                            return Ok(vec![]);
                        };
                        state = next;
                    } else if !self.cache.implies(&state.facts, &fits)? {
                        return Ok(vec![state]);
                    }
                }
                Threshold::Lookup(Box::new(LookupThreshold {
                    source,
                    length: view.length,
                    projection: *projection,
                    index: *index,
                    rank_origin: positional.then(|| start.index.clone()),
                }))
            }
        };
        let excluded = excluded
            .map(|point| start.index.clone().add(point))
            .transpose()?;
        // Restrict the parents while retaining the original view origin
        // for the absolute child coordinates and the excluded parent.
        let origin = start.index;
        let (projection, lex_arena) = match spec.projection {
            PrefixProjection::LexRank {
                record,
                fields,
                bytes,
            } => (
                PrefixProjection::LexRank {
                    record,
                    fields,
                    bytes: 0,
                },
                Some(LexArena::new(
                    &state,
                    &state.local_at(bytes, old)?.sequence_view()?,
                    old,
                )?),
            ),
            projection => (projection, None),
        };
        let mask = if let Some((masked, begin, projection)) = &mask_view {
            let point = state
                .sequence_point(masked, begin.clone(), old)?
                .ok_or("masked prefix needs a tracked mask view")?;
            Some(PrefixMask {
                version: point.version,
                displacement: point.index.sub(origin.clone())?,
                projection: *projection,
            })
        } else {
            None
        };
        let claim = PrefixEvidence {
            version: start.version,
            end: origin.clone().add(span)?,
            start: if spec.lower.is_some() {
                origin.clone().add(lower)?
            } else {
                origin.clone()
            },
            projection,
            lex_arena,
            mask,
            comparison: spec.comparison,
            rhs,
            excluded,
        };
        if !truth {
            return Ok(if self.prefix_covered(&state, &claim)? {
                vec![]
            } else {
                vec![state]
            });
        }
        if let Some(witness) = witness {
            // An instance reaches this branch only after its assertion, and
            // hence the universal and the witness bounds, have been checked.
            let point = origin
                .clone()
                .add(claim.projection.physical_index(witness.clone())?)?;
            let index = match shift {
                Some(shift) => shift.add(witness)?,
                None => witness,
            };
            if let Threshold::Boolean(threshold) = &claim.rhs {
                let PrefixProjection::Record {
                    record,
                    offset,
                    ty: Ty::Bool,
                } = claim.projection
                else {
                    return Err("boolean universal needs a boolean record field".into());
                };
                let words =
                    self.read_record_sequence(&mut state, &view, index, record, entry_view)?;
                let word = words
                    .get(offset)
                    .ok_or("universal field exceeds its record")?;
                let value = state.boolean_word(word.clone())?;
                let comparison = Prop::EqualBool(
                    Box::new(value),
                    Box::new(threshold.clone()),
                    claim.comparison == Comparison::Equal,
                );
                return self.assume(state, &comparison, true);
            }
            let value =
                self.projected_prefix_point(&mut state, &view, index.clone(), &claim, entry_view)?;
            if let Threshold::Lookup(lookup) = &claim.rhs {
                let words = self.read_record_sequence(
                    &mut state,
                    &view,
                    index,
                    claim.projection.element()?.ty(),
                    entry_view,
                )?;
                let relative = lookup.index.record_value(&mut state, &words)?;
                // A checked universal instance includes a valid lookup index.
                // Record the source extent before examining the source field.
                let bounds = inside(&relative, &Linear::constant(0), &lookup.length)?;
                let mut paths = Vec::new();
                for mut path in self.assume(state, &bounds, true)? {
                    let Some(comparison) = self.lookup_comparison(
                        &mut path,
                        &claim,
                        &point,
                        value.clone(),
                        relative.clone(),
                    )?
                    else {
                        return Err("universal lookup index is not established in bounds after instantiation".into());
                    };
                    paths.extend(self.assume(path, &comparison, true)?);
                }
                return Ok(paths);
            }
            let comparison =
                if let Some(next) = claim.rhs.second_index(&index, &Linear::constant(0))? {
                    let neighbor = if matches!(claim.rhs, Threshold::HeapChild { .. })
                        && claim.lex_arena.is_none()
                    {
                        self.read_projected_storage_point(
                            &mut state,
                            &view,
                            next,
                            Ty::Unsigned(64),
                            false,
                        )?
                    } else {
                        self.projected_prefix_point(&mut state, &view, next, &claim, entry_view)?
                    };
                    Prop::Compare(claim.comparison, value.sub(neighbor)?)
                } else {
                    claim.comparison(point.clone(), value)?
                };
            let comparison = if let Some((masked, begin, projection)) = mask_view {
                let relative = point.sub(origin)?;
                let first = begin.add(relative)?;
                let second = first.clone().add(Linear::constant(1))?;
                let one = self.prefix_point(&mut state, &masked, first, projection, old)?;
                let two = self.prefix_point(&mut state, &masked, second, projection, old)?;
                union(
                    Prop::Compare(Comparison::NotEqual, one.sub(two)?),
                    comparison,
                )
            } else {
                comparison
            };
            return self.assume(state, &comparison, true);
        }
        remember_prefix(&mut state, claim)?;
        Ok(vec![state])
    }

    pub(super) fn record_byte_repeat(
        &mut self,
        state: &State,
        view: &Sequence,
        value: Linear,
    ) -> Check<()> {
        if let Some(point) = state.sequence_point(view, Linear::constant(0), false)? {
            self.byte_repeats
                .insert(point.version, (view.length.clone(), value));
        }
        Ok(())
    }

    pub(super) fn preserve_prefixes_after_write(
        &mut self,
        state: &mut State,
        written: &SequenceSpan,
        version: usize,
    ) -> Check<()> {
        let mut preserved = Vec::new();
        for claim in &state.prefixes {
            if claim.version != written.start.version {
                continue;
            }
            self.step()?;
            let length = claim.end.clone().sub(claim.start.clone())?;
            let length = match claim.rhs {
                Threshold::Adjacent => length.add(Linear::constant(1))?,
                Threshold::HeapChild { offset, ref origin } => {
                    if origin == &claim.start {
                        heap_child_read_extent(length, offset)?
                    } else {
                        let end =
                            heap_child_read_extent(claim.end.clone().sub(origin.clone())?, offset)?;
                        origin.clone().add(end)?.sub(claim.start.clone())?
                    }
                }
                _ => length,
            };
            let mut next = claim.clone();
            next.version = version;
            if self.disjoint_span(state, &claim.start, &length, written)? {
                preserved.push(next);
                continue;
            }
            if matches!(claim.projection, PrefixProjection::StridedByte(_)) {
                if self.strided_write_disjoint(state, claim, written)? {
                    preserved.push(next);
                }
                continue;
            }
            if claim.rhs.is_pair() {
                // A pair may read outside its interval of first positions.
                continue;
            }
            // An interior write leaves two independent intervals. A relative
            // comparison keeps its original view origin in both intervals.
            let start = &written.start.index;
            let end = start.clone().add(written.count.clone())?;
            if self
                .cache
                .search_implication(&state.facts, &start.clone().sub(claim.start.clone())?)?
                && self
                    .cache
                    .search_implication(&state.facts, &claim.end.clone().sub(end.clone())?)?
            {
                if start != &claim.start {
                    let mut before = next.clone();
                    before.end = start.clone();
                    preserved.push(before);
                }
                if end != claim.end {
                    next.start = end;
                    preserved.push(next);
                }
            }
        }
        for claim in preserved {
            remember_prefix(state, claim)?;
        }
        Ok(())
    }

    fn strided_write_disjoint(
        &mut self,
        state: &State,
        claim: &PrefixEvidence,
        written: &SequenceSpan,
    ) -> Check<bool> {
        let mut state = state.clone();
        let relative = self.fresh_integer(&mut state, Ty::Unsigned(64))?;
        let point = claim
            .start
            .clone()
            .add(claim.projection.physical_index(relative)?)?;
        let active = inside(&point, &claim.start, &claim.end)?;
        let write_end = written.start.index.clone().add(written.count.clone())?;
        let outside = Prop::Or(
            Box::new(Prop::Compare(
                Comparison::Less,
                point.clone().sub(written.start.index.clone())?,
            )),
            Box::new(Prop::Compare(
                Comparison::GreaterEqual,
                point.sub(write_end)?,
            )),
        );
        for path in self.assume(state, &active, true)? {
            if !self.prefix_implied(&path, &outside)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn prefix_implies(
        &mut self,
        state: &State,
        known: &PrefixEvidence,
        requested: &PrefixEvidence,
    ) -> Check<bool> {
        if !known.same_lane_and_comparison(requested)
            || matches!(known.projection, PrefixProjection::StridedByte(_))
                && known.start != requested.start
        {
            return Ok(false);
        }
        if known.rhs == requested.rhs {
            return Ok(true);
        }
        let (Threshold::Fixed(previous), Threshold::Fixed(limit)) = (&known.rhs, &requested.rhs)
        else {
            return Ok(false);
        };
        let weakens = match requested.comparison {
            Comparison::Less | Comparison::LessEqual => limit.clone().sub(previous.clone())?,
            Comparison::Greater | Comparison::GreaterEqual => {
                previous.clone().sub(limit.clone())?
            }
            _ => return Ok(false),
        };
        self.cache.search_implication(&state.facts, &weakens)
    }

    fn prefix_covered(&mut self, state: &State, goal: &PrefixEvidence) -> Check<bool> {
        if self.paired_complement_order(state, goal)?
            || self.permuted_prefix_covered(state, goal)?
            || self.prefix_evidence_covered(state, goal)?
            || self.shifted_byte_prefix_covered(state, goal)?
        {
            return Ok(true);
        }
        let Threshold::Fixed(value) = &goal.rhs else {
            return Ok(false);
        };
        if goal.projection != PrefixProjection::Integer(Ty::Unsigned(8))
            || goal.comparison != Comparison::Equal
            || !value.terms.is_empty()
            || !(0..=255).contains(&value.constant)
            || goal.excluded.is_some()
        {
            return Ok(false);
        }
        if let Some((length, initial)) = self.byte_repeats.get(&goal.version)
            && value == initial
            && self.cache.search_implication(&state.facts, &goal.start)?
            && self
                .cache
                .search_implication(&state.facts, &length.clone().sub(goal.end.clone())?)?
        {
            return Ok(true);
        }
        let count = goal.end.clone().sub(goal.start.clone())?;
        for known in &state.prefixes {
            if known.version >= goal.version
                || known.excluded.is_some()
                || !self.prefix_implies(state, known, goal)?
                || !self.cache.search_implication(
                    &state.facts,
                    &goal.start.clone().sub(known.start.clone())?,
                )?
                || !self
                    .cache
                    .search_implication(&state.facts, &known.end.clone().sub(goal.end.clone())?)?
            {
                continue;
            }
            let frame = RangeEquality::bytes(
                SequencePoint {
                    version: goal.version,
                    index: goal.start.clone(),
                },
                SequencePoint {
                    version: known.version,
                    index: goal.start.clone(),
                },
                count.clone(),
            );
            if self.range_holds(state, &frame)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn shifted_byte_prefix_covered(&mut self, state: &State, goal: &PrefixEvidence) -> Check<bool> {
        if goal.projection != PrefixProjection::Integer(Ty::Unsigned(8))
            || !matches!(goal.rhs, Threshold::Fixed(_))
            || goal.excluded.is_some()
            || goal.mask.is_some()
        {
            return Ok(false);
        }
        for range in state
            .ranges
            .iter()
            .filter(|range| range.kind == RangeKind::Bytes)
        {
            for (destination, source) in [
                (&range.destination, &range.source),
                (&range.source, &range.destination),
            ] {
                if destination.version != goal.version {
                    continue;
                }
                // Check both ends of the window before translating it to the
                // matching coordinates in the other immutable content version.
                let offset = goal.start.clone().sub(destination.index.clone())?;
                let end = goal.end.clone().sub(destination.index.clone())?;
                let translated_start = source.index.clone().add(offset.clone())?;
                let translated_end = source.index.clone().add(end.clone())?;
                for known in &state.prefixes {
                    self.step()?;
                    if known.version == source.version
                        && known.excluded.is_none()
                        && self.prefix_implies(state, known, goal)?
                        && self.cache.search_implication(&state.facts, &offset)?
                        && self.cache.search_implication(
                            &state.facts,
                            &range.count.clone().sub(end.clone())?,
                        )?
                        && self.cache.search_implication(
                            &state.facts,
                            &translated_start.clone().sub(known.start.clone())?,
                        )?
                        && self.cache.search_implication(
                            &state.facts,
                            &known.end.clone().sub(translated_end.clone())?,
                        )?
                    {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn permuted_prefix_covered(&mut self, state: &State, goal: &PrefixEvidence) -> Check<bool> {
        if goal.excluded.is_some()
            || !matches!(goal.rhs, Threshold::Fixed(_) | Threshold::Lookup(_))
            || !matches!(
                goal.projection,
                PrefixProjection::Record { .. } | PrefixProjection::RecordPair { .. }
            )
            || !state
                .pair_changes
                .iter()
                .any(|change| change.changes_version_to(goal.version))
        {
            return Ok(false);
        }
        let element = goal.projection.element()?;
        for known in &state.prefixes {
            if known.version == goal.version
                || known.excluded.is_some()
                || !self.prefix_implies(state, known, goal)?
                || !self.cache.search_implication(
                    &state.facts,
                    &goal.start.clone().sub(known.start.clone())?,
                )?
                || !self
                    .cache
                    .search_implication(&state.facts, &known.end.clone().sub(goal.end.clone())?)?
            {
                continue;
            }
            let window = SequenceSpan {
                start: SequencePoint {
                    version: known.version,
                    index: known.start.clone(),
                },
                count: known.end.clone().sub(known.start.clone())?,
            };
            if let Threshold::Lookup(lookup) = &goal.rhs
                && let Some(origin) = &lookup.rank_origin
            {
                for group in self.single_permutation_steps(state, &window, goal.version, element)? {
                    let rank = group.start.index.sub(origin.clone())?;
                    let first = lookup.source.index.clone().add(rank)?;
                    let end = first.clone().add(group.count)?;
                    if self.uniform_record_window(
                        state,
                        lookup.source.version,
                        lookup.projection,
                        &first,
                        &end,
                    )? {
                        return Ok(true);
                    }
                }
            } else if self.single_permutation_reaches(state, window, goal.version, element)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn uniform_record_window(
        &mut self,
        state: &State,
        version: usize,
        lane: PrefixProjection,
        first: &Linear,
        end: &Linear,
    ) -> Check<bool> {
        for known in &state.prefixes {
            if known.version == version
                && known.projection == lane
                && known.excluded.is_none()
                && known.mask.is_none()
                && matches!(known.rhs, Threshold::Fixed(_))
                && known.comparison == Comparison::Equal
                && self
                    .cache
                    .search_implication(&state.facts, &first.clone().sub(known.start.clone())?)?
                && self
                    .cache
                    .search_implication(&state.facts, &known.end.clone().sub(end.clone())?)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn paired_complement_order(&mut self, state: &State, goal: &PrefixEvidence) -> Check<bool> {
        let PrefixProjection::Record { record, offset, ty } = goal.projection else {
            return Ok(false);
        };
        if goal.rhs != Threshold::Adjacent || goal.excluded.is_some() {
            return Ok(false);
        }
        let comparison = match goal.comparison {
            Comparison::GreaterEqual => Comparison::LessEqual,
            Comparison::LessEqual => Comparison::GreaterEqual,
            _ => return Ok(false),
        };
        let count = goal.end.clone().sub(goal.start.clone())?;
        for fact in &state.pair_sums {
            self.step()?;
            let Some((keys, rows, bound)) =
                fact.origins_for_row_field(goal.version, record, (offset, ty))
            else {
                continue;
            };
            let shift = goal.start.clone().sub(rows.index.clone())?;
            // Both observations of each adjacent claim must be inside the sum prefix.
            let tail = bound
                .clone()
                .sub(shift.clone())?
                .sub(count.clone())?
                .sub(Linear::constant(1))?;
            if !self.cache.search_implication(&state.facts, &shift)?
                || !self.cache.search_implication(&state.facts, &tail)?
            {
                continue;
            }
            let start = keys.index.clone().add(shift)?;
            let key_order = PrefixEvidence {
                version: keys.version,
                end: start.clone().add(count.clone())?,
                start,
                projection: PrefixProjection::Integer(Ty::Unsigned(64)),
                lex_arena: None,
                comparison,
                rhs: Threshold::Adjacent,
                excluded: None,
                mask: None,
            };
            if self.prefix_evidence_covered(state, &key_order)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn prefix_evidence_covered(&mut self, state: &State, goal: &PrefixEvidence) -> Check<bool> {
        // A cross-version prefix must cover the whole goal through aligned element equality.
        for fact in &state.prefixes {
            self.step()?;
            let same_version = goal.version == fact.version;
            if (same_version || !goal.rhs.is_pair() && !state.ranges.is_empty())
                && (fact.excluded.is_none() || fact.excluded == goal.excluded)
                && self.prefix_implies(state, fact, goal)?
                && self.cache.search_implication(
                    &state.facts,
                    &goal.start.clone().sub(fact.start.clone())?,
                )?
                && self
                    .cache
                    .search_implication(&state.facts, &fact.end.clone().sub(goal.end.clone())?)?
                && (same_version
                    || self.aligned_frame_holds(
                        state,
                        SequenceSpan {
                            start: SequencePoint {
                                version: goal.version,
                                index: goal.start.clone(),
                            },
                            count: goal.end.clone().sub(goal.start.clone())?,
                        },
                        fact.version,
                        goal.projection.element()?,
                    )?)
            {
                return Ok(true);
            }
        }
        let mut state = state.clone();
        // A fresh relative index ranges over all admitted indices, and
        // absolute offsets use mathematical rather than wrapping arithmetic.
        let relative = self.fresh_integer(&mut state, Ty::Unsigned(64))?;
        let index = goal
            .start
            .clone()
            .add(goal.projection.physical_index(relative)?)?;
        let admitted = goal.admits(&index)?;
        let guarded = goal.excluded.is_some()
            && state.prefixes.iter().any(|fact| {
                fact.version != goal.version
                    && fact.rhs == goal.rhs
                    && fact
                        .excluded
                        .as_ref()
                        .is_some_and(|hole| hole != fact.rhs.origin(&fact.start))
            });
        'samples: for mut state in self.assume(state, &admitted, true)? {
            let mut covered = self.masked_seams(&mut state, goal, &index)?;
            if guarded {
                covered = self.add_prefix_points(&mut state, goal, &index, covered, true)?;
            }
            for fact in &state.prefixes {
                self.step()?;
                if (fact.version != goal.version && state.ranges.is_empty())
                    || !self.prefix_implies(&state, fact, goal)?
                {
                    continue;
                }
                if fact.version == goal.version {
                    covered = union(covered, fact.admits(&index)?);
                    continue;
                }
                let frames = self.aligned_frame_parts(
                    &state,
                    goal.version,
                    fact.version,
                    goal.projection.element()?,
                )?;
                if let Some(child) = goal
                    .rhs
                    .second_index(&index, goal.rhs.origin(&goal.start))?
                {
                    let mut parent_frame = Prop::Truth(false);
                    let mut child_frame = Prop::Truth(false);
                    for frame in &frames {
                        let start = &frame.start.index;
                        let end = start.clone().add(frame.count.clone())?;
                        parent_frame = union(parent_frame, inside(&index, start, &end)?);
                        child_frame = union(child_frame, inside(&child, start, &end)?);
                    }
                    let domain = fact.admits(&index)?;
                    if guarded
                        && self.guarded_implied(&state, &union(covered.clone(), domain.clone()))?
                        && self.guarded_implied(
                            &state,
                            &union(covered.clone(), parent_frame.clone()),
                        )?
                        && self
                            .guarded_implied(&state, &union(covered.clone(), child_frame.clone()))?
                    {
                        continue 'samples;
                    }
                    let both = Prop::And(Box::new(parent_frame), Box::new(child_frame));
                    covered = union(covered, Prop::And(Box::new(domain), Box::new(both)));
                    continue;
                }
                for frame in frames {
                    let end = frame.start.index.clone().add(frame.count)?;
                    let span = inside(&index, &frame.start.index, &end)?;
                    let coverage = if fact.start == goal.start && fact.end == goal.end {
                        span
                    } else {
                        Prop::And(
                            Box::new(span),
                            Box::new(inside(&index, &fact.start, &fact.end)?),
                        )
                    };
                    covered = union(covered, coverage);
                }
            }
            if !guarded {
                covered = self.add_prefix_points(&mut state, goal, &index, covered, false)?;
            }
            let proved = if guarded {
                self.guarded_implied(&state, &covered)?
            } else {
                self.prefix_implied(&state, &covered)?
            };
            if !proved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn masked_seams(
        &mut self,
        state: &mut State,
        goal: &PrefixEvidence,
        sample: &Linear,
    ) -> Check<Prop> {
        let Some(mask) = &goal.mask else {
            return Ok(Prop::Truth(false));
        };
        let Some(records) = self.record_reads.get(&mask.version).cloned() else {
            return Ok(Prop::Truth(false));
        };
        let mut covered = Prop::Truth(false);
        for (point, row) in &records {
            let next = point.clone().add(Linear::constant(1))?;
            let Some(neighbor) = records.get(&next) else {
                continue;
            };
            let a = mask.projection.record_value(state, row)?;
            let b = mask.projection.record_value(state, neighbor)?;
            if self.prefix_implied(state, &Prop::Compare(Comparison::NotEqual, a.sub(b)?))? {
                let key = point.clone().sub(mask.displacement.clone())?;
                covered = union(
                    covered,
                    Prop::Compare(Comparison::Equal, sample.clone().sub(key)?),
                );
            }
        }
        Ok(covered)
    }

    fn add_prefix_points(
        &mut self,
        state: &mut State,
        goal: &PrefixEvidence,
        index: &Linear,
        mut covered: Prop,
        guarded: bool,
    ) -> Check<Prop> {
        if let Threshold::Boolean(threshold) = &goal.rhs {
            let PrefixProjection::Record {
                offset,
                ty: Ty::Bool,
                ..
            } = goal.projection
            else {
                return Err("boolean universal needs a boolean record field".into());
            };
            let observations = self
                .record_reads
                .get(&goal.version)
                .cloned()
                .unwrap_or_default();
            for (point, words) in observations {
                self.step()?;
                let word = words
                    .get(offset)
                    .ok_or("universal field exceeds its record")?;
                let value = state.boolean_word(word.clone())?;
                let comparison = Prop::EqualBool(
                    Box::new(value),
                    Box::new(threshold.clone()),
                    goal.comparison == Comparison::Equal,
                );
                if self.prefix_implied(state, &comparison)? {
                    covered = union(
                        covered,
                        Prop::Compare(Comparison::Equal, index.clone().sub(point)?),
                    );
                }
            }
            return Ok(covered);
        }
        let mut observations = self.prefix_observations(state, goal)?;
        if guarded {
            // A repaired incoming edge can have a retained parent and a
            // changed child. Read both from the requested content version.
            let mut previous_versions = Vec::new();
            let mut positions = Vec::new();
            let mut content = goal.version;
            while let Some(write) = self.sequence_writes.get(&content) {
                if write.start.version >= content {
                    break;
                }
                positions.push(write.start.index.clone());
                content = write.start.version;
                previous_versions.push(content);
            }
            let mut candidates = Vec::new();
            for version in previous_versions {
                if let Some(reads) = self.sequence_reads.get(&version) {
                    for (point, width, signed) in reads.keys() {
                        if *width == 64
                            && !signed
                            && goal
                                .rhs
                                .second_index(point, goal.rhs.origin(&goal.start))?
                                .is_some_and(|next| positions.contains(&next))
                        {
                            candidates.push(point.clone());
                        }
                    }
                }
            }
            for point in candidates {
                if let Some(value) = self.observed_heap_point(
                    state,
                    SequencePoint {
                        version: goal.version,
                        index: point.clone(),
                    },
                )? {
                    observations.push((point, value));
                }
            }
        }
        for (point, value) in &observations {
            self.step()?;
            let comparison =
                if let Some(next) = goal.rhs.second_index(point, goal.rhs.origin(&goal.start))? {
                    let neighbor = if let Some((_, value)) =
                        observations.iter().find(|(other, _)| *other == next)
                    {
                        Some(value.clone())
                    } else if guarded {
                        self.observed_heap_point(
                            state,
                            SequencePoint {
                                version: goal.version,
                                index: next,
                            },
                        )?
                    } else {
                        None
                    };
                    let Some(neighbor) = neighbor else {
                        continue;
                    };
                    Prop::Compare(goal.comparison, value.clone().sub(neighbor)?)
                } else if let Threshold::Lookup(lookup) = &goal.rhs {
                    let location = SequencePoint {
                        version: goal.version,
                        index: point.clone(),
                    };
                    let Some(words) =
                        self.observed_record_point(state, location, goal.projection.element()?)?
                    else {
                        continue;
                    };
                    let relative = lookup.index.record_value(state, &words)?;
                    let Some(comparison) =
                        self.lookup_comparison(state, goal, point, value.clone(), relative)?
                    else {
                        continue;
                    };
                    comparison
                } else {
                    goal.comparison(point.clone(), value.clone())?
                };
            if self.prefix_implied(state, &comparison)? {
                covered = union(
                    covered,
                    Prop::Compare(Comparison::Equal, index.clone().sub(point.clone())?),
                );
            }
        }
        Ok(covered)
    }

    fn lookup_comparison(
        &mut self,
        state: &mut State,
        goal: &PrefixEvidence,
        point: &Linear,
        value: Linear,
        relative: Linear,
    ) -> Check<Option<Prop>> {
        let Threshold::Lookup(lookup) = &goal.rhs else {
            return Ok(None);
        };
        let LookupThreshold {
            source,
            length,
            projection,
            rank_origin,
            ..
        } = lookup.as_ref();
        let bounds = inside(&relative, &Linear::constant(0), length)?;
        if !self.prefix_implied(state, &bounds)? {
            return Ok(None);
        }
        let location = source.advance(&relative)?;
        let record = projection.element()?.ty();
        let words = self.read_record_point(state, location, record)?;
        let target = projection.record_value(state, &words)?;
        let value = if let Some(origin) = rank_origin {
            let rank = point.clone().sub(origin.clone())?;
            if !self.prefix_implied(state, &inside(&rank, &Linear::constant(0), length)?)? {
                return Ok(None);
            }
            let words = self.read_record_point(state, source.advance(&rank)?, record)?;
            projection.record_value(state, &words)?
        } else {
            value
        };
        Ok(Some(Prop::Compare(goal.comparison, value.sub(target)?)))
    }

    fn guarded_implied(&mut self, state: &State, claim: &Prop) -> Check<bool> {
        self.guarded_contradiction(state.clone(), vec![(claim, false)])
    }

    fn guarded_contradiction(
        &mut self,
        state: State,
        mut pending: Vec<(&Prop, bool)>,
    ) -> Check<bool> {
        self.step()?;
        let Some((claim, truth)) = pending.pop() else {
            return self
                .cache
                .search_implication(&state.facts, &Linear::constant(-1));
        };
        if let Prop::And(left, right) | Prop::Or(left, right) = claim {
            let both = matches!(claim, Prop::And(..)) == truth;
            if both {
                pending.push((right, truth));
                pending.push((left, truth));
                return self.guarded_contradiction(state, pending);
            }
            let mut alternative = pending.clone();
            alternative.push((left, truth));
            pending.push((right, truth));
            return Ok(self.guarded_contradiction(state.clone(), alternative)?
                && self.guarded_contradiction(state, pending)?);
        }
        for next in self.assume(state, claim, truth)? {
            if !self
                .cache
                .search_implication(&next.facts, &Linear::constant(-1))?
                && !self.guarded_contradiction(next, pending.clone())?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn prefix_implied(&mut self, state: &State, claim: &Prop) -> Check<bool> {
        for counterexample in self.assume(state.clone(), claim, false)? {
            if !self
                .cache
                .search_implication(&counterexample.facts, &Linear::constant(-1))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn prefix_observations(
        &mut self,
        state: &mut State,
        claim: &PrefixEvidence,
    ) -> Check<Vec<(Linear, Linear)>> {
        match claim.projection {
            projection @ (PrefixProjection::Integer(_) | PrefixProjection::StridedByte(_)) => {
                let ty = projection.element()?.ty();
                let bits = ty.integer_bits().ok_or("invalid universal integer type")?;
                let signed = matches!(ty, Ty::Signed(_));
                Ok(self
                    .sequence_reads
                    .get(&claim.version)
                    .into_iter()
                    .flatten()
                    .filter(|((_, width, sign), _)| *width == bits && *sign == signed)
                    .map(|((index, _, _), value)| (index.clone(), value.clone()))
                    .collect())
            }
            projection
            @ (PrefixProjection::Record { .. } | PrefixProjection::RecordPair { .. }) => self
                .record_reads
                .get(&claim.version)
                .into_iter()
                .flatten()
                .map(|(index, words)| Ok((index.clone(), projection.record_value(state, words)?)))
                .collect(),
            PrefixProjection::LexRank { fields, .. } => {
                let arena = claim
                    .lex_arena
                    .as_ref()
                    .ok_or("lexicographic prefix has no arena")?;
                let element = claim.projection.element()?;
                let points: std::collections::BTreeSet<_> = self
                    .record_reads
                    .values()
                    .flat_map(|reads| reads.keys().cloned())
                    .collect();
                let mut observations = Vec::new();
                for index in points {
                    let point = SequencePoint {
                        version: claim.version,
                        index: index.clone(),
                    };
                    if let Some(words) = self.observed_record_point(state, point, element)?
                        && let Some(value) =
                            self.existing_lex_rank(arena, Self::lex_fields(&words, fields)?)
                    {
                        observations.push((index, value));
                    }
                }
                Ok(observations)
            }
        }
    }

    fn projected_prefix_point(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        claim: &PrefixEvidence,
        old: bool,
    ) -> Check<Linear> {
        if let PrefixProjection::LexRank { record, fields, .. } = claim.projection {
            let arena = claim
                .lex_arena
                .as_ref()
                .ok_or("lexicographic prefix has no arena")?;
            let words = self.read_lex_record(state, view, index, record, old)?;
            self.lex_rank(arena, Self::lex_fields(&words, fields)?)
        } else {
            self.prefix_point(state, view, index, claim.projection, old)
        }
    }

    pub(super) fn prefix_point(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        projection: PrefixProjection,
        old: bool,
    ) -> Check<Linear> {
        match projection {
            PrefixProjection::Integer(ty) => self.read_sequence(state, view, index, ty, old),
            PrefixProjection::StridedByte(_) => self.read_sequence(
                state,
                view,
                projection.physical_index(index)?,
                Ty::Unsigned(8),
                old,
            ),
            PrefixProjection::Record { record, .. }
            | PrefixProjection::RecordPair { record, .. } => {
                let words = self.read_record_sequence(state, view, index, record, old)?;
                projection.record_value(state, &words)
            }
            PrefixProjection::LexRank { .. } => {
                Err("lexicographic observation needs an arena".into())
            }
        }
    }
}

fn remember_prefix(state: &mut State, claim: PrefixEvidence) -> Check<()> {
    if state.prefixes.contains(&claim) {
        return Ok(());
    }
    if state.prefixes.len() >= MAX_PREFIX_EVIDENCE {
        return Err(Diagnostic::new(
            Code::Budget,
            "sequence universal fact budget exhausted",
        ));
    }
    state.prefixes.push(claim);
    Ok(())
}

fn inside(index: &Linear, start: &Linear, end: &Linear) -> Check<Prop> {
    Ok(Prop::And(
        Box::new(Prop::Compare(
            Comparison::GreaterEqual,
            index.clone().sub(start.clone())?,
        )),
        Box::new(Prop::Compare(
            Comparison::Less,
            index.clone().sub(end.clone())?,
        )),
    ))
}

fn exclude(bounds: Prop, index: &Linear, excluded: Option<&Linear>) -> Check<Prop> {
    if let Some(excluded) = excluded {
        let outside = Prop::Compare(Comparison::NotEqual, index.clone().sub(excluded.clone())?);
        Ok(Prop::And(Box::new(bounds), Box::new(outside)))
    } else {
        Ok(bounds)
    }
}

fn union(left: Prop, right: Prop) -> Prop {
    if matches!(left, Prop::Truth(false)) {
        return right;
    }
    Prop::Or(Box::new(left), Box::new(right))
}

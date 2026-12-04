// Copyright Bret Taylor

//! Bounded quantification over immutable observations of initialized slices.

use std::sync::Arc;

use super::{
    Check, Checker, Comparison, Linear, Predicate, Prop, SequencePoint, State, Term, Ty,
    path_limit, product,
};

#[path = "proof_ranked_model.rs"]
pub(super) mod ranked;
#[path = "proof_quantified_sequence.rs"]
mod sequence;
#[path = "proof_quantified_transport.rs"]
mod transport;
pub(crate) use transport::congruent_formula;

const MAX_FACTS: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedTerm<Value, Sequence> {
    Free(Value),
    Bound(usize),
    Read {
        sequence: Sequence,
        index: Box<Self>,
        ty: Ty,
        projection: Option<(Ty, usize)>,
    },
    SequenceRead {
        sequence: Box<QuantifiedSequence<Value, Sequence>>,
        index: Box<Self>,
        ty: Ty,
        projection: Option<(Ty, usize)>,
    },
    SequenceLength(Box<QuantifiedSequence<Value, Sequence>>),
    WordArgument {
        value: Box<Self>,
        ty: Ty,
    },
    WordOperation {
        operator: super::Binary,
        width: u8,
        left: Box<Self>,
        right: Box<Self>,
    },
    RankedCall {
        binding: usize,
        name: String,
        arguments: Vec<QuantifiedArgument<Value, Sequence>>,
    },
    Add(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Multiply(Box<Self>, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedArgument<Value, Place> {
    Integer(QuantifiedTerm<Value, Place>),
    Sequence(QuantifiedSequence<Value, Place>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedSequence<Value, Place> {
    View {
        place: Place,
        element: super::Element,
    },
    Empty {
        element: super::Element,
    },
    Singleton {
        element: super::Element,
        value: Box<QuantifiedTerm<Value, Place>>,
    },
    Update {
        sequence: Box<Self>,
        index: Box<QuantifiedTerm<Value, Place>>,
        value: Box<QuantifiedTerm<Value, Place>>,
    },
    Slice {
        sequence: Box<Self>,
        first: Box<QuantifiedTerm<Value, Place>>,
        end: Box<QuantifiedTerm<Value, Place>>,
    },
    Concat {
        left: Box<Self>,
        right: Box<Self>,
    },
}

impl<Value, Place> QuantifiedSequence<Value, Place> {
    pub(crate) fn element(&self) -> super::Element {
        match self {
            Self::View { element, .. }
            | Self::Empty { element }
            | Self::Singleton { element, .. } => *element,
            Self::Update { sequence, .. } | Self::Slice { sequence, .. } => sequence.element(),
            Self::Concat { left, .. } => left.element(),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedBody<Value, Sequence> {
    Truth(bool),
    Compare(
        Comparison,
        QuantifiedTerm<Value, Sequence>,
        QuantifiedTerm<Value, Sequence>,
    ),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
    Quantify {
        existential: bool,
        extent: QuantifiedTerm<Value, Sequence>,
        body: Box<Self>,
    },
}

/// The nominal declaration selected before arguments are substituted.
#[derive(Clone, Debug)]
pub struct LemmaReference {
    pub(crate) binding: usize,
    pub(crate) name: String,
}

#[derive(Debug)]
pub enum QuantifiedAction {
    Claim,
    Instantiate(Vec<Term>),
    Witness(Term),
    Eliminate(Box<Predicate>),
    Generalize {
        slot: usize,
        hints: Box<Predicate>,
    },
    OpenExists {
        slot: usize,
        conclusion: Box<Predicate>,
        hints: Box<Predicate>,
    },
    UsingLemma {
        theorem: LemmaReference,
        requirements: Vec<Predicate>,
        guarantee: Box<Predicate>,
    },
    Unfold,
}

#[derive(Debug)]
pub struct QuantifiedClaim {
    pub(crate) formula: QuantifiedBody<Term, QuantifiedPlace>,
    pub(crate) action: QuantifiedAction,
}

impl QuantifiedClaim {
    pub(super) fn contains_ranked_call(&self) -> bool {
        fn term<V, S>(value: &QuantifiedTerm<V, S>) -> bool {
            match value {
                QuantifiedTerm::RankedCall { .. } => true,
                QuantifiedTerm::Read { index, .. }
                | QuantifiedTerm::WordArgument { value: index, .. } => term(index),
                QuantifiedTerm::SequenceRead {
                    sequence, index, ..
                } => seq(sequence) || term(index),
                QuantifiedTerm::SequenceLength(sequence) => seq(sequence),
                QuantifiedTerm::WordOperation { left, right, .. }
                | QuantifiedTerm::Add(left, right)
                | QuantifiedTerm::Subtract(left, right)
                | QuantifiedTerm::Multiply(left, right) => term(left) || term(right),
                _ => false,
            }
        }

        fn seq<V, S>(value: &QuantifiedSequence<V, S>) -> bool {
            match value {
                QuantifiedSequence::Singleton { value, .. } => term(value),
                QuantifiedSequence::Update {
                    sequence,
                    index,
                    value,
                } => seq(sequence) || term(index) || term(value),
                QuantifiedSequence::Slice {
                    sequence,
                    first,
                    end,
                } => seq(sequence) || term(first) || term(end),
                QuantifiedSequence::Concat { left, right } => seq(left) || seq(right),
                _ => false,
            }
        }

        fn body<V, S>(formula: &QuantifiedBody<V, S>) -> bool {
            match formula {
                QuantifiedBody::Truth(_) => false,
                QuantifiedBody::Compare(_, left, right) => term(left) || term(right),
                QuantifiedBody::And(left, right) | QuantifiedBody::Or(left, right) => {
                    body(left) || body(right)
                }
                QuantifiedBody::If(test, yes, no) => body(test) || body(yes) || body(no),
                QuantifiedBody::Quantify {
                    extent,
                    body: nested,
                    ..
                } => term(extent) || body(nested),
            }
        }

        matches!(self.action, QuantifiedAction::Unfold) || body(&self.formula)
    }

    pub(super) fn contains_record_index(&self) -> bool {
        self.formula.contains_record_index()
            || match &self.action {
                QuantifiedAction::Claim | QuantifiedAction::Unfold => false,
                QuantifiedAction::Instantiate(witnesses) => {
                    witnesses.iter().any(Term::contains_record_index)
                }
                QuantifiedAction::Witness(witness) => witness.contains_record_index(),
                QuantifiedAction::Eliminate(conclusion) => conclusion.contains_record_index(),
                QuantifiedAction::Generalize { hints, .. } => hints.contains_record_index(),
                QuantifiedAction::OpenExists {
                    conclusion, hints, ..
                } => conclusion.contains_record_index() || hints.contains_record_index(),
                QuantifiedAction::UsingLemma {
                    requirements,
                    guarantee,
                    ..
                } => {
                    requirements.iter().any(Predicate::contains_record_index)
                        || guarantee.contains_record_index()
                }
            }
    }
}

impl QuantifiedTerm<Term, QuantifiedPlace> {
    fn contains_record_index(&self) -> bool {
        match self {
            Self::Free(term) => term.contains_record_index(),
            Self::Bound(_) => false,
            Self::Read {
                index, projection, ..
            } => projection.is_some() || index.contains_record_index(),
            Self::SequenceRead {
                sequence,
                index,
                projection,
                ..
            } => {
                projection.is_some()
                    || sequence.contains_record_index()
                    || index.contains_record_index()
            }
            Self::SequenceLength(sequence) => sequence.contains_record_index(),
            Self::WordArgument { value, .. } => value.contains_record_index(),
            Self::RankedCall { arguments, .. } => arguments.iter().any(|argument| match argument {
                QuantifiedArgument::Integer(term) => term.contains_record_index(),
                QuantifiedArgument::Sequence(sequence) => sequence.contains_record_index(),
            }),
            Self::WordOperation { left, right, .. } => {
                left.contains_record_index() || right.contains_record_index()
            }
            Self::Add(left, right) | Self::Subtract(left, right) | Self::Multiply(left, right) => {
                left.contains_record_index() || right.contains_record_index()
            }
        }
    }

    pub(crate) fn entry_observation(self) -> Self {
        match self {
            Self::Free(term) => Self::Free(Term::Old(Box::new(term))),
            Self::Bound(_) => self,
            Self::Read {
                mut sequence,
                index,
                ty,
                projection,
            } => {
                sequence.old = true;
                Self::Read {
                    sequence,
                    index: Box::new(index.entry_observation()),
                    ty,
                    projection,
                }
            }
            Self::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } => Self::SequenceRead {
                sequence: Box::new(sequence.entry_observation()),
                index: Box::new(index.entry_observation()),
                ty,
                projection,
            },
            Self::SequenceLength(sequence) => {
                Self::SequenceLength(Box::new(sequence.entry_observation()))
            }
            Self::WordArgument { value, ty } => Self::WordArgument {
                value: Box::new(value.entry_observation()),
                ty,
            },
            Self::RankedCall {
                binding,
                name,
                arguments,
            } => Self::RankedCall {
                binding,
                name,
                arguments: arguments
                    .into_iter()
                    .map(|argument| match argument {
                        QuantifiedArgument::Integer(term) => {
                            QuantifiedArgument::Integer(term.entry_observation())
                        }
                        QuantifiedArgument::Sequence(sequence) => {
                            QuantifiedArgument::Sequence(sequence.entry_observation())
                        }
                    })
                    .collect(),
            },
            Self::WordOperation {
                operator,
                width,
                left,
                right,
            } => Self::WordOperation {
                operator,
                width,
                left: Box::new(left.entry_observation()),
                right: Box::new(right.entry_observation()),
            },
            Self::Add(left, right) => Self::Add(
                Box::new(left.entry_observation()),
                Box::new(right.entry_observation()),
            ),
            Self::Subtract(left, right) => Self::Subtract(
                Box::new(left.entry_observation()),
                Box::new(right.entry_observation()),
            ),
            Self::Multiply(left, right) => Self::Multiply(
                Box::new(left.entry_observation()),
                Box::new(right.entry_observation()),
            ),
        }
    }
}

impl QuantifiedBody<Term, QuantifiedPlace> {
    pub(crate) fn entry_observation(self) -> Self {
        match self {
            Self::Truth(_) => self,
            Self::Compare(op, left, right) => {
                Self::Compare(op, left.entry_observation(), right.entry_observation())
            }
            Self::And(left, right) => Self::And(
                Box::new(left.entry_observation()),
                Box::new(right.entry_observation()),
            ),
            Self::Or(left, right) => Self::Or(
                Box::new(left.entry_observation()),
                Box::new(right.entry_observation()),
            ),
            Self::If(guard, yes, no) => Self::If(
                Box::new(guard.entry_observation()),
                Box::new(yes.entry_observation()),
                Box::new(no.entry_observation()),
            ),
            Self::Quantify {
                existential,
                extent,
                body,
            } => Self::Quantify {
                existential,
                extent: extent.entry_observation(),
                body: Box::new(body.entry_observation()),
            },
        }
    }

    fn contains_record_index(&self) -> bool {
        match self {
            Self::Truth(_) => false,
            Self::Compare(_, left, right) => {
                left.contains_record_index() || right.contains_record_index()
            }
            Self::And(left, right) | Self::Or(left, right) => {
                left.contains_record_index() || right.contains_record_index()
            }
            Self::If(guard, yes, no) => {
                guard.contains_record_index()
                    || yes.contains_record_index()
                    || no.contains_record_index()
            }
            Self::Quantify { extent, body, .. } => {
                extent.contains_record_index() || body.contains_record_index()
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct QuantifiedPlace {
    pub(crate) local: usize,
    pub(crate) field: Option<usize>,
    pub(crate) element: super::Element,
    pub(crate) old: bool,
}

/// A quantified hypothesis observes the exact view extent, backing version,
/// and base offset. Neither reassigning a scalar nor writing through a
/// different live view can retarget a hypothesis.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct ObservedView {
    base: SequencePoint,
    length: Linear,
}

impl ObservedView {
    pub(super) fn at(base: SequencePoint, length: Linear) -> Self {
        Self { base, length }
    }

    pub(super) fn parts(&self) -> (&SequencePoint, &Linear) {
        (&self.base, &self.length)
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct QuantifiedFact(Arc<LogicalBody>, bool);

impl QuantifiedFact {
    pub(super) fn positive_formula(&self) -> Option<&LogicalBody> {
        self.1.then_some(&self.0)
    }
}

pub(super) type SourceTerm = QuantifiedTerm<Term, QuantifiedPlace>;
pub(super) type LogicalTerm = QuantifiedTerm<Linear, ObservedView>;
pub(super) type SourceBody = QuantifiedBody<Term, QuantifiedPlace>;
pub(super) type LogicalBody = QuantifiedBody<Linear, ObservedView>;
type SourceSequence = QuantifiedSequence<Term, QuantifiedPlace>;
pub(super) type LogicalSequence = QuantifiedSequence<Linear, ObservedView>;
type LogicalArgument = QuantifiedArgument<Linear, ObservedView>;

pub(super) struct CheckerQuantifiedScope<'a, 'p> {
    pub(super) checker: &'a mut Checker<'p>,
    pub(super) state: &'a mut State,
    pub(super) old: bool,
}

impl super::QuantifiedScope for CheckerQuantifiedScope<'_, '_> {
    type View = ObservedView;
    type Error = crate::diagnostic::Diagnostic;

    fn charge(&mut self) -> Check<()> {
        self.checker.step()
    }

    fn free(&mut self, term: &Term) -> Check<Linear> {
        self.checker.proof_term(self.state, term, self.old)
    }

    fn view(&mut self, place: QuantifiedPlace) -> Check<super::ResolvedSequence<ObservedView>> {
        if let Some(value) = self.state.ranked_sequences.get(&place.local) {
            return Ok(super::ResolvedSequence::Substituted(value.clone()));
        }
        Ok(super::ResolvedSequence::View(
            Checker::observe_quantified_place(self.state, place, self.old)?,
        ))
    }
}

impl Checker<'_> {
    fn resolve_quantified_term(
        &mut self,
        state: &mut State,
        term: &SourceTerm,
        old: bool,
    ) -> Check<LogicalTerm> {
        use super::QuantifiedScope;
        CheckerQuantifiedScope {
            checker: self,
            state,
            old,
        }
        .term(term)
    }

    fn resolve_quantified_body(
        &mut self,
        state: &mut State,
        body: &SourceBody,
        old: bool,
    ) -> Check<LogicalBody> {
        use super::QuantifiedScope;
        CheckerQuantifiedScope {
            checker: self,
            state,
            old,
        }
        .formula(body)
    }

    pub(super) fn eval_quantified_term(
        &mut self,
        state: &mut State,
        term: &LogicalTerm,
        binders: &[Linear],
    ) -> Check<Linear> {
        self.step()?;
        let mut eval = |term| self.eval_quantified_term(state, term, binders);
        match term {
            LogicalTerm::Free(value) => Ok(value.clone()),
            LogicalTerm::Bound(index) => binders
                .get(*index)
                .cloned()
                .ok_or_else(|| "quantified term references an unavailable binder".into()),
            LogicalTerm::Read {
                sequence,
                index,
                ty,
                projection,
            } => {
                let index = eval(index)?;
                self.require_quantified_index(state, &index, &sequence.length)?;
                let mut point = sequence.base.advance(&index)?;
                if let Some(write) = self.sequence_writes.get(&point.version)
                    && write.count == Linear::constant(1)
                {
                    let written = write.start.index.clone();
                    if self.equal_index(state, &point.index, &written)? {
                        point.index = written;
                    }
                }
                let alternate =
                    self.equal_quantified_read_index(state, &point, *ty, projection.is_some())?;
                let value = self.read_quantified_point(state, point.clone(), *ty, *projection)?;
                if alternate != point.index {
                    point.index = alternate;
                    let alternate = self.read_quantified_point(state, point, *ty, *projection)?;
                    if alternate != value {
                        let difference = value.clone().sub(alternate)?;
                        let opposite = difference.clone().scale(-1)?;
                        for equality in [difference, opposite] {
                            if !state.facts.contains(&equality) {
                                state.facts.push(equality);
                            }
                        }
                    }
                }
                Ok(value)
            }
            LogicalTerm::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } => {
                let index = self.eval_quantified_term(state, index, binders)?;
                let extent = self.logical_sequence_length(state, sequence, binders)?;
                self.require_quantified_index(state, &index, &extent)?;
                self.read_logical_sequence(state, sequence, index, (*ty, *projection), binders)
            }
            LogicalTerm::SequenceLength(sequence) => {
                self.logical_sequence_length(state, sequence, binders)
            }
            LogicalTerm::WordArgument { value, ty } => {
                let value = eval(value)?;
                self.require_quantified_word(
                    state,
                    *ty,
                    &value,
                    "model argument exceeds its declared word type",
                )?;
                Ok(value)
            }
            LogicalTerm::RankedCall {
                binding,
                name,
                arguments,
            } => self.eval_ranked_call(state, *binding, name, arguments, binders),
            LogicalTerm::WordOperation {
                operator,
                width,
                left,
                right,
            } => {
                let left = eval(left)?;
                let right = eval(right)?;
                self.quantified_word_operation(state, *operator, *width, left, right)
            }
            LogicalTerm::Add(left, right) => Ok(eval(left)?.add(eval(right)?)?),
            LogicalTerm::Subtract(left, right) => Ok(eval(left)?.sub(eval(right)?)?),
            LogicalTerm::Multiply(left, right) => product(eval(left)?, eval(right)?)?
                .ok_or_else(|| "quantified multiplication requires a constant factor".into()),
        }
    }

    fn read_quantified_point(
        &mut self,
        state: &mut State,
        point: SequencePoint,
        ty: Ty,
        projection: Option<(Ty, usize)>,
    ) -> Check<Linear> {
        if let Some((record, field)) = projection {
            let words = self.read_record_point(state, point, record)?;
            let value = words
                .get(field)
                .ok_or("quantified projection exceeds record")?;
            state.integer_word(value.clone(), ty)
        } else {
            self.read_versioned_point(state, point, ty)
        }
    }

    fn equal_quantified_read_index(
        &self,
        state: &State,
        point: &SequencePoint,
        ty: Ty,
        record: bool,
    ) -> Check<Linear> {
        let matches = |index: &Linear| -> Check<bool> {
            let equal = Prop::Compare(Comparison::Equal, point.index.clone().sub(index.clone())?);
            Ok(Self::known_affine_guard(state, &equal) == Some(true))
        };
        if record {
            if let Some(reads) = self.record_reads.get(&point.version) {
                for index in reads.keys() {
                    if *index != point.index && matches(index)? {
                        return Ok(index.clone());
                    }
                }
            }
        } else if let Some(reads) = self.sequence_reads.get(&point.version) {
            let width = ty.integer_bits().ok_or("invalid quantified read type")?;
            let signed = matches!(ty, Ty::Signed(_));
            for (index, bits, sign) in reads.keys() {
                if width == *bits && signed == *sign && *index != point.index && matches(index)? {
                    return Ok(index.clone());
                }
            }
        }
        Ok(point.index.clone())
    }

    pub(super) fn require_quantified_index(
        &mut self,
        state: &State,
        index: &Linear,
        extent: &Linear,
    ) -> Check<()> {
        self.prove_nonnegative(state, index, "quantified index might be negative")?;
        self.prove_nonnegative(
            state,
            &extent
                .clone()
                .sub(index.clone())?
                .sub(Linear::constant(1))?,
            "quantified index may exceed its extent",
        )
    }

    pub(super) fn quantified_domain(
        &mut self,
        mut state: State,
        extent: &LogicalTerm,
        binders: &[Linear],
    ) -> Check<Option<(State, Vec<Linear>)>> {
        let extent = self.eval_quantified_term(&mut state, extent, binders)?;
        let nonpositive = extent.clone().scale(-1)?;
        if self.cache.search_implication(&state.facts, &nonpositive)? {
            return Ok(None);
        }
        // This arbitrary mathematical index has no machine word upper bound.
        let index = self.fresh_call_count(&mut state);
        let upper = extent.sub(index.clone())?.sub(Linear::constant(1))?;
        let Some(domain) = state.add_fact(upper) else {
            return Ok(None);
        };
        let mut locals = binders.to_vec();
        locals.push(index);
        Ok(Some((domain, locals)))
    }

    fn quantified_compare(
        &mut self,
        state: &mut State,
        comparison: Comparison,
        left: &LogicalTerm,
        right: &LogicalTerm,
        binders: &[Linear],
        use_congruence: bool,
    ) -> Check<Prop> {
        let left = self.eval_quantified_term(state, left, binders)?;
        let right = self.eval_quantified_term(state, right, binders)?;
        let difference = if use_congruence
            && (self.byte_values_equal(state, &left, &right)?
                || self.integer_operations_equal(state, &left, &right)?)
        {
            Linear::constant(0)
        } else {
            left.sub(right)?
        };
        Ok(Prop::Compare(comparison, difference))
    }

    fn quantified_word_operation(
        &mut self,
        state: &mut State,
        operator: super::Binary,
        width: u8,
        left: Linear,
        right: Linear,
    ) -> Check<Linear> {
        use super::Binary;
        if !matches!(operator, Binary::BitXor | Binary::Multiply | Binary::Modulo)
            || !matches!(width, 8 | 16 | 32 | 64)
        {
            return Err("unsupported proof word operation".into());
        }
        let limit = super::limit(width);
        for value in [&left, &right] {
            self.prove_nonnegative(state, value, "proof word operand can be negative")?;
            self.prove_nonnegative(
                state,
                &Linear::constant(limit).sub(value.clone())?,
                "proof word operand exceeds its width",
            )?;
        }
        if operator == Binary::Modulo {
            self.prove_nonnegative(
                state,
                &right.clone().sub(Linear::constant(1))?,
                "proof word remainder requires a positive divisor",
            )?;
        }
        if left.terms.is_empty() && right.terms.is_empty() {
            let a = left.constant as u64;
            let b = right.constant as u64;
            let limit = limit as u64;
            let value = match operator {
                Binary::BitXor => a ^ b,
                Binary::Multiply => a.wrapping_mul(b) & limit,
                Binary::Modulo => a.checked_rem(b).ok_or("proof word remainder by zero")?,
                _ => return Err("unsupported proof word operation".into()),
            };
            return Ok(Linear::constant(i128::from(value)));
        }
        let modulus = (operator == Binary::Modulo).then(|| right.clone());
        let result = self
            .symbolic_integer_operation(state, operator, width, left, right)?
            .integer()?;
        if let Some(modulus) = modulus {
            state
                .facts
                .push(modulus.sub(result.clone())?.sub(Linear::constant(1))?);
        }
        Ok(result)
    }

    fn split_quantified_read(
        &mut self,
        state: State,
        term: &LogicalTerm,
        binders: &[Linear],
    ) -> Check<Vec<State>> {
        self.step()?;
        match term {
            LogicalTerm::Read {
                sequence, index, ..
            } => {
                let mut paths = Vec::new();
                for mut state in self.split_quantified_read(state, index, binders)? {
                    if let Some(write) = self.sequence_writes.get(&sequence.base.version)
                        && write.count == Linear::constant(1)
                    {
                        let written = write.start.index.clone();
                        let index = self.eval_quantified_term(&mut state, index, binders)?;
                        let point = sequence.base.advance(&index)?;
                        let same = Prop::Compare(Comparison::Equal, point.index.sub(written)?);
                        if Self::known_affine_guard(&state, &same).is_none() {
                            paths.extend(self.assume(state.clone(), &same, true)?);
                            paths.extend(self.assume(state, &same, false)?);
                            path_limit(&mut paths)?;
                            continue;
                        }
                    }
                    paths.push(state);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            LogicalTerm::SequenceRead {
                sequence, index, ..
            } => {
                let mut paths = Vec::new();
                for mut state in self.split_quantified_read(state, index, binders)? {
                    let at = self.eval_quantified_term(&mut state, index, binders)?;
                    paths.extend(self.split_logical_selection(state, sequence, at, binders)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            LogicalTerm::SequenceLength(sequence) => {
                self.split_logical_arguments(state, sequence, binders)
            }
            LogicalTerm::WordArgument { value, .. } => {
                self.split_quantified_read(state, value, binders)
            }
            LogicalTerm::RankedCall { arguments, .. } => {
                let mut paths = vec![state];
                for argument in arguments {
                    let mut next = Vec::new();
                    for scope in paths {
                        match argument {
                            LogicalArgument::Integer(term) => {
                                next.extend(self.split_quantified_read(scope, term, binders)?)
                            }
                            LogicalArgument::Sequence(sequence) => {
                                next.extend(self.split_logical_arguments(scope, sequence, binders)?)
                            }
                        }
                        path_limit(&mut next)?;
                    }
                    paths = next;
                }
                Ok(paths)
            }
            LogicalTerm::WordOperation { left, right, .. }
            | LogicalTerm::Add(left, right)
            | LogicalTerm::Subtract(left, right)
            | LogicalTerm::Multiply(left, right) => {
                let mut paths = Vec::new();
                for state in self.split_quantified_read(state, left, binders)? {
                    paths.extend(self.split_quantified_read(state, right, binders)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            LogicalTerm::Free(_) | LogicalTerm::Bound(_) => Ok(vec![state]),
        }
    }

    fn quantified_defined(
        &mut self,
        state: State,
        formula: &LogicalBody,
        binders: &[Linear],
    ) -> Check<()> {
        self.step()?;
        match formula {
            LogicalBody::Truth(_) => {}
            LogicalBody::Compare(comparison, left, right) => {
                for next in self.split_quantified_read(state, left, binders)? {
                    for mut admitted in self.split_quantified_read(next, right, binders)? {
                        self.quantified_compare(
                            &mut admitted,
                            *comparison,
                            left,
                            right,
                            binders,
                            false,
                        )?;
                    }
                }
            }
            LogicalBody::And(left, right) | LogicalBody::Or(left, right) => {
                self.quantified_defined(state.clone(), left, binders)?;
                let guard = matches!(formula, LogicalBody::And(..));
                for next in self.assume_quantified(state, left, binders, guard)? {
                    self.quantified_defined(next, right, binders)?;
                }
            }
            LogicalBody::If(guard, yes, no) => {
                self.quantified_defined(state.clone(), guard, binders)?;
                for (test, branch) in [(true, yes), (false, no)] {
                    for next in self.assume_quantified(state.clone(), guard, binders, test)? {
                        self.quantified_defined(next, branch, binders)?;
                    }
                }
            }
            LogicalBody::Quantify { extent, body, .. } => {
                if let Some((domain, locals)) = self.quantified_domain(state, extent, binders)? {
                    self.quantified_defined(domain, body, &locals)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn assume_quantified(
        &mut self,
        state: State,
        formula: &LogicalBody,
        binders: &[Linear],
        truth: bool,
    ) -> Check<Vec<State>> {
        self.step()?;
        match formula {
            LogicalBody::Truth(value) => {
                Ok((*value == truth).then_some(state).into_iter().collect())
            }
            LogicalBody::Compare(comparison, left, right) => {
                let mut paths = Vec::new();
                for next in self.split_quantified_read(state, left, binders)? {
                    for mut admitted in self.split_quantified_read(next, right, binders)? {
                        let prop = self.quantified_compare(
                            &mut admitted,
                            *comparison,
                            left,
                            right,
                            binders,
                            !truth,
                        )?;
                        paths.extend(self.assume_logical_guard(admitted, &prop, truth)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            LogicalBody::And(left, right) | LogicalBody::Or(left, right) => {
                let need_both = matches!(formula, LogicalBody::And(..)) == truth;
                let mut paths = if need_both {
                    Vec::new()
                } else {
                    self.assume_quantified(state.clone(), left, binders, truth)?
                };
                for next in self.assume_quantified(state, left, binders, need_both == truth)? {
                    paths.extend(self.assume_quantified(next, right, binders, truth)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            LogicalBody::If(guard, yes, no) => {
                let closed = close_quantified_body(formula, binders);
                if self.knows_signed_quantified(&state, &closed, !truth) {
                    return Ok(Vec::new());
                }
                // The identical guarded proposition has already been
                // checked for these exact observations and this polarity.
                if state
                    .quantified
                    .iter()
                    .any(|fact| fact.1 == truth && *fact.0 == closed)
                {
                    return Ok(vec![state]);
                }
                let mut paths = Vec::new();
                for (test, branch) in [(true, yes), (false, no)] {
                    for next in self.assume_quantified(state.clone(), guard, binders, test)? {
                        paths.extend(self.assume_quantified(next, branch, binders, truth)?);
                        path_limit(&mut paths)?;
                    }
                }
                if !self.transporting_quantified {
                    remember_quantified_fact(&mut paths, closed, truth)?;
                }
                Ok(paths)
            }
            LogicalBody::Quantify {
                existential,
                extent,
                body,
            } => {
                let closed = close_quantified_body(formula, binders);
                if self.knows_signed_quantified(&state, &closed, !truth) {
                    return Ok(Vec::new());
                }
                if self.knows_signed_quantified(&state, &closed, truth) {
                    return Ok(vec![state]);
                }
                let mut paths = if !truth && !existential {
                    // Denying a universal admits a counterexample in its domain.
                    match self.quantified_domain(state, extent, binders)? {
                        Some((domain, locals)) => {
                            self.assume_quantified(domain, body, &locals, false)?
                        }
                        None => Vec::new(),
                    }
                } else {
                    self.quantified_defined(state.clone(), formula, binders)?;
                    vec![state]
                };
                remember_quantified_fact(&mut paths, closed, truth)?;
                Ok(paths)
            }
        }
    }

    pub(super) fn admit_closed_claim(
        &mut self,
        state: &mut State,
        formula: LogicalBody,
    ) -> Check<()> {
        if self.knows_exact_quantified(state, &formula) {
            return Ok(());
        }
        self.enable_quantified_reads();
        self.quantified_defined(state.clone(), &formula, &[])?;
        remember_quantified_fact(std::slice::from_mut(state), formula, true)
    }

    pub(super) fn implies_claim_with_witness(
        &mut self,
        state: &State,
        formula: &LogicalBody,
        index: &Linear,
        witness: Linear,
    ) -> Check<bool> {
        let instance = close_quantified_body(formula, std::slice::from_ref(index));
        let instance = select_existential_witness(instance, &witness);
        self.implies_closed_claim(state, &instance)
    }

    pub(super) fn implies_closed_claim(
        &mut self,
        state: &State,
        claim: &LogicalBody,
    ) -> Check<bool> {
        self.enable_quantified_reads();
        for counterexample in self.assume_quantified(state.clone(), claim, &[], false)? {
            if !self
                .cache
                .search_implication(&counterexample.facts, &Linear::constant(-1))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn bind_witness(
        &mut self,
        state: &mut State,
        extent: &LogicalTerm,
        locals: &mut Vec<Linear>,
        witness: &Term,
        old: bool,
    ) -> Check<()> {
        let extent = self.eval_quantified_term(state, extent, locals)?;
        let witness = self.proof_term(state, witness, old)?;
        self.require_quantified_index(state, &witness, &extent)?;
        locals.push(witness);
        Ok(())
    }

    pub(super) fn apply_quantified_claim(
        &mut self,
        mut state: State,
        claim: &QuantifiedClaim,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        use QuantifiedAction::*;
        self.enable_quantified_reads();
        let formula = self.resolve_quantified_body(&mut state, &claim.formula, old)?;
        match &claim.action {
            Unfold => {
                let LogicalBody::Compare(Comparison::Equal, call, _) = formula else {
                    return Err("unfold requires a ranked model application".into());
                };
                self.unfold_ranked_call(state, &call, truth)
            }
            Claim => self.assume_quantified(state, &formula, &[], truth),
            UsingLemma {
                theorem,
                requirements,
                guarantee,
            } => {
                if old {
                    return Err("using requires a current proof point".into());
                }
                for requirement in requirements {
                    self.require_predicate(
                        &mut state,
                        requirement,
                        super::Code::Assertion,
                        &format!(
                            "model lemma requirement is not established at application of {}",
                            theorem.name
                        ),
                    )?;
                }
                if truth {
                    self.assume_predicate(state, guarantee, true, false)
                } else {
                    Ok(Vec::new())
                }
            }
            Instantiate(witnesses) => {
                if !self.knows_quantified(&state, &formula) {
                    if self
                        .cache
                        .search_implication(&state.facts, &Linear::constant(-1))?
                    {
                        return Ok(Vec::new());
                    }
                    return Err("instantiating a quantified claim requires that hypothesis".into());
                }
                let mut locals = Vec::new();
                let mut conclusion = &formula;
                for witness in witnesses {
                    let LogicalBody::Quantify {
                        existential: false,
                        extent,
                        body,
                    } = conclusion
                    else {
                        return Err("instantiate requires a universal for each witness".into());
                    };
                    self.bind_witness(&mut state, extent, &mut locals, witness, old)?;
                    conclusion = body;
                }
                if truth {
                    self.assume_quantified(state, conclusion, &locals, true)
                } else {
                    Ok(Vec::new())
                }
            }
            Witness(witness) => {
                let LogicalBody::Quantify {
                    existential: true,
                    extent,
                    body,
                } = &formula
                else {
                    return Err("witness requires a bounded existential".into());
                };
                let mut locals = Vec::new();
                self.bind_witness(&mut state, extent, &mut locals, witness, old)?;
                if truth {
                    // The assertion has established the selected point.
                    self.assume_quantified(state, &formula, &[], true)
                } else {
                    self.assume_quantified(state, body, &locals, false)
                }
            }
            Eliminate(conclusion) => {
                self.eliminate_quantified(state, &formula, truth, old, conclusion, None)
            }
            OpenExists {
                slot,
                conclusion,
                hints,
            } => self.eliminate_quantified(
                state,
                &formula,
                truth,
                old,
                conclusion,
                Some((*slot, hints)),
            ),
            Generalize { slot, hints } => {
                let LogicalBody::Quantify {
                    existential: false,
                    extent,
                    body,
                } = &formula
                else {
                    return Err("prove_forall requires a bounded universal".into());
                };
                if truth {
                    return self.assume_quantified(state, &formula, &[], true);
                }
                let Some((scope, indices)) = self.quantified_domain(state, extent, &[])? else {
                    return Ok(Vec::new());
                };
                let mut paths = Vec::new();
                for admitted in self.assume_quantified_hints(scope, *slot, &indices, hints, old)? {
                    paths.extend(self.assume_quantified(admitted, body, &indices, false)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
        }
    }

    fn eliminate_quantified(
        &mut self,
        state: State,
        formula: &LogicalBody,
        truth: bool,
        old: bool,
        conclusion: &Predicate,
        hints: Option<(usize, &Predicate)>,
    ) -> Check<Vec<State>> {
        let LogicalBody::Quantify {
            existential: true,
            extent,
            body,
        } = formula
        else {
            return Err("eliminate requires a bounded existential".into());
        };
        if !self.knows_quantified(&state, formula) {
            if self
                .cache
                .search_implication(&state.facts, &Linear::constant(-1))?
            {
                return Ok(Vec::new());
            }
            return Err("eliminating an existential requires that hypothesis".into());
        }
        if truth {
            return self.assume_predicate(state, conclusion, true, old);
        }
        let mut paths = Vec::new();
        if let Some((domain, locals)) = self.quantified_domain(state, extent, &[])? {
            for admitted in self.assume_quantified(domain, body, &locals, true)? {
                let scoped = if let Some((slot, hints)) = hints {
                    self.assume_quantified_hints(admitted, slot, &locals, hints, old)?
                } else {
                    vec![admitted]
                };
                for next in scoped {
                    paths.extend(self.assume_predicate(next, conclusion, false, old)?);
                    path_limit(&mut paths)?;
                }
            }
        }
        Ok(paths)
    }

    fn assume_quantified_hints(
        &mut self,
        mut scope: State,
        slot: usize,
        indices: &[Linear],
        hints: &Predicate,
        old: bool,
    ) -> Check<Vec<State>> {
        let [index] = indices else {
            return Err("scoped quantifier proof needs one arbitrary index".into());
        };
        scope.quantified_locals.insert(slot, index.clone());
        self.check_quantified_hint(scope, hints, old)
    }

    fn check_quantified_hint(
        &mut self,
        mut state: State,
        hint: &Predicate,
        old: bool,
    ) -> Check<Vec<State>> {
        // Preserve the grouped evaluation order for ordinary assertions.
        // Split only where an explicit action can check and publish a fact in one pass.
        if !Self::has_direct_hint_action(hint) {
            self.require_predicate(
                &mut state,
                hint,
                super::Code::Assertion,
                "the hint for an arbitrary quantified index is not established",
            )?;
            return self.assume_predicate(state, hint, true, old);
        }
        self.step()?;
        match hint {
            Predicate::And(first, second) => {
                let mut paths = Vec::new();
                for proven in self.check_quantified_hint(state, first, old)? {
                    paths.extend(self.check_quantified_hint(proven, second, old)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            Predicate::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                let mut paths = Vec::new();
                for (truth, branch) in [(true, then_predicate), (false, else_predicate)] {
                    for admitted in self.assume_predicate(state.clone(), condition, truth, old)? {
                        paths.extend(self.check_quantified_hint(admitted, branch, old)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            Predicate::Quantified(claim) => self.apply_quantified_claim(state, claim, true, old),
            _ => unreachable!("only a positive hint action needs direct checking"),
        }
    }

    fn has_direct_hint_action(hint: &Predicate) -> bool {
        match hint {
            Predicate::And(first, second) => {
                Self::has_direct_hint_action(first) || Self::has_direct_hint_action(second)
            }
            Predicate::Conditional {
                then_predicate,
                else_predicate,
                ..
            } => {
                Self::has_direct_hint_action(then_predicate)
                    || Self::has_direct_hint_action(else_predicate)
            }
            Predicate::Quantified(claim) => matches!(
                claim.action,
                QuantifiedAction::Instantiate(_) | QuantifiedAction::UsingLemma { .. }
            ),
            _ => false,
        }
    }
}

fn remember_quantified_fact(paths: &mut [State], formula: LogicalBody, truth: bool) -> Check<()> {
    if paths.is_empty() {
        return Ok(());
    }
    let fact = QuantifiedFact(Arc::new(formula), truth);
    for path in paths {
        if path.quantified.contains(&fact) {
            continue;
        }
        if path.quantified.len() == MAX_FACTS {
            return Err("quantified proof fact budget exhausted".into());
        }
        path.quantified.push(fact.clone());
    }
    Ok(())
}

// In a positive position, supplying a bounded witness is sufficient
// to establish the proposition with an existential at that position.
fn select_existential_witness(formula: LogicalBody, witness: &Linear) -> LogicalBody {
    match formula {
        LogicalBody::Or(left, right) => LogicalBody::Or(
            Box::new(select_existential_witness(*left, witness)),
            Box::new(select_existential_witness(*right, witness)),
        ),
        LogicalBody::Quantify {
            existential: true,
            extent,
            body,
        } => {
            let chosen = LogicalTerm::Free(witness.clone());
            let nonnegative = LogicalBody::Compare(
                Comparison::GreaterEqual,
                chosen.clone(),
                LogicalTerm::Free(Linear::constant(0)),
            );
            let inside = LogicalBody::Compare(Comparison::Less, chosen, extent);
            let instance = close_quantified_body(&body, std::slice::from_ref(witness));
            LogicalBody::And(
                Box::new(nonnegative),
                Box::new(LogicalBody::And(Box::new(inside), Box::new(instance))),
            )
        }
        other => other,
    }
}

fn close_quantified_term(term: &LogicalTerm, locals: &[Linear]) -> LogicalTerm {
    let child = |term: &LogicalTerm| Box::new(close_quantified_term(term, locals));
    match term {
        LogicalTerm::Free(value) => LogicalTerm::Free(value.clone()),
        LogicalTerm::Bound(index) => match locals.get(*index) {
            Some(value) => LogicalTerm::Free(value.clone()),
            None => LogicalTerm::Bound(index - locals.len()),
        },
        LogicalTerm::Read {
            sequence,
            index,
            ty,
            projection,
        } => LogicalTerm::Read {
            sequence: sequence.clone(),
            index: child(index),
            ty: *ty,
            projection: *projection,
        },
        LogicalTerm::SequenceRead {
            sequence,
            index,
            ty,
            projection,
        } => LogicalTerm::SequenceRead {
            sequence: Box::new(sequence::close_logical_sequence(sequence, locals)),
            index: child(index),
            ty: *ty,
            projection: *projection,
        },
        LogicalTerm::SequenceLength(sequence) => LogicalTerm::SequenceLength(Box::new(
            sequence::close_logical_sequence(sequence, locals),
        )),
        LogicalTerm::WordArgument { value, ty } => LogicalTerm::WordArgument {
            value: child(value),
            ty: *ty,
        },
        LogicalTerm::RankedCall {
            binding,
            name,
            arguments,
        } => LogicalTerm::RankedCall {
            binding: *binding,
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| match argument {
                    LogicalArgument::Integer(term) => {
                        LogicalArgument::Integer(close_quantified_term(term, locals))
                    }
                    LogicalArgument::Sequence(view) => {
                        LogicalArgument::Sequence(sequence::close_logical_sequence(view, locals))
                    }
                })
                .collect(),
        },
        LogicalTerm::WordOperation {
            operator,
            width,
            left,
            right,
        } => LogicalTerm::WordOperation {
            operator: *operator,
            width: *width,
            left: child(left),
            right: child(right),
        },
        LogicalTerm::Add(left, right) => LogicalTerm::Add(child(left), child(right)),
        LogicalTerm::Subtract(left, right) => LogicalTerm::Subtract(child(left), child(right)),
        LogicalTerm::Multiply(left, right) => LogicalTerm::Multiply(child(left), child(right)),
    }
}

pub(super) fn close_quantified_body(formula: &LogicalBody, locals: &[Linear]) -> LogicalBody {
    let child = |body: &LogicalBody| Box::new(close_quantified_body(body, locals));
    match formula {
        LogicalBody::Truth(value) => LogicalBody::Truth(*value),
        LogicalBody::Compare(comparison, left, right) => LogicalBody::Compare(
            *comparison,
            close_quantified_term(left, locals),
            close_quantified_term(right, locals),
        ),
        LogicalBody::And(left, right) => LogicalBody::And(child(left), child(right)),
        LogicalBody::Or(left, right) => LogicalBody::Or(child(left), child(right)),
        LogicalBody::If(guard, yes, no) => LogicalBody::If(child(guard), child(yes), child(no)),
        LogicalBody::Quantify {
            existential,
            extent,
            body,
        } => LogicalBody::Quantify {
            existential: *existential,
            extent: close_quantified_term(extent, locals),
            body: child(body),
        },
    }
}

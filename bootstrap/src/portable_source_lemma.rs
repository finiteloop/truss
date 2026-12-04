// Copyright Bret Taylor

//! Reconstruct scoped logical proof steps from typed, immutable source lemmas.
//!
//! Formula transport preserves the complete typed predicate, including guards
//! and views. Only affine comparisons produce obligations for a proof artifact.

use std::{
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

use super::Types;
use crate::{
    ir::{Function, Stmt, Ty},
    linear::Linear,
    portable_affine::Judgment,
    proof::{
        Comparison, Predicate, QuantifiedAction, QuantifiedBody, QuantifiedPlace,
        QuantifiedSequence, QuantifiedTerm, Term,
    },
};

#[path = "portable_source_lemma_body.rs"]
mod body;
#[path = "portable_source_lemma_guards.rs"]
mod guards;
#[path = "portable_source_lemma_loop.rs"]
mod runtime;
pub(crate) use runtime::{loop_obligations, tagged_forwarding_obligations, word_store_obligations};
#[path = "portable_source_lemma_models.rs"]
mod models;
#[path = "portable_source_ranked.rs"]
mod ranked;
pub(super) use ranked::obligations as ranked_obligations;
#[path = "portable_ranked_congruence.rs"]
mod congruence;
pub(super) use congruence::obligations as congruence_obligations;

type Check<T> = Result<T, String>;
const OUTSIDE: &str = "lemma is outside the portable scoped quantifier fragment";
const STEPS: usize = 16_384;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Value {
    Integer(i128),
    Argument(usize),
    Arbitrary(usize),
    Bound(usize),
    Length(Box<View>),
    Read(Box<View>, Box<Self>, Option<usize>, u8),
    Add(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Narrow(Box<Self>, u8),
    LexRank(LexObservation, Box<Self>),
    Scale(Box<Self>, u64),
    Quotient(Box<Self>, u64, u8),
    Model(models::Application),
    Word(models::WordOperation, u8, Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct LexObservation {
    keys: usize,
    bytes: usize,
    fields: [usize; 3],
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum View {
    Argument(usize),
    Slice(Box<Self>, Box<Value>, Box<Value>),
    Written(usize, Box<Value>, Box<Value>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Formula {
    Truth(bool),
    Compare(Comparison, Value, Value),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
    Bytes {
        left: usize,
        left_at: Value,
        right: usize,
        right_at: Value,
        length: Value,
    },
    Bounded {
        existential: bool,
        extent: Value,
        body: Box<Self>,
    },
}

impl Value {
    fn map(&self, depth: usize, visit: &impl Fn(&Self, usize) -> Option<Self>) -> Self {
        if let Some(replacement) = visit(self, depth) {
            return replacement;
        }
        match self {
            Self::Length(view) => Self::Length(Box::new(view.map(depth, visit))),
            Self::Read(view, point, field, bits) => Self::Read(
                Box::new(view.map(depth, visit)),
                Box::new(point.map(depth, visit)),
                *field,
                *bits,
            ),
            Self::Add(left, right) => Self::Add(
                Box::new(left.map(depth, visit)),
                Box::new(right.map(depth, visit)),
            ),
            Self::Subtract(left, right) => Self::Subtract(
                Box::new(left.map(depth, visit)),
                Box::new(right.map(depth, visit)),
            ),
            Self::Narrow(value, bits) => Self::Narrow(Box::new(value.map(depth, visit)), *bits),
            Self::LexRank(observation, point) => {
                Self::LexRank(*observation, Box::new(point.map(depth, visit)))
            }
            Self::Scale(value, scale) => Self::Scale(Box::new(value.map(depth, visit)), *scale),
            Self::Model(call) => Self::Model(call.map(depth, visit)),
            Self::Word(operator, width, left, right) => Self::Word(
                *operator,
                *width,
                Box::new(left.map(depth, visit)),
                Box::new(right.map(depth, visit)),
            ),
            Self::Quotient(value, divisor, width) => {
                Self::Quotient(Box::new(value.map(depth, visit)), *divisor, *width)
            }
            _ => self.clone(),
        }
    }
}

impl View {
    fn map(&self, depth: usize, visit: &impl Fn(&Value, usize) -> Option<Value>) -> Self {
        match self {
            Self::Argument(_) => self.clone(),
            Self::Written(slot, point, value) => Self::Written(
                *slot,
                Box::new(point.map(depth, visit)),
                Box::new(value.map(depth, visit)),
            ),
            Self::Slice(view, first, end) => Self::Slice(
                Box::new(view.map(depth, visit)),
                Box::new(first.map(depth, visit)),
                Box::new(end.map(depth, visit)),
            ),
        }
    }
}

impl Formula {
    fn observes_lex_rank(&self) -> bool {
        match self {
            Self::Compare(_, left, right) => {
                matches!(left, Value::LexRank(..)) || matches!(right, Value::LexRank(..))
            }
            Self::And(left, right) | Self::Or(left, right) => {
                left.observes_lex_rank() || right.observes_lex_rank()
            }
            Self::If(guard, yes, no) => {
                guard.observes_lex_rank() || yes.observes_lex_rank() || no.observes_lex_rank()
            }
            Self::Bounded { body, .. } => body.observes_lex_rank(),
            _ => false,
        }
    }

    fn conditional_observation(&self) -> bool {
        fn paired_read(formula: &Formula) -> bool {
            match formula {
                Formula::Compare(_, Value::Read(..), Value::Read(..)) => true,
                Formula::And(left, right) => paired_read(left) && paired_read(right),
                _ => false,
            }
        }
        match self {
            Self::If(_, yes, no) => paired_read(yes) || paired_read(no),
            Self::Bounded {
                existential: false,
                body,
                ..
            } => {
                paired_read(body)
                    || matches!(
                        body.as_ref(), Self::If(_, yes, no)
                            if paired_read(yes) && matches!(no.as_ref(), Self::Truth(true))
                    )
            }
            _ => false,
        }
    }

    fn map(&self, depth: usize, visit: &impl Fn(&Value, usize) -> Option<Value>) -> Self {
        let recurse = |formula: &Self| Box::new(formula.map(depth, visit));
        match self {
            Self::Truth(_) => self.clone(),
            Self::Compare(operation, left, right) => {
                Self::Compare(*operation, left.map(depth, visit), right.map(depth, visit))
            }
            Self::And(left, right) => Self::And(recurse(left), recurse(right)),
            Self::Or(left, right) => Self::Or(recurse(left), recurse(right)),
            Self::If(guard, yes, no) => Self::If(recurse(guard), recurse(yes), recurse(no)),
            Self::Bytes {
                left,
                left_at,
                right,
                right_at,
                length,
            } => Self::Bytes {
                left: *left,
                left_at: left_at.map(depth, visit),
                right: *right,
                right_at: right_at.map(depth, visit),
                length: length.map(depth, visit),
            },
            Self::Bounded {
                existential,
                extent,
                body,
            } => Self::Bounded {
                existential: *existential,
                extent: extent.map(depth, visit),
                body: Box::new(body.map(depth + 1, visit)),
            },
        }
    }

    /// The given value refers only to entry arguments and open proof indices.
    /// Nested binders retain their own indices after removing this binder.
    fn open(&self, value: &Value) -> Self {
        self.map(0, &|term, depth| match term {
            Value::Bound(index) if *index == depth => Some(value.clone()),
            Value::Bound(index) if *index > depth => Some(Value::Bound(index - 1)),
            _ => None,
        })
    }
}

fn compare(operation: Comparison, left: Value, right: Value) -> Formula {
    match operation {
        Comparison::Greater => Formula::Compare(Comparison::Less, right, left),
        Comparison::GreaterEqual => Formula::Compare(Comparison::LessEqual, right, left),
        _ => Formula::Compare(operation, left, right),
    }
}

fn opposite(operation: Comparison, left: Value, right: Value) -> Formula {
    let complement = match operation {
        Comparison::Equal => Comparison::NotEqual,
        Comparison::NotEqual => Comparison::Equal,
        Comparison::Less => Comparison::GreaterEqual,
        Comparison::LessEqual => Comparison::Greater,
        Comparison::Greater => Comparison::LessEqual,
        Comparison::GreaterEqual => Comparison::Less,
    };
    compare(complement, left, right)
}

fn has_directive(predicate: &Predicate) -> bool {
    match predicate {
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            has_directive(left) || has_directive(right)
        }
        Predicate::Conditional {
            then_predicate,
            else_predicate,
            ..
        } => has_directive(then_predicate) || has_directive(else_predicate),
        Predicate::Quantified(claim) => !matches!(claim.action, QuantifiedAction::Claim),
        _ => false,
    }
}

fn unsigned(ty: Ty) -> Check<u8> {
    match ty {
        Ty::Unsigned(bits @ (8 | 16 | 32 | 64)) => Ok(bits),
        _ => Err(OUTSIDE.into()),
    }
}

#[derive(Clone, Copy)]
enum Records<'a, 's> {
    Declarations(&'a Types<'s>),
    Runtime(&'a crate::ir::Program),
    Provider(&'a crate::ir::Program),
}

struct Source<'a, 's> {
    lemma: &'a Function,
    models: &'a [Function],
    records: Records<'a, 's>,
    view_arguments: Option<&'a [Option<usize>]>,
    ranked_imports: Option<&'a crate::package_proof::PublishedClaims>,
}

impl Source<'_, '_> {
    fn argument(&self, slot: usize) -> Check<Ty> {
        if slot >= self.lemma.parameters {
            return Err(OUTSIDE.into());
        }
        self.lemma
            .locals
            .get(slot)
            .copied()
            .ok_or_else(|| OUTSIDE.into())
    }

    fn view(&self, slot: usize) -> Check<View> {
        if !matches!(self.argument(slot)?, Ty::Slice { mutable: false, .. }) {
            return Err(OUTSIDE.into());
        }
        let origin = match self.view_arguments {
            Some(actuals) => actuals.get(slot).copied().flatten().ok_or(OUTSIDE)?,
            None => slot,
        };
        Ok(View::Argument(origin))
    }

    fn view_at(&self, slot: usize, scope: &Scope, entry: bool) -> Check<View> {
        if let Some(actual) = scope.model_views.get(&slot) {
            return Ok(actual.clone());
        }
        if scope.mutable_view != Some(slot) {
            return self.view(slot);
        }
        if !entry && let Some((point, value)) = &scope.word_write {
            return Ok(View::Written(
                slot,
                Box::new(point.clone()),
                Box::new(value.clone()),
            ));
        }
        Ok(View::Argument(slot))
    }

    // The typed, read-only provider lemma denotes a distinct immutable view
    // for each storage field of each argument. Current and entry views agree.
    fn projected_view(&self, slot: usize, offset: usize) -> Check<(View, crate::ir::Element)> {
        let Records::Provider(program) = self.records else {
            return Err(OUTSIDE.into());
        };
        let Ty::RecordRef {
            id, mutable: false, ..
        } = self.argument(slot)?
        else {
            return Err(OUTSIDE.into());
        };
        if program.opaque_types.get(&id) != self.lemma.representation_scope.as_ref() {
            return Err(OUTSIDE.into());
        }
        let layout = program.owned_aggregates.get(&id).ok_or(OUTSIDE)?;
        let crate::ir::OwnedFields::Record(fields) = &layout.fields else {
            return Err(OUTSIDE.into());
        };
        let Some((_, Ty::Storage { element })) = fields.iter().find(|&&(at, _)| at == offset)
        else {
            return Err(OUTSIDE.into());
        };
        let stride = usize::from(crate::ir::MAX_AGGREGATE_WORDS) + 1;
        if offset >= stride || slot >= super::proof_models::MAX_MODEL_PARAMETERS {
            return Err(OUTSIDE.into());
        }
        let identity = super::proof_models::MAX_MODEL_PARAMETERS + stride * slot + offset;
        Ok((View::Argument(identity), *element))
    }

    fn place(&self, place: &QuantifiedPlace, scope: &Scope) -> Check<View> {
        if let Some(field) = place.field {
            let (view, element) = self.projected_view(place.local, field)?;
            return if element == place.element {
                Ok(view)
            } else {
                Err(OUTSIDE.into())
            };
        }
        if place.old && scope.mutable_view != Some(place.local) {
            return Err(OUTSIDE.into());
        }
        self.view_at(place.local, scope, place.old)
    }

    fn field(&self, record: Ty, offset: usize, ty: Ty) -> Check<usize> {
        let Records::Declarations(types) = self.records else {
            let (Records::Runtime(program) | Records::Provider(program)) = self.records else {
                unreachable!()
            };
            let Ty::Aggregate { id, .. } = record else {
                return Err(OUTSIDE.into());
            };
            if let Some(fields) = program.flat_scalar_records.get(&id) {
                if fields.get(offset) != Some(&ty) {
                    return Err(OUTSIDE.into());
                }
                return Ok(fields[..offset]
                    .iter()
                    .filter(|&&field| unsigned(field).is_ok())
                    .count());
            }
            let fields = program.direct_record_fields.get(&id).ok_or(OUTSIDE)?;
            if !fields
                .iter()
                .any(|&(at, field)| at == offset && field == ty)
            {
                return Err(OUTSIDE.into());
            }
            return Ok(fields
                .iter()
                .filter(|&&(at, field)| at < offset && unsigned(field).is_ok())
                .count());
        };
        let fields = types.record(record).map_err(String::from)?;
        if !fields
            .values()
            .any(|field| field.ty == ty && field.offset == offset)
        {
            return Err(OUTSIDE.into());
        }
        // Resolve the native offset once, then use the declaration order
        // of the record's readable integer fields.
        Ok(fields
            .values()
            .filter(|field| field.offset < offset && unsigned(field.ty).is_ok())
            .count())
    }

    fn lex_observation(&self, spec: crate::proof::LexRankSpec) -> Check<LexObservation> {
        let Ty::Slice {
            element: keys,
            mutable: false,
        } = self.argument(spec.keys)?
        else {
            return Err(OUTSIDE.into());
        };
        if keys.ty() != spec.record
            || self.argument(spec.bytes)?
                != (Ty::Slice {
                    element: crate::ir::Element::Unsigned(8),
                    mutable: false,
                })
        {
            return Err(OUTSIDE.into());
        }
        let [offset, length, index] = spec.fields;
        let field = |offset| self.field(spec.record, offset, Ty::Unsigned(64));
        Ok(LexObservation {
            keys: spec.keys,
            bytes: spec.bytes,
            fields: [field(offset)?, field(length)?, field(index)?],
        })
    }

    fn read_point(&self, value: Value) -> Value {
        // Substitution at a call may insert a literal origin into an index.
        // A neutral offset preserves the same immutable observation.
        if self.view_arguments.is_none() {
            return value;
        }
        match value {
            Value::Add(left, right) if *left == Value::Integer(0) => self.read_point(*right),
            Value::Add(left, right) | Value::Subtract(left, right)
                if *right == Value::Integer(0) =>
            {
                self.read_point(*left)
            }
            other => other,
        }
    }

    fn value(&self, term: &Term, scope: &Scope) -> Check<Value> {
        let narrow = |value: &Term| self.value(value, scope).map(Box::new);
        Ok(match term {
            Term::Constant(value) => Value::Integer(*value),
            Term::CallCount if matches!(self.records, Records::Runtime(_)) => {
                scope.call_count.clone().ok_or(OUTSIDE)?
            }
            Term::Local(slot) => {
                if let Some(value) = scope.locals.get(slot) {
                    return Ok(value.clone());
                }
                unsigned(self.argument(*slot)?)?;
                Value::Argument(*slot)
            }
            Term::Length(slot) => Value::Length(Box::new(self.view_at(*slot, scope, true)?)),
            Term::Field {
                local,
                offset,
                ty: Ty::Unsigned(64),
            } if matches!(self.records, Records::Provider(_)) => {
                let (view, _) =
                    self.projected_view(*local, offset.checked_sub(1).ok_or(OUTSIDE)?)?;
                Value::Length(Box::new(view))
            }
            Term::Field { local, offset, ty } if matches!(self.records, Records::Runtime(_)) => {
                if let Some((field, value)) = scope.tagged_fields.get(&(*local, *offset)) {
                    if field != ty {
                        return Err(OUTSIDE.into());
                    }
                    return Ok(value.clone());
                }
                if let Some(result) = scope.returned.as_ref().filter(|saved| saved.slot == *local) {
                    result
                        .fields
                        .get(offset)
                        .filter(|(field, _)| field == ty)
                        .map(|(_, value)| value.clone())
                        .ok_or(OUTSIDE)?
                } else {
                    scope
                        .observations
                        .get(local)
                        .ok_or(OUTSIDE)?
                        .field(self, *offset, *ty)?
                }
            }

            Term::Old(term) if matches!(self.records, Records::Provider(_)) => {
                self.value(term, scope)?
            }
            Term::Old(term) if scope.mutable_view.is_some() => {
                let mut entry = scope.clone();
                entry.set_word_write(None);
                self.value(term, &entry)?
            }
            Term::Index { local, index, ty } => Value::Read(
                Box::new(self.view_at(*local, scope, false)?),
                Box::new(self.read_point(self.value(index, scope)?)),
                None,
                unsigned(*ty)?,
            ),
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ty,
            } => {
                let view = if let Some(storage_offset) = storage_offset {
                    let (view, element) = self.projected_view(*local, *storage_offset)?;
                    if element.ty() != *record {
                        return Err(OUTSIDE.into());
                    }
                    view
                } else {
                    self.view(*local)?
                };
                Value::Read(
                    Box::new(view),
                    narrow(index)?,
                    Some(self.field(*record, *offset, *ty)?),
                    unsigned(*ty)?,
                )
            }
            Term::StorageIndex {
                local,
                storage_offset,
                index,
                element,
            } => {
                let (view, expected) = self.projected_view(*local, *storage_offset)?;
                if expected != *element {
                    return Err(OUTSIDE.into());
                }
                Value::Read(
                    Box::new(view),
                    narrow(index)?,
                    None,
                    unsigned(element.ty())?,
                )
            }
            Term::Add(left, right) => Value::Add(narrow(left)?, narrow(right)?),
            Term::Subtract(left, right) => Value::Subtract(narrow(left)?, narrow(right)?),
            Term::Multiply(left, right) => match (left.as_ref(), right.as_ref()) {
                (Term::Constant(scale), value) | (value, Term::Constant(scale)) => Value::Scale(
                    narrow(value)?,
                    u64::try_from(*scale).map_err(|_| OUTSIDE.to_owned())?,
                ),
                _ => return Err(OUTSIDE.into()),
            },
            Term::LexRank { view, index } => {
                Value::LexRank(self.lex_observation(*view)?, narrow(index)?)
            }
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn sequence(
        &self,
        sequence: &QuantifiedSequence<Term, QuantifiedPlace>,
        scope: &Scope,
        depth: usize,
    ) -> Check<View> {
        Ok(match sequence {
            QuantifiedSequence::View { place, .. } => self.place(place, scope)?,
            QuantifiedSequence::Slice {
                sequence,
                first,
                end,
            } => View::Slice(
                Box::new(self.sequence(sequence, scope, depth)?),
                Box::new(self.quantified_value(first, scope, depth)?),
                Box::new(self.quantified_value(end, scope, depth)?),
            ),
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn quantified_value(
        &self,
        value: &QuantifiedTerm<Term, QuantifiedPlace>,
        scope: &Scope,
        depth: usize,
    ) -> Check<Value> {
        let visit = |value| self.quantified_value(value, scope, depth).map(Box::new);
        let projection = |field: &Option<(Ty, usize)>, ty| {
            field
                .map(|(record, offset)| self.field(record, offset, ty))
                .transpose()
        };
        Ok(match value {
            QuantifiedTerm::Free(term) => self.value(term, scope)?,
            QuantifiedTerm::Bound(index) if *index < depth => Value::Bound(depth - 1 - index),
            QuantifiedTerm::Read {
                sequence,
                index,
                ty,
                projection: field,
            } => Value::Read(
                Box::new(self.place(sequence, scope)?),
                visit(index)?,
                projection(field, *ty)?,
                unsigned(*ty)?,
            ),
            QuantifiedTerm::SequenceRead {
                sequence,
                index,
                ty,
                projection: field,
            } => Value::Read(
                Box::new(self.sequence(sequence, scope, depth)?),
                visit(index)?,
                projection(field, *ty)?,
                unsigned(*ty)?,
            ),
            QuantifiedTerm::SequenceLength(sequence) => {
                let view = self.sequence(sequence, scope, depth)?;
                Value::Length(Box::new(match view {
                    View::Written(slot, ..) => View::Argument(slot),
                    view => view,
                }))
            }
            QuantifiedTerm::WordArgument { value, ty } => {
                let value = visit(value)?;
                let width = unsigned(*ty)?;
                if width == 64
                    && matches!(value.as_ref(), Value::Length(view) if matches!(view.as_ref(), View::Argument(_)))
                    || matches!(value.as_ref(), Value::Read(.., bits) if *bits <= width)
                    || scope
                        .runtime_widths
                        .get(value.as_ref())
                        .is_some_and(|known| *known <= width)
                {
                    *value
                } else {
                    Value::Narrow(value, width)
                }
            }
            QuantifiedTerm::RankedCall {
                binding,
                name,
                arguments,
            } => self.ranked_call(*binding, name, arguments, scope, depth)?,
            QuantifiedTerm::WordOperation {
                operator,
                width,
                left,
                right,
            } => Value::Word(
                models::WordOperation::resolve(*operator)?,
                unsigned(Ty::Unsigned(*width))?,
                visit(left)?,
                visit(right)?,
            ),
            QuantifiedTerm::Add(left, right) => Value::Add(visit(left)?, visit(right)?),
            QuantifiedTerm::Subtract(left, right) => Value::Subtract(visit(left)?, visit(right)?),
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn quantified(
        &self,
        formula: &QuantifiedBody<Term, QuantifiedPlace>,
        scope: &Scope,
        depth: usize,
    ) -> Check<Formula> {
        let translate = |formula| self.quantified(formula, scope, depth).map(Box::new);
        let value = |value| self.quantified_value(value, scope, depth);
        Ok(match formula {
            QuantifiedBody::Truth(truth) => Formula::Truth(*truth),
            QuantifiedBody::Compare(operation, left, right) => {
                compare(*operation, value(left)?, value(right)?)
            }
            QuantifiedBody::And(left, right) => Formula::And(translate(left)?, translate(right)?),
            QuantifiedBody::Or(left, right) => Formula::Or(translate(left)?, translate(right)?),
            QuantifiedBody::If(guard, yes, no) => {
                Formula::If(translate(guard)?, translate(yes)?, translate(no)?)
            }
            QuantifiedBody::Quantify {
                existential,
                extent,
                body,
            } => Formula::Bounded {
                existential: *existential,
                extent: value(extent)?,
                body: Box::new(self.quantified(body, scope, depth + 1)?),
            },
        })
    }

    fn prefix(&self, spec: &crate::proof::PrefixSpec, scope: &Scope) -> Check<Formula> {
        use crate::proof::{PrefixProjection, PrefixRhs};
        if spec.storage_offset.is_some() || spec.entry || spec.mask.is_some() {
            return Err(OUTSIDE.into());
        }
        let view = self.view(spec.local)?;
        let project = match spec.projection {
            PrefixProjection::Integer(ty) => (None, unsigned(ty)?, None),
            PrefixProjection::Record { offset, ty, record } => {
                (Some(self.field(record, offset, ty)?), unsigned(ty)?, None)
            }
            PrefixProjection::LexRank {
                record,
                fields,
                bytes,
            } => (
                None,
                0,
                Some(self.lex_observation(crate::proof::LexRankSpec {
                    keys: spec.local,
                    bytes,
                    record,
                    fields,
                })?),
            ),
            _ => return Err(OUTSIDE.into()),
        };
        let index = match &spec.shift {
            Some(shift) => Value::Add(
                Box::new(self.value(shift, scope)?),
                Box::new(Value::Bound(0)),
            ),
            None => Value::Bound(0),
        };
        let read = |index| {
            if let Some(observation) = project.2 {
                Value::LexRank(observation, Box::new(index))
            } else {
                Value::Read(
                    Box::new(view.clone()),
                    Box::new(index),
                    project.0,
                    project.1,
                )
            }
        };
        let rhs = match &spec.rhs {
            PrefixRhs::Fixed(value) => self.value(value, scope)?,
            PrefixRhs::Index => Value::Bound(0),
            PrefixRhs::Adjacent => read(Value::Add(
                Box::new(index.clone()),
                Box::new(Value::Integer(1)),
            )),
            PrefixRhs::HeapChild(offset @ (1 | 2)) => read(Value::Add(
                Box::new(Value::Scale(Box::new(index.clone()), 2)),
                Box::new(Value::Integer(i128::from(*offset))),
            )),
            _ => return Err(OUTSIDE.into()),
        };
        let mut body = compare(spec.comparison, read(index), rhs);
        let bound = Value::Bound(0);
        let lower = spec
            .lower
            .as_ref()
            .map(|value| self.value(value, scope))
            .transpose()?
            .map(|value| compare(Comparison::LessEqual, value, bound.clone()));
        let excluded = spec
            .excluded
            .as_ref()
            .map(|value| self.value(value, scope))
            .transpose()?
            .map(|value| compare(Comparison::NotEqual, bound, value));
        let guard = match (lower, excluded) {
            (Some(lower), Some(excluded)) => {
                Some(Formula::And(Box::new(lower), Box::new(excluded)))
            }
            (Some(guard), None) | (None, Some(guard)) => Some(guard),
            (None, None) => None,
        };
        if let Some(guard) = guard {
            body = Formula::If(
                Box::new(guard),
                Box::new(body),
                Box::new(Formula::Truth(true)),
            );
        }
        Ok(Formula::Bounded {
            existential: false,
            extent: self.value(&spec.bound, scope)?,
            body: Box::new(body),
        })
    }

    fn remember_requirement(&self, requirement: &Predicate, scope: &mut Scope) -> Check<()> {
        if matches!(self.records, Records::Provider(_)) {
            match requirement {
                Predicate::And(left, right) => {
                    self.remember_requirement(left, scope)?;
                    return self.remember_requirement(right, scope);
                }
                Predicate::OpaqueModel(model) => {
                    return self
                        .remember_requirement(model.concrete.as_deref().ok_or(OUTSIDE)?, scope);
                }
                // A proof may leave an unrelated conjunct unused.
                Predicate::ChainIndex(spec)
                    if matches!(
                        spec.claim,
                        crate::proof::ChainClaim::Index | crate::proof::ChainClaim::IndexOrEmpty
                    ) =>
                {
                    return Ok(());
                }
                _ => {}
            }
        }
        scope.remember(self.formula(requirement, scope)?);
        Ok(())
    }

    fn formula(&self, formula: &Predicate, scope: &Scope) -> Check<Formula> {
        let translate = |formula| self.formula(formula, scope).map(Box::new);
        Ok(match formula {
            Predicate::Truth(truth) => Formula::Truth(*truth),
            Predicate::BooleanField { local, offset }
                if matches!(self.records, Records::Runtime(_)) =>
            {
                compare(
                    Comparison::Equal,
                    self.value(
                        &Term::Field {
                            local: *local,
                            offset: *offset,
                            ty: Ty::Bool,
                        },
                        scope,
                    )?,
                    Value::Integer(1),
                )
            }
            Predicate::BooleanTerm(term) if matches!(self.records, Records::Runtime(_)) => compare(
                Comparison::Equal,
                self.value(term, scope)?,
                Value::Integer(1),
            ),
            Predicate::EqualBool(left, right, equal)
                if matches!(self.records, Records::Runtime(_)) =>
            {
                let left = self.formula(left, scope)?;
                let right = self.formula(right, scope)?;
                let opposite = guards::negate(&right);
                let (when_true, when_false) = if *equal {
                    (right, opposite)
                } else {
                    (opposite, right)
                };
                Formula::If(Box::new(left), Box::new(when_true), Box::new(when_false))
            }
            Predicate::OpaqueModel(model) if matches!(self.records, Records::Provider(_)) => {
                self.formula(model.concrete.as_deref().ok_or(OUTSIDE)?, scope)?
            }
            Predicate::ResultMatch {
                local,
                offset: 0,
                arms,
                ..
            } if matches!(self.records, Records::Runtime(_)) => {
                let returned = scope
                    .returned
                    .as_ref()
                    .filter(|saved| saved.slot == *local)
                    .ok_or(OUTSIDE)?;
                let arm = arms
                    .iter()
                    .find(|(tag, _)| *tag == returned.tag)
                    .ok_or(OUTSIDE)?;
                self.formula(&arm.1, scope)?
            }
            Predicate::SequencePrefix(spec) if spec.witness.is_none() => {
                self.prefix(spec, scope)?
            }

            Predicate::SameBytes {
                destination,
                at,
                source,
                offset,
                count,
            } => {
                let argument = |sequence: &crate::proof::ProofSequence| {
                    if sequence.capture.is_some()
                        || sequence.file_image
                        || sequence.region_offset.is_some()
                        || sequence.inline_bytes.is_some()
                        || sequence.storage
                        || sequence.old
                        || self.argument(sequence.local)?
                            != (Ty::Slice {
                                element: crate::ir::Element::Unsigned(8),
                                mutable: false,
                            })
                    {
                        return Err(OUTSIDE.to_owned());
                    }
                    let View::Argument(origin) = self.view(sequence.local)? else {
                        return Err(OUTSIDE.to_owned());
                    };
                    Ok(origin)
                };
                Formula::Bytes {
                    left: argument(destination)?,
                    left_at: self.value(at, scope)?,
                    right: argument(source)?,
                    right_at: self.value(offset, scope)?,
                    length: self.value(count, scope)?,
                }
            }
            Predicate::Boolean(slot) => {
                let value = if let Some(value) = scope.locals.get(slot) {
                    value.clone()
                } else if self.argument(*slot)? == Ty::Bool {
                    Value::Argument(*slot)
                } else {
                    return Err(OUTSIDE.into());
                };
                compare(Comparison::Equal, value, Value::Integer(1))
            }
            Predicate::Compare(operation, left, right) => compare(
                *operation,
                self.value(left, scope)?,
                self.value(right, scope)?,
            ),
            Predicate::And(left, right) => Formula::And(translate(left)?, translate(right)?),
            Predicate::Or(left, right) => Formula::Or(translate(left)?, translate(right)?),
            Predicate::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => Formula::If(
                translate(condition)?,
                translate(then_predicate)?,
                translate(else_predicate)?,
            ),
            Predicate::Quantified(claim) if matches!(claim.action, QuantifiedAction::Claim) => {
                self.quantified(&claim.formula, scope, 0)?
            }
            _ => return Err(OUTSIDE.into()),
        })
    }
}

#[derive(Clone, Default)]
struct Scope {
    formulas: Vec<Formula>,
    rewritten: OnceCell<Rc<[OnceCell<Formula>]>>,
    locals: BTreeMap<usize, Value>,
    observations: BTreeMap<usize, runtime::RecordObservation>,
    next_call: usize,
    call_count: Option<Value>,
    model_views: BTreeMap<usize, View>,
    tagged_fields: BTreeMap<(usize, usize), (Ty, Value)>,
    runtime_widths: BTreeMap<Value, u8>,
    returned: Option<runtime::RuntimeOutcome>,
    mutable_view: Option<usize>,
    word_write: Option<(Value, Value)>,
}

impl Scope {
    fn remember(&mut self, formula: Formula) {
        if let Formula::And(left, right) = formula {
            self.remember(*left);
            self.remember(*right);
        } else {
            self.rewritten.take();
            self.formulas.push(formula);
        }
    }

    fn checked_remainder_alias<'a>(
        &self,
        fact: &'a Formula,
    ) -> Option<(&'a Value, &'a Value, &'a Value)> {
        let (alias, word, width, divisor) = match fact {
            Formula::Compare(
                Comparison::Equal,
                alias @ Value::Arbitrary(_),
                word @ Value::Word(models::WordOperation::Remainder, width, _, divisor),
            )
            | Formula::Compare(
                Comparison::Equal,
                word @ Value::Word(models::WordOperation::Remainder, width, _, divisor),
                alias @ Value::Arbitrary(_),
            ) => (alias, word, width, divisor),
            _ => return None,
        };
        (self.runtime_widths.get(alias) == Some(width)).then_some((alias, word, divisor))
    }

    fn known_remainder_bound(&self, formula: &Formula) -> bool {
        let Formula::Compare(Comparison::Less, cell, divisor) = formula else {
            return false;
        };
        self.formulas.iter().any(|fact| {
            self.checked_remainder_alias(fact)
                .is_some_and(|(alias, _, bound)| alias == cell && bound == divisor)
        })
    }

    // The exact returning contract can name a checked symbolic remainder
    // with an affine cell. Carry that identity into arithmetic comparisons.
    fn with_checked_remainder_alias(&self, formula: &Formula) -> Formula {
        self.formulas
            .iter()
            .filter_map(|fact| self.checked_remainder_alias(fact))
            .fold(formula.clone(), |formula, (alias, word, _)| {
                formula.map(0, &|term, _| (term == word).then(|| alias.clone()))
            })
    }

    fn with_equal_entry_index(&self, formula: &Formula) -> Formula {
        self.formulas
            .iter()
            .rev()
            .fold(formula.clone(), |formula, fact| match fact {
                Formula::Compare(
                    Comparison::Equal,
                    Value::Arbitrary(id),
                    value,
                )
                | Formula::Compare(
                    Comparison::Equal,
                    value,
                    Value::Arbitrary(id),
                ) if matches!(value, Value::Argument(_))
                    || matches!(value, Value::Length(view) if matches!(view.as_ref(), View::Argument(_)))
                    || self.word_write.as_ref().is_some_and(|(written, _)| written == value)
                => formula.map(0, &|term, _| {
                    (*term == Value::Arbitrary(*id)).then(|| value.clone())
                }),
                _ => formula,
            })
    }

    fn written_value(&self, term: &Value) -> Option<Value> {
        let Value::Read(view, point, None, width) = term else {
            return None;
        };
        let View::Written(slot, written, value) = view.as_ref() else {
            return None;
        };
        let known = |query: &Formula| {
            self.formulas
                .iter()
                .any(|fact| self.with_equal_entry_index(fact) == *query)
        };
        if point == written
            || known(&compare(
                Comparison::Equal,
                *point.clone(),
                *written.clone(),
            ))
        {
            return Some(*value.clone());
        }
        let distinct = [
            compare(Comparison::NotEqual, *point.clone(), *written.clone()),
            compare(Comparison::Less, *point.clone(), *written.clone()),
            compare(Comparison::Less, *written.clone(), *point.clone()),
        ];
        distinct
            .iter()
            .any(known)
            .then(|| Value::Read(Box::new(View::Argument(*slot)), point.clone(), None, *width))
    }

    fn rewrite(&self, formula: &Formula) -> Formula {
        fn scalar(value: &Value) -> bool {
            match value {
                Value::Integer(_) | Value::Argument(_) | Value::Arbitrary(_) => true,
                Value::Length(view) => matches!(view.as_ref(), View::Argument(_)),
                Value::Add(a, b) | Value::Subtract(a, b) => scalar(a) && scalar(b),
                _ => false,
            }
        }
        let overlay = self
            .word_write
            .is_some()
            .then(|| formula.map(0, &|term, _| self.written_value(term)));
        let checked = overlay.as_ref().unwrap_or(formula).map(0, &|term, _| {
            let Value::Narrow(value, width) = term else {
                return None;
            };
            self.runtime_widths
                .get(value.as_ref())
                .is_some_and(|known| known <= width)
                .then(|| *value.clone())
        });
        let mut wanted = self.with_equal_entry_index(&self.with_checked_remainder_alias(&checked));
        let has_computed_fact = self.formulas.iter().any(|fact| {
            matches!(
                fact,
                Formula::Compare(_, Value::Model(_) | Value::Word(..), _)
                    | Formula::Compare(_, _, Value::Model(_) | Value::Word(..))
            )
        });
        if !has_computed_fact {
            return wanted;
        }
        for fact in &self.formulas {
            // Entry aliases in a readonly scope can only replace a value
            // with an argument or its length. They cannot introduce a read.
            if self.word_write.is_none()
                && !matches!(
                    fact,
                    Formula::Compare(Comparison::Equal, Value::Read(..), _)
                        | Formula::Compare(Comparison::Equal, _, Value::Read(..))
                )
            {
                continue;
            }
            let (read, value) = match self.with_equal_entry_index(fact) {
                Formula::Compare(Comparison::Equal, read @ Value::Read(..), value)
                    if scalar(&value) =>
                {
                    (read, value)
                }
                Formula::Compare(Comparison::Equal, value, read @ Value::Read(..))
                    if scalar(&value) =>
                {
                    (read, value)
                }
                Formula::Compare(
                    Comparison::Equal,
                    read @ Value::Read(..),
                    Value::Narrow(value, _),
                ) if scalar(&value) => (read, *value),
                Formula::Compare(
                    Comparison::Equal,
                    Value::Narrow(value, _),
                    read @ Value::Read(..),
                ) if scalar(&value) => (read, *value),
                _ => continue,
            };
            // An equality in this scope establishes the value and
            // definedness of this exact immutable observation.
            wanted = wanted.map(0, &|term, _| (term == &read).then(|| value.clone()));
        }
        let wanted = wanted.map(0, &|term, _| match term {
            Value::Subtract(value, b) => match value.as_ref() {
                Value::Add(a, c) if b == c && matches!(b.as_ref(), Value::Integer(_)) => {
                    Some(*a.clone())
                }
                _ => None,
            },
            _ => None,
        });
        wanted.map(0, &|term, _| {
            let Value::Narrow(value, 64) = term else {
                return None;
            };
            if !matches!(value.as_ref(), Value::Arbitrary(_)) {
                return None;
            }
            self.formulas
                .iter()
                .any(|fact| {
                    matches!(fact, Formula::Compare(Comparison::Less, point, Value::Length(view))
                    if point == value.as_ref() && matches!(view.as_ref(), View::Argument(_)))
                })
                .then(|| *value.clone())
        })
    }

    fn rewritten_formulas(&self) -> impl Iterator<Item = &Formula> {
        // A rewrite depends only on this scope's formulas, checked widths,
        // and write. Forks can share these results until one changes.
        let rewritten = self
            .rewritten
            .get_or_init(|| (0..self.formulas.len()).map(|_| OnceCell::new()).collect());
        self.formulas
            .iter()
            .zip(rewritten.iter())
            .map(|(formula, cell)| cell.get_or_init(|| self.rewrite(formula)))
    }

    fn knows(&self, wanted: &Formula) -> bool {
        self.rewritten_formulas().any(|fact| fact == wanted)
    }

    fn remove_formula(&mut self, index: usize) {
        self.rewritten.take();
        self.formulas.remove(index);
    }

    fn remember_width(&mut self, value: Value, width: u8) {
        self.rewritten.take();
        self.runtime_widths.insert(value, width);
    }

    fn copy_widths(&mut self, other: &Self) {
        self.rewritten.take();
        self.runtime_widths.clone_from(&other.runtime_widths);
    }

    fn set_word_write(&mut self, write: Option<(Value, Value)>) {
        self.rewritten.take();
        self.word_write = write;
    }
}

struct Checker<'a, 's> {
    source: Source<'a, 's>,
    symbols: BTreeMap<Value, usize>,
    roots: BTreeMap<[u8; 32], Judgment>,
    next: usize,
    remaining: usize,
    forward_body: bool,
    branch_requirements: bool,
    logical_views: bool,
}

impl Checker<'_, '_> {
    fn step(&mut self) -> Check<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("scoped lemma exceeds proof budget")?;
        Ok(())
    }

    fn linear(&mut self, term: &Value) -> Check<Linear> {
        Ok(match term {
            Value::Integer(value) => Linear::constant(*value),
            Value::Read(view, point, field, width) => {
                let point = self.normalize_point(point)?;
                let read = Value::Read(view.clone(), Box::new(point), *field, *width);
                let next = self.symbols.len();
                Linear::symbol(*self.symbols.entry(read).or_insert(next))
            }
            Value::LexRank(observation, point) => {
                let rank = Value::LexRank(*observation, Box::new(self.normalize_point(point)?));
                let next = self.symbols.len();
                Linear::symbol(*self.symbols.entry(rank).or_insert(next))
            }
            Value::Argument(_) | Value::Arbitrary(_) | Value::Quotient(..) => {
                let next = self.symbols.len();
                Linear::symbol(*self.symbols.entry(term.clone()).or_insert(next))
            }
            Value::Length(view) if matches!(view.as_ref(), View::Argument(_)) => {
                let next = self.symbols.len();
                Linear::symbol(*self.symbols.entry(term.clone()).or_insert(next))
            }
            Value::Length(view) if self.logical_views => {
                let View::Slice(_, start, end) = view.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                self.linear(end)?.sub(self.linear(start)?)?
            }
            Value::Add(left, right) => self.linear(left)?.add(self.linear(right)?)?,
            Value::Subtract(left, right) => self.linear(left)?.sub(self.linear(right)?)?,
            Value::Scale(value, scale) => self.linear(value)?.scale(i128::from(*scale))?,
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn normalize_point(&mut self, point: &Value) -> Check<Value> {
        if !matches!(
            point,
            Value::Add(..) | Value::Subtract(..) | Value::Scale(..)
        ) || !body::total_with_budget(point, &mut 256)
        {
            return Ok(point.clone());
        }
        let linear = self.linear(point)?;
        if linear.terms.is_empty() && u64::try_from(linear.constant).is_ok() {
            return Ok(Value::Integer(linear.constant));
        }
        if linear.terms.len() == 1
            && let Some((&symbol, &1)) = linear.terms.iter().next()
            && let Some((canonical, _)) = self.symbols.iter().find(|(_, id)| **id == symbol)
            && u64::try_from(linear.constant.unsigned_abs()).is_ok()
        {
            let offset = Box::new(Value::Integer(linear.constant.abs()));
            return Ok(match linear.constant.cmp(&0) {
                std::cmp::Ordering::Less => Value::Subtract(Box::new(canonical.clone()), offset),
                std::cmp::Ordering::Greater => Value::Add(Box::new(canonical.clone()), offset),
                std::cmp::Ordering::Equal => canonical.clone(),
            });
        }
        Ok(point.clone())
    }

    fn comparison(
        &mut self,
        operation: Comparison,
        left: &Value,
        right: &Value,
    ) -> Check<Vec<Linear>> {
        let difference = self.linear(right)?.sub(self.linear(left)?)?;
        Ok(match operation {
            Comparison::Less => vec![difference.add(Linear::constant(-1))?],
            Comparison::LessEqual => vec![difference],
            Comparison::Equal => vec![difference.clone(), difference.scale(-1)?],
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn affine(&mut self, scope: &Scope, mut goal: Linear) -> Check<()> {
        let mut premises = Vec::new();
        for fact in &scope.formulas {
            if matches!(fact, Formula::Compare(..))
                && let Formula::Compare(operation, left, right) =
                    scope.with_checked_remainder_alias(fact)
                && let Ok(rows) = self.comparison(operation, &left, &right)
            {
                premises.extend(rows);
            }
        }
        let quotient_terms: Vec<_> = premises
            .iter()
            .chain([&goal])
            .flat_map(|row| row.terms.keys().copied())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter_map(|id| {
                self.symbols.iter().find_map(|(term, &symbol)| match term {
                    Value::Quotient(dividend, divisor, _) if symbol == id => {
                        Some((id, dividend.clone(), *divisor))
                    }
                    _ => None,
                })
            })
            .collect();
        for (symbol, dividend, divisor) in quotient_terms {
            let remainder = self
                .linear(&dividend)?
                .sub(Linear::symbol(symbol).scale(i128::from(divisor))?)?;
            premises.push(remainder.clone());
            premises.push(Linear::constant(i128::from(divisor - 1)).sub(remainder)?);
        }
        let used: BTreeSet<_> = premises
            .iter()
            .chain([&goal])
            .flat_map(|row| row.terms.keys().copied())
            .collect();
        let mut indices = BTreeMap::new();
        for (value, &symbol) in self
            .symbols
            .iter()
            .filter(|(_, symbol)| used.contains(symbol))
        {
            let maximum = match value {
                Value::Argument(slot) => Some(
                    (1_i128
                        << match self.source.argument(*slot)? {
                            Ty::Bool => 1,
                            ty => unsigned(ty)?,
                        })
                        - 1,
                ),
                Value::Length(_) => Some(i128::from(u64::MAX)),
                Value::Read(_, _, _, width) => Some((1_i128 << width) - 1),
                Value::Quotient(_, divisor, width) => {
                    Some(((1_i128 << width) - 1) / i128::from(*divisor))
                }
                Value::Arbitrary(_) | Value::LexRank(..) => None,
                _ => return Err(OUTSIDE.into()),
            };
            indices.insert(symbol, indices.len());
            if !matches!(value, Value::LexRank(..)) {
                premises.push(Linear::symbol(symbol));
            }
            if let Some(maximum) = maximum {
                premises.push(Linear::constant(maximum).sub(Linear::symbol(symbol))?);
            }
        }
        if (goal.terms.is_empty() && goal.constant >= 0)
            || premises
                .iter()
                .any(|row| row.terms == goal.terms && row.constant <= goal.constant)
        {
            return Ok(());
        }
        // Order arithmetic symbols by logical identity and discard symbols
        // from earlier scopes before constructing the canonical obligation.
        for row in premises.iter_mut().chain([&mut goal]) {
            row.terms = std::mem::take(&mut row.terms)
                .into_iter()
                .map(|(symbol, coefficient)| (indices[&symbol], coefficient))
                .collect();
        }
        let root = Judgment::from_affine(&premises, &goal)?;
        if matches!(self.source.records, Records::Runtime(_))
            && runtime::mixed_immutable_views(self.source.lemma)
            && root.directly_inconsistent()
        {
            return Ok(());
        }
        self.roots.entry(root.key).or_insert(root);
        Ok(())
    }

    fn defined_scalar(&mut self, scope: &Scope, value: Value) -> Check<Value> {
        match value {
            Value::Model(call) => self.defined_application(scope, call),
            Value::Word(operator, width, left, right) => {
                self.defined_word(scope, operator, width, *left, *right)
            }
            Value::Narrow(value, width)
                if matches!(value.as_ref(), Value::Model(_) | Value::Word(..)) =>
            {
                self.model_word(scope, *value, width)
            }
            Value::Narrow(value, width) => {
                let value = self.defined_scalar(scope, *value)?;
                let linear = self.linear(&value)?;
                self.affine(scope, linear.clone())?;
                self.affine(scope, Linear::constant((1_i128 << width) - 1).sub(linear)?)?;
                Ok(value)
            }
            Value::Add(left, right) => Ok(Value::Add(
                Box::new(self.defined_scalar(scope, *left)?),
                Box::new(self.defined_scalar(scope, *right)?),
            )),
            Value::Subtract(left, right) => Ok(Value::Subtract(
                Box::new(self.defined_scalar(scope, *left)?),
                Box::new(self.defined_scalar(scope, *right)?),
            )),
            Value::Read(view, point, None, width) if matches!(view.as_ref(), View::Written(..)) => {
                let View::Written(slot, ..) = view.as_ref() else {
                    unreachable!()
                };
                let point = self.defined_scalar(scope, *point)?;
                self.interval(
                    scope,
                    &point,
                    &Value::Length(Box::new(View::Argument(*slot))),
                )?;
                Ok(Value::Read(view, Box::new(point), None, width))
            }
            Value::Read(view, point, field, width) => {
                let (root, offset, extent) = self.defined_view(scope, &view)?;
                let point = self.defined_scalar(scope, *point)?;
                self.interval(scope, &point, &extent)?;
                let point = if offset == Value::Integer(0) {
                    point
                } else {
                    Value::Add(Box::new(offset), Box::new(point))
                };
                Ok(Value::Read(
                    Box::new(View::Argument(root)),
                    Box::new(point),
                    field,
                    width,
                ))
            }
            Value::Length(view) if matches!(view.as_ref(), View::Slice(..)) => {
                Ok(self.defined_view(scope, &view)?.2)
            }
            Value::LexRank(observation, point) => {
                let point = self.defined_scalar(scope, *point)?;
                let keys = Value::Length(Box::new(View::Argument(observation.keys)));
                self.interval(scope, &point, &keys)?;
                Ok(Value::LexRank(observation, Box::new(point)))
            }
            Value::Scale(value, scale) => Ok(Value::Scale(
                Box::new(self.defined_scalar(scope, *value)?),
                scale,
            )),
            other => Ok(other),
        }
    }

    /// Resolve an immutable view after checking each slice against its
    /// immediate parent. Return its entry root, origin, and length.
    fn defined_view(&mut self, scope: &Scope, view: &View) -> Check<(usize, Value, Value)> {
        self.step()?;
        match view {
            View::Written(..) => Err(OUTSIDE.into()),
            View::Argument(slot) => Ok((
                *slot,
                Value::Integer(0),
                Value::Length(Box::new(view.clone())),
            )),
            View::Slice(parent, start, end) => {
                let (root, offset, capacity) = self.defined_view(scope, parent)?;
                let start = self.defined_scalar(scope, start.as_ref().clone())?;
                let end = self.defined_scalar(scope, end.as_ref().clone())?;
                for (left, right) in [
                    (Value::Integer(0), start.clone()),
                    (start.clone(), end.clone()),
                    (end.clone(), capacity),
                ] {
                    self.require(scope, &compare(Comparison::LessEqual, left, right))?;
                }
                let origin = if offset == Value::Integer(0) {
                    start.clone()
                } else {
                    Value::Add(Box::new(offset), Box::new(start.clone()))
                };
                Ok((
                    root,
                    origin,
                    Value::Subtract(Box::new(end), Box::new(start)),
                ))
            }
        }
    }

    fn require(&mut self, scope: &Scope, formula: &Formula) -> Check<()> {
        self.step()?;
        let wanted = scope.rewrite(formula);
        if scope.knows(&wanted) || scope.known_remainder_bound(&wanted) {
            return Ok(());
        }
        match wanted {
            Formula::Truth(true) => Ok(()),
            Formula::And(left, right) => {
                self.require(scope, &left)?;
                self.require(scope, &right)
            }
            Formula::Compare(operation, left, right) => {
                let left = self.defined_scalar(scope, left)?;
                let right = self.defined_scalar(scope, right)?;
                if operation == Comparison::Less
                    && self.source.ranked_imports.is_some()
                    && matches!(&left, Value::Word(models::WordOperation::Remainder, _, _, divisor)
                        if divisor.as_ref() == &right)
                {
                    return Ok(());
                }
                if matches!(operation, Comparison::Equal | Comparison::LessEqual)
                    && (self.equal_observation(scope, &left, &right)
                        || self.equal_defined_model_values(scope, &left, &right))
                {
                    return Ok(());
                }
                if self.logical_views
                    && self.transports_observation(scope, operation, &left, &right)
                {
                    return Ok(());
                }
                for goal in self.comparison(operation, &left, &right)? {
                    self.affine(scope, goal)?;
                }
                Ok(())
            }
            Formula::Bounded {
                existential,
                extent,
                body,
            } => {
                let extent = self.defined_scalar(scope, extent)?;
                let quantified = Formula::Bounded {
                    existential,
                    extent,
                    body,
                };
                if scope.knows(&quantified) || self.same_bounded_extent(scope, &quantified) {
                    Ok(())
                } else {
                    Err("scoped lemma has no checked bounded hypothesis".into())
                }
            }
            Formula::If(..) => self.require_guarded(scope, &wanted),
            _ => Err("scoped lemma has no checked hypothesis".into()),
        }
    }

    fn same_bounded_extent(&mut self, scope: &Scope, wanted: &Formula) -> bool {
        if !matches!(self.source.records, Records::Runtime(_)) {
            return false;
        }
        let Formula::Bounded {
            existential,
            extent,
            body,
        } = wanted
        else {
            return false;
        };
        scope.formulas.iter().any(|fact| {
            let Formula::Bounded {
                existential: assumed,
                extent: bound,
                body: predicate,
            } = scope.rewrite(fact)
            else {
                return false;
            };
            assumed == *existential
                && predicate == *body
                && self.direct_affine(scope, Comparison::Equal, extent, &bound)
        })
    }

    // A true conditional hypothesis establishes exactly one guarded
    // consequence. Each branch must independently be impossible before
    // using contradiction to close an arbitrary goal.
    fn contradiction(&mut self, mut scope: Scope) -> Check<()> {
        self.step()?;
        if scope.formulas.contains(&Formula::Truth(false)) {
            return Ok(());
        }
        let branch = scope
            .formulas
            .iter()
            .enumerate()
            .find_map(|(index, formula)| {
                let Formula::If(guard, yes, no) = scope.rewrite(formula) else {
                    return None;
                };
                let Formula::Compare(operator, left, right) = *guard else {
                    return None;
                };
                Some((
                    index,
                    compare(operator, left.clone(), right.clone()),
                    opposite(operator, left, right),
                    *yes,
                    *no,
                ))
            });
        let Some((index, guard, negation, yes, no)) = branch else {
            scope.formulas = scope.rewritten_formulas().cloned().collect();
            scope.rewritten.take();
            return self.affine(&scope, Linear::constant(-1));
        };
        scope.remove_formula(index);
        if scope.knows(&guard) {
            scope.remember(yes);
            return self.contradiction(scope);
        }
        if scope.knows(&negation) {
            scope.remember(no);
            return self.contradiction(scope);
        }
        let mut taken = scope.clone();
        taken.remember(guard);
        taken.remember(yes);
        self.contradiction(taken)?;
        scope.remember(negation);
        scope.remember(no);
        self.contradiction(scope)
    }

    fn interval(&mut self, scope: &Scope, point: &Value, extent: &Value) -> Check<()> {
        self.require(
            scope,
            &compare(Comparison::LessEqual, Value::Integer(0), point.clone()),
        )?;
        self.require(
            scope,
            &compare(Comparison::Less, point.clone(), extent.clone()),
        )
    }

    fn hints(&mut self, scope: &mut Scope, hint: &Predicate, goal: &Formula) -> Check<()> {
        self.step()?;
        if self.logical_views {
            for under in self.guarded_hint_paths(scope.clone(), hint)? {
                self.require_guarded(&under, goal)?;
            }
            return Ok(());
        }
        if let Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } = hint
            && has_directive(hint)
        {
            let Formula::Compare(operation, left, right) = self.source.formula(condition, scope)?
            else {
                return Err(OUTSIDE.into());
            };
            let left = self.defined_scalar(scope, left)?;
            let right = self.defined_scalar(scope, right)?;
            self.comparison(operation, &left, &right)?;
            let mut taken = scope.clone();
            taken.remember(compare(operation, left.clone(), right.clone()));
            self.hints(&mut taken, then_predicate, goal)?;
            let mut other = scope.clone();
            if operation == Comparison::Equal {
                // A branch whose exact opposite is already in scope is
                // unreachable. The entire source was typed before planning.
                if !scope.knows(&compare(Comparison::LessEqual, right.clone(), left.clone())) {
                    let mut lower = scope.clone();
                    lower.remember(compare(Comparison::Less, left.clone(), right.clone()));
                    self.hints(&mut lower, else_predicate, goal)?;
                }
                other.remember(compare(Comparison::Less, right, left));
            } else {
                other.remember(opposite(operation, left, right));
            }
            return self.hints(&mut other, else_predicate, goal);
        }
        self.assert(scope, hint)?;
        if matches!(
            goal,
            Formula::Bounded {
                existential: true,
                ..
            }
        ) && !scope.knows(&scope.rewrite(goal))
        {
            return self.contradiction(scope.clone());
        }
        self.require(scope, goal)
    }

    fn guarded_hint_paths(&mut self, mut scope: Scope, hint: &Predicate) -> Check<Vec<Scope>> {
        self.step()?;
        let mut checked = Vec::new();
        match hint {
            Predicate::And(a, b) => {
                for under in self.guarded_hint_paths(scope, a)? {
                    checked.extend(self.guarded_hint_paths(under, b)?);
                }
            }
            Predicate::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } if has_directive(hint) => {
                let guard = self.source.formula(condition, &scope)?;
                for (truth, branch) in [(true, then_predicate), (false, else_predicate)] {
                    for under in self.guard_cases(&scope, &guard, truth)? {
                        checked.extend(self.guarded_hint_paths(under, branch)?);
                    }
                }
            }
            _ => {
                self.assert(&mut scope, hint)?;
                checked.push(scope);
            }
        }
        if checked.len() > 128 {
            return Err(OUTSIDE.into());
        }
        Ok(checked)
    }

    fn assert(&mut self, scope: &mut Scope, hint: &Predicate) -> Check<()> {
        self.step()?;
        if self.logical_views {
            self.expose_guards(scope)?;
        }
        if let Predicate::And(left, right) = hint {
            self.assert(scope, left)?;
            return self.assert(scope, right);
        }
        let proven = if let Predicate::Quantified(claim) = hint
            && let QuantifiedAction::UsingLemma {
                theorem,
                requirements,
                guarantee,
            } = &claim.action
        {
            // Source elaboration resolves only an earlier lemma of this
            // contract. Every theorem in the interface inventory replays.
            if self.source.lemma.proof.lemma_binding != Some(theorem.binding) {
                return Err(OUTSIDE.into());
            }
            for premise in requirements {
                let premise = self.source.formula(premise, scope)?;
                let premise = self.known_argument_width(scope, &premise);
                if self.logical_views {
                    self.require_guarded(scope, &premise)?;
                } else {
                    self.require(scope, &premise)?;
                }
            }
            let guarantee = self.source.formula(guarantee, scope)?;
            self.known_argument_width(scope, &guarantee)
        } else if let Predicate::SequencePrefix(spec) = hint
            && let Some(witness) = &spec.witness
        {
            let formula = self.source.prefix(spec, scope)?;
            self.instantiate(scope, formula, [witness])?
        } else if let Predicate::Quantified(claim) = hint
            && !matches!(claim.action, QuantifiedAction::Claim)
        {
            let formula = self
                .source
                .quantified(&claim.formula, scope, 0)
                .map_err(|err| format!("formula capture: {err}"))?;
            self.quantifier(scope, formula, &claim.action)
                .map_err(|err| format!("scoped action: {err}"))?
        } else {
            let formula = self.source.formula(hint, scope)?;
            if self.logical_views {
                self.require_guarded(scope, &formula)?;
            } else if self.forward_body {
                self.require_forward(scope, &formula)?;
            } else {
                self.require(scope, &formula)?;
            }
            formula
        };
        scope.remember(proven);
        Ok(())
    }

    fn known_argument_width(&self, scope: &Scope, formula: &Formula) -> Formula {
        formula.map(0, &|value, _| {
            let Value::Narrow(value, width) = value else {
                return None;
            };
            let Value::Arbitrary(_) = value.as_ref() else {
                return None;
            };
            let narrowed = scope.formulas.iter().any(|fact| {
                let Formula::Compare(Comparison::Less, point, extent) = fact else {
                    return false;
                };
                point == value.as_ref() && self.binder_extent_fits(extent, *width)
            });
            narrowed.then(|| value.as_ref().clone())
        })
    }

    fn binder_extent_fits(&self, extent: &Value, width: u8) -> bool {
        let core = |extent: &Value| match extent {
            Value::Integer(value) => *value >= 0 && *value < 1_i128 << width,
            Value::Argument(slot) => self
                .source
                .argument(*slot)
                .ok()
                .and_then(|ty| unsigned(ty).ok())
                .is_some_and(|bits| bits <= width),
            Value::Length(view) if matches!(view.as_ref(), View::Argument(_)) => width == 64,
            Value::Read(_, _, _, bits) => *bits <= width,
            _ => false,
        };
        match extent {
            Value::Add(a, b) if b.as_ref() == &Value::Integer(1) => core(a),
            Value::Add(a, b) if a.as_ref() == &Value::Integer(1) => core(b),
            _ => core(extent),
        }
    }

    fn instantiate<'a>(
        &mut self,
        scope: &Scope,
        formula: Formula,
        witnesses: impl IntoIterator<Item = &'a Term>,
    ) -> Check<Formula> {
        if self.forward_body {
            self.require_forward(scope, &formula)?;
        } else {
            self.require(scope, &formula)?;
        }
        let mut result = formula;
        for witness in witnesses {
            let Formula::Bounded {
                existential: false,
                extent,
                body,
            } = &result
            else {
                return Err(OUTSIDE.into());
            };
            let witness = self.source.value(witness, scope)?;
            self.interval(scope, &witness, extent)?;
            result = body.open(&witness);
        }
        Ok(result)
    }

    fn quantifier(
        &mut self,
        scope: &Scope,
        formula: Formula,
        action: &QuantifiedAction,
    ) -> Check<Formula> {
        let Formula::Bounded {
            existential,
            extent,
            body,
        } = &formula
        else {
            return Err(OUTSIDE.into());
        };
        match action {
            QuantifiedAction::Instantiate(witnesses) => self.instantiate(scope, formula, witnesses),
            QuantifiedAction::Witness(witness) if *existential => {
                let point = self.source.value(witness, scope)?;
                self.interval(scope, &point, extent)?;
                let body = body.open(&point);
                if self.logical_views {
                    self.require_guarded(scope, &body)?;
                } else {
                    self.require(scope, &body)?;
                }
                Ok(formula)
            }
            QuantifiedAction::Generalize { slot, hints } if !existential => {
                let (mut under, point) = self.open(scope, *slot, extent)?;
                let empty = compare(Comparison::Equal, extent.clone(), Value::Integer(0));
                if matches!(self.source.records, Records::Provider(_)) && scope.knows(&empty) {
                    self.contradiction(under)?;
                } else {
                    self.hints(&mut under, hints, &body.open(&point))
                        .map_err(|err| format!("generalize hints: {err}"))?;
                }
                Ok(formula)
            }
            QuantifiedAction::OpenExists {
                slot,
                conclusion,
                hints,
            } if *existential => {
                self.require(scope, &formula)?;
                let conclusion = self.source.formula(conclusion, scope)?;
                let (mut under, point) = self.open(scope, *slot, extent)?;
                under.remember(body.open(&point));
                self.hints(&mut under, hints, &conclusion)?;
                Ok(conclusion)
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn open(&mut self, scope: &Scope, slot: usize, extent: &Value) -> Check<(Scope, Value)> {
        let extent = self.defined_scalar(scope, extent.clone())?;
        self.require(
            scope,
            &compare(Comparison::LessEqual, Value::Integer(0), extent.clone()),
        )?;
        let point = Value::Arbitrary(self.next);
        self.next += 1;
        let mut under = scope.clone();
        if under.locals.insert(slot, point.clone()).is_some() {
            return Err("duplicate scoped proof index".into());
        }
        under.remember(compare(Comparison::Less, point.clone(), extent));
        Ok((under, point))
    }
}

pub(super) fn obligations(
    lemma: &Function,
    types: &Types<'_>,
    models: &[Function],
) -> Check<Vec<Judgment>> {
    if lemma.representation_scope.is_some() {
        return Err(OUTSIDE.into());
    }
    check_obligations(lemma, Records::Declarations(types), models)
}

pub(crate) fn provider_lemma_obligations(
    lemma: &Function,
    program: &crate::ir::Program,
) -> Check<Vec<Judgment>> {
    if lemma.representation_scope.is_none()
        || lemma.representation_scope != lemma.proof.lemma_binding
        || lemma.locals[..lemma.parameters]
            .iter()
            .any(|ty| ty.borrow_mutability() == Some(true))
    {
        return Err(OUTSIDE.into());
    }
    check_obligations(lemma, Records::Provider(program), &program.proof_lemmas)
}

fn check_obligations(
    lemma: &Function,
    records: Records<'_, '_>,
    models: &[Function],
) -> Check<Vec<Judgment>> {
    if lemma.result != Ty::Unit
        || lemma.proof.lemma_binding.is_none()
        || !lemma.proof.no_trap
        || lemma.host_io
        || !lemma.proof.writes.is_empty()
        || !lemma.mutable_locals.is_empty()
        || !lemma.calls.is_empty()
    {
        return Err(OUTSIDE.into());
    }
    let forward_body = lemma.proof.lemma_rank.is_some();
    let branch_requirements = !matches!(lemma.proof.lemma_rank, None | Some(Term::Constant(0)));
    crate::proof_budget::function_depth(&lemma.body)?;
    let mut checker = Checker {
        source: Source {
            lemma,
            records,
            view_arguments: None,
            ranked_imports: None,
            models,
        },
        next: 0,
        remaining: STEPS,
        forward_body,
        branch_requirements,
        logical_views: false,
        symbols: BTreeMap::new(),
        roots: BTreeMap::new(),
    };
    let mut scope = Scope::default();
    for requirement in &lemma.proof.requires {
        checker
            .source
            .remember_requirement(requirement, &mut scope)?;
    }
    let (result, guarantee) = lemma.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    if *result != lemma.parameters {
        return Err(OUTSIDE.into());
    }
    let conclusion = checker.source.formula(guarantee, &scope)?;
    if matches!(
        &conclusion,
        Formula::Compare(Comparison::Equal, Value::Model(_) | Value::Word(..), _)
            | Formula::Compare(Comparison::Equal, _, Value::Model(_) | Value::Word(..))
    ) {
        return Err(OUTSIDE.into());
    }
    checker.logical_views = matches!(records, Records::Provider(_))
        || scope
            .formulas
            .iter()
            .chain([&conclusion])
            .any(guards::needs_guarded_proof);
    if conclusion.observes_lex_rank() || conclusion.conditional_observation() {
        checker.forward_body = true;
    }
    if !checker.forward_body
        && !checker.logical_views
        && matches!(conclusion, Formula::Compare(..))
        && scope
            .formulas
            .iter()
            .any(|formula| matches!(formula, Formula::If(..) | Formula::Or(..)))
    {
        checker.forward_body = true;
        checker.branch_requirements = true;
    }
    if let Some(rank) = &lemma.proof.lemma_rank {
        let scope = checker.expose(&scope)?;
        let rank = checker.source.value(rank, &scope)?;
        let rank = checker.defined_scalar(&scope, rank)?;
        let goal = checker.linear(&rank)?;
        checker.affine(&scope, goal)?;
    }
    if checker.forward_body {
        if !body::validate(&lemma.body, lemma.parameters) {
            return Err(OUTSIDE.into());
        }
        for exit in checker.control_block(&lemma.body, scope)? {
            let formula = checker.source.formula(guarantee, &exit)?;
            checker.require_forward(&exit, &formula)?;
        }
    } else {
        if lemma.body.tail.is_some() {
            return Err(OUTSIDE.into());
        }
        for step in &lemma.body.statements {
            let Stmt::Assert(assertion) = step else {
                return Err(OUTSIDE.into());
            };
            checker.assert(&mut scope, assertion)?;
        }
        let formula = checker.source.formula(guarantee, &scope)?;
        if checker.logical_views {
            checker.require_guarded(&scope, &formula)?;
        } else {
            checker.require(&scope, &formula)?;
        }
    }
    Ok(checker.roots.into_values().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        elaborate::{Functions, LocalFunctions, proof_models},
        parser::parse_source,
    };
    use truss::digest::Digest;

    const BYTE_MAP: &str = include_str!("../../library/collections/byte-map/byte_map.truss");

    #[test]
    fn scope_rewrites_follow_checked_facts_without_crossing_branches() {
        let equal = |left, right| compare(Comparison::Equal, left, right);
        let value = Value::Arbitrary(1);
        let narrowed = Value::Narrow(Box::new(value.clone()), 8);
        let mut scope = Scope::default();
        scope.remember(equal(narrowed.clone(), Value::Integer(7)));

        let goal = equal(value.clone(), Value::Integer(7));
        assert!(!scope.knows(&goal));
        let mut branch = scope.clone();
        branch.remember_width(value.clone(), 8);
        assert!(branch.knows(&goal));
        assert!(!scope.knows(&goal));

        let alias = equal(value, Value::Argument(0));
        branch.remember(alias);
        let entry_goal = equal(Value::Argument(0), Value::Integer(7));
        assert!(branch.knows(&entry_goal));
        branch.remove_formula(1);
        assert!(!branch.knows(&entry_goal));
        assert!(branch.knows(&goal));

        let point = Value::Argument(0);
        let stored = Value::Integer(17);
        let overlay = View::Written(0, Box::new(point.clone()), Box::new(stored.clone()));
        let read = Value::Read(Box::new(overlay), Box::new(point.clone()), None, 64);
        scope.remember(equal(read, stored.clone()));
        let stored_goal = equal(stored.clone(), stored.clone());
        assert!(!scope.knows(&stored_goal));
        scope.set_word_write(Some((point, stored)));
        assert!(scope.knows(&stored_goal));
        scope.set_word_write(None);
        assert!(!scope.knows(&stored_goal));
    }

    fn check(input: &str) -> Check<Vec<Judgment>> {
        let source = parse_source(input)?;
        let mut types = Types::for_contract_declarations(&source).map_err(String::from)?;
        types.set_scope(Some(0));
        types.set_interface(true);
        let [contract] = source.contracts.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let models = [proof_models::collect(contract, None, &mut types).map_err(String::from)?];
        let lemmas = super::super::check_standalone_models(
            &mut types,
            &models,
            &mut Functions::default(),
            &LocalFunctions::new(),
            &super::super::DeclarationLinks::default(),
        )
        .map_err(String::from)?;
        let [lemma] = lemmas.as_slice() else {
            return Err(OUTSIDE.into());
        };
        obligations(lemma, &types, &[])
    }

    fn prove(input: &str) -> Check<Vec<[u8; 32]>> {
        check(input)?
            .into_iter()
            .map(|root| {
                root.replay(&root.prove()?)?;
                Ok(root.key)
            })
            .collect()
    }

    #[test]
    fn reconstructs_the_unchanged_rejection_prefix_lemma() {
        let roots = prove(BYTE_MAP).unwrap();
        assert_eq!(roots.len(), 1);
        assert_eq!(
            Digest::from_bytes(roots[0]).to_string(),
            "07c29b716f9bb99ffd441069a0301c31c3fa9a1c1bd9b19c2f3123d1dbad3c7c",
        );
        for (old, new) in [
            (
                "requires row_rejected(rows, arena, key, used)",
                "requires used < rows.len",
            ),
            ("else { row == used })", "else { row == 0 })"),
            (
                "instantiate(prior, used, row_rejected(rows, arena, key, prior), row)",
                "instantiate(prior, used, row_rejected(rows, arena, key, prior), used)",
            ),
        ] {
            let changed = BYTE_MAP.replace(old, new);
            assert_ne!(changed, BYTE_MAP);
            assert!(prove(&changed).is_err(), "accepted changed lemma: {old}");
        }
    }

    #[test]
    fn transports_an_existential_with_distinct_nested_binders() {
        let source = "contract Prefix {
            model lemma widen(seen: UInt64, limit: UInt64, extension: UInt64) {
                requires extension > 0
                requires exists(i, seen, forall(j, i + 1, j < limit))
                ensures exists(k, seen + extension, forall(j, k + 1, j < limit))
                proof {
                    assert eliminate(i, seen, forall(j, i + 1, j < limit),
                        exists(k, seen + extension, forall(j, k + 1, j < limit)),
                        witness(at, seen + extension, forall(j, at + 1, j < limit), i))
                }
            }
            function ready() -> Bool
        }";
        let roots = prove(source).unwrap();
        assert_eq!(roots.len(), 1);
        assert_eq!(
            Digest::from_bytes(roots[0]).to_string(),
            "a4c31d81c31197a567c6900de60a66311bafe731b4985c2898af3b93a50c59d9",
        );
        let wrong_witness = source.replace("at + 1, j < limit), i)", "at + 1, j < limit), seen)");
        assert_ne!(wrong_witness, source);
        assert!(prove(&wrong_witness).is_err());
        let renamed = source
            .replace("forall(j,", "forall(fresh,")
            .replace("j < limit", "fresh < limit");
        assert_eq!(roots, prove(&renamed).unwrap());
    }
}

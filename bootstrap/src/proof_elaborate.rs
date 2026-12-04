// Copyright Bret Taylor

use super::{Builder, Check, Local, Scope, lookup, proof_models};
use crate::{
    caller_derivation::ModelDeclaration,
    ir::{self, Element, Stmt, Ty},
    proof::{
        ByteParts, ByteWindow, CallSum, Comparison, LemmaReference, MapSpec, PairSpec, PairSumSpec,
        Predicate, PrefixProjection, ProofSequence, ProofStorage, QuantifiedAction, QuantifiedBody,
        QuantifiedClaim, QuantifiedTerm, Term,
    },
    syntax::{Block, Expr, ModelLemmaProof, Op, Pattern},
};
use proof_models::{Model, ModelBody};

#[path = "proof_byte_sequence.rs"]
mod byte_sequence;
#[path = "proof_elaborate_quantified.rs"]
mod quantified;
#[path = "proof_quantifiers.rs"]
mod quantifiers;
pub(crate) use quantifiers::index_bounds;
#[path = "proof_elaborate_ranked.rs"]
mod ranked;

const MAX_PROOF_CONDITIONALS: usize = 128;

struct LemmaApplication<'model> {
    theorem: LemmaReference,
    requirements: Vec<Predicate>,
    guarantee: Predicate,
    recursive_rank: Option<Box<Term>>,
    usage: PredicateContext<'model>,
}

#[derive(Clone, Copy)]
pub(super) enum ProofClause {
    Requirement,
    Guarantee,
    Invariant,
    Assertion,
}

#[derive(Clone, Copy)]
enum ProofProjection {
    Integer,
    Equality,
    CopyValue,
}

struct PredicateContext<'model> {
    conditionals: usize,
    allow_frames: bool,
    allow_result_match: bool,
    allow_instantiation: bool,
    allow_captured_bytes: bool,
    uses_storage_contents: bool,
    uses_stored_elements: bool,
    uses_mapped_elements: bool,
    uses_indexed_reads: bool,
    model_expansions: usize,
    active_models: Vec<(usize, &'model str)>,
    quantified_slots: usize,
}

impl PredicateContext<'_> {
    fn new(clause: ProofClause) -> Self {
        Self {
            conditionals: MAX_PROOF_CONDITIONALS,
            allow_frames: matches!(clause, ProofClause::Guarantee | ProofClause::Assertion),
            allow_result_match: matches!(clause, ProofClause::Guarantee),
            allow_instantiation: matches!(clause, ProofClause::Assertion),
            allow_captured_bytes: true,
            uses_storage_contents: false,
            uses_stored_elements: false,
            uses_mapped_elements: false,
            uses_indexed_reads: false,
            model_expansions: proof_models::MAX_MODEL_EXPANSIONS,
            active_models: Vec::new(),
            quantified_slots: 0,
        }
    }

    fn include_usage(&mut self, other: &Self) {
        self.uses_storage_contents |= other.uses_storage_contents;
        self.uses_stored_elements |= other.uses_stored_elements;
        self.uses_mapped_elements |= other.uses_mapped_elements;
        self.uses_indexed_reads |= other.uses_indexed_reads;
    }
}

fn proof_branch(block: &Block) -> Check<&Expr> {
    if !block.statements.is_empty() {
        return Err("proof conditional branches must contain only a predicate".into());
    }
    block
        .tail
        .as_deref()
        .ok_or_else(|| "proof conditional branches must contain a predicate".into())
}

impl<'a> Builder<'a, '_> {
    pub(super) fn proof_term(&self, source: &'a Expr, scope: &Scope<'a>) -> Check<Term> {
        let term = self.proof_ordering_term(source, scope)?;
        if term.is_lex_rank() {
            return Err("this proof term requires an integer rather than a lexical rank".into());
        }
        Ok(term)
    }

    pub(super) fn proof_ordering_term(&self, source: &'a Expr, scope: &Scope<'a>) -> Check<Term> {
        crate::proof_budget::source_depth(source)?;
        self.proof_term_inner(
            source,
            scope,
            &mut PredicateContext::new(ProofClause::Assertion),
        )
    }

    fn proof_term_inner(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Term> {
        let term = match source {
            Expr::Name(name) if scope.logical_integers.contains_key(name.as_str()) => {
                return Err("computed model argument requires a compositional proof term".into());
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["block_quotient"] => {
                let [sequence, Expr::Number(divisor)] = args.as_slice() else {
                    return Err(
                        "block_quotient needs an erased sequence and a positive divisor".into(),
                    );
                };
                if *divisor == 0 {
                    return Err("block_quotient requires a positive divisor".into());
                }
                let slot = match sequence {
                    Expr::Name(name) => *scope
                        .erased_parameters
                        .get(name.as_str())
                        .ok_or("block_quotient requires an erased sequence")?,
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } if type_arguments.is_empty() && path == &["captured_bytes"] => {
                        let [slot] = args.as_slice() else {
                            return Err("captured_bytes requires one slot".into());
                        };
                        self.capture_slot(slot)?
                    }
                    _ => return Err("block_quotient requires an erased sequence".into()),
                };
                Term::CaptureQuotient {
                    slot,
                    divisor: *divisor,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["captured_length"] => {
                let [slot] = args.as_slice() else {
                    return Err("captured_length requires a slot".into());
                };
                Term::CaptureLength(self.capture_slot(slot)?)
            }
            Expr::Length(sequence) if matches!(sequence.as_ref(), Expr::Name(name) if scope.erased_parameters.contains_key(name.as_str())) =>
            {
                let Expr::Name(name) = sequence.as_ref() else {
                    unreachable!()
                };
                Term::CaptureLength(scope.erased_parameters[name.as_str()])
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["storage_element_bytes"] => {
                let [owner] = args.as_slice() else {
                    return Err("storage_element_bytes requires a typed storage place".into());
                };
                let (_, field) = self.record_place(owner, scope)?;
                let Ty::Storage { element } = field.ty else {
                    return Err("storage_element_bytes requires typed storage".into());
                };
                Term::Constant(element.bytes().ok_or("invalid storage element width")? as i128)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["file_extent"] => {
                let [file] = args.as_slice() else {
                    return Err("file_extent needs a file".into());
                };
                Term::FileExtent(self.stable_handle(file, scope)?.id)
            }
            Expr::Number(value) => Term::Constant(i128::from(*value)),
            Expr::Negate(value) => {
                let value = self.proof_term_inner(value, scope, context)?;
                if value.is_lex_rank() {
                    return Err("affine arithmetic requires integer operands".into());
                }
                Term::Subtract(Box::new(Term::Constant(0)), Box::new(value))
            }
            Expr::Name(name) => {
                if scope.proof_model.is_none()
                    && !scope.contains_key(name.as_str())
                    && let Some(value) = self.types.constant(name)
                {
                    return value
                        .ty
                        .decode_integer(value.bits)
                        .map(Term::Constant)
                        .ok_or_else(|| format!("{name} is not an integer proof value").into());
                }
                let local = lookup(scope, name)?;
                if !self.types.admits_integer_proof_term(local.ty) {
                    return Err(format!("{name} is not an integer proof value").into());
                }
                match local.proof_offset {
                    Some(offset) => Term::Field {
                        local: local.id,
                        offset,
                        ty: local.ty,
                    },
                    None => Term::Local(local.id),
                }
            }
            Expr::Length(sequence) => {
                if let Expr::Name(name) = sequence.as_ref() {
                    let local = lookup(scope, name)?;
                    if matches!(local.ty, Ty::ByteRegion | Ty::Storage { .. })
                        && let Some(offset) = local.proof_offset
                    {
                        return Ok(local.observe(Term::Field {
                            local: local.id,
                            offset: offset + 1,
                            ty: Ty::Unsigned(64),
                        }));
                    }
                    if local.proof_offset.is_none()
                        && (local.ty.sequence_element().is_some()
                            || matches!(local.ty, Ty::ByteRegion | Ty::Storage { .. }))
                    {
                        return Ok(Term::Length(local.id));
                    }
                } else if let Ok((local, field)) = self.record_place(sequence, scope) {
                    if let Ty::Array { len, .. } = field.ty {
                        return Ok(Term::Constant(len as i128));
                    }
                    if matches!(field.ty, Ty::ByteRegion | Ty::Storage { .. }) {
                        return Ok(local.observe(Term::Field {
                            local: local.id,
                            offset: field.offset + 1,
                            ty: Ty::Unsigned(64),
                        }));
                    }
                }
                self.proof_integer_field(source, scope, context)?
            }
            Expr::Index(base, index) => {
                let (local, storage_offset, element, entry) = match base.as_ref() {
                    Expr::Name(name) => {
                        let local = lookup(scope, name)?;
                        let element = match local.ty {
                            Ty::Storage { element } => Some(element),
                            _ if local.proof_offset.is_none() => local.ty.sequence_element(),
                            _ => None,
                        };
                        (local.id, local.proof_offset, element, local.proof_entry)
                    }
                    field @ Expr::Field(..) => {
                        let (place, element) =
                            self.proof_storage("proof indexing", field, scope)?;
                        (place.local, place.offset, Some(element), place.old)
                    }
                    _ => return Err("proof indexing requires a named sequence".into()),
                };
                let element = element
                    .filter(|element| element.ty().integer_bits().is_some())
                    .ok_or("integer proof indexing requires a sequence of integers")?;
                let index = Box::new(self.proof_term_inner(index, scope, context)?);
                if index.is_lex_rank() {
                    return Err("a sequence index must be an integer".into());
                }
                if entry {
                    return Ok(Term::EntryIndex {
                        local,
                        storage: storage_offset.map(|offset| (offset, element)),
                        index,
                        projection: PrefixProjection::Integer(element.ty()),
                    });
                }
                match storage_offset {
                    Some(storage_offset) => Term::StorageIndex {
                        local,
                        storage_offset,
                        index,
                        element,
                    },
                    None => Term::Index {
                        local,
                        index,
                        ty: element.ty(),
                    },
                }
            }
            Expr::Field(base, field)
                if field == "capacity"
                    && let Ok((local, stored)) = self.record_place(base, scope)
                    && matches!(stored.ty, Ty::Storage { .. }) =>
            {
                if matches!(base.as_ref(), Expr::Name(_)) && local.proof_offset.is_none() {
                    Term::StorageCapacity(local.id)
                } else {
                    local.observe(Term::Field {
                        local: local.id,
                        offset: stored.offset + 2,
                        ty: Ty::Unsigned(64),
                    })
                }
            }
            Expr::Field(..) => self.proof_integer_field(source, scope, context)?,
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["old"] => {
                if scope.proof_model.is_some() {
                    return Err("old belongs at the use site of a model predicate".into());
                }
                let [value] = args.as_slice() else {
                    return Err("old requires one proof value".into());
                };
                Term::Old(Box::new(self.proof_term_inner(
                    value,
                    &scope.entry_snapshot(),
                    context,
                )?))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if matches!(name.as_str(),
                    "calls" | "sum_returns" | "sum_captured_lengths")) =>
            {
                let sum = match path[0].as_str() {
                    "sum_returns" => Some(CallSum::Returns),
                    "sum_captured_lengths" => Some(CallSum::CapturedLengths),
                    _ => None,
                };
                let target_error = || format!("{} requires a named local operation", path[0]);
                let [Expr::Name(name)] = args.as_slice() else {
                    return Err(target_error().into());
                };
                let Some(target) = self
                    .ordinary
                    .get(name.as_str())
                    .copied()
                    .and_then(super::Callable::concrete)
                else {
                    return Err(target_error().into());
                };
                let definition = &self.registry.definitions[target];
                if sum == Some(CallSum::Returns)
                    && !matches!(definition.signature.result, Ty::Unsigned(_))
                {
                    return Err("sum_returns requires an unsigned scalar return".into());
                }
                if sum == Some(CallSum::CapturedLengths)
                    && (definition.source_verified
                        || !matches!(&definition.interface.ensures,
                            Some(Expr::Call { path, type_arguments, .. })
                            if path == &["erased_byte_result"] && type_arguments.is_empty()))
                {
                    return Err("sum_captured_lengths requires a checked erased byte result".into());
                }
                let prior = self.counted_callee.get();
                if scope.proof_model.is_some()
                    || Some(target) == self.entry
                    || prior.is_some_and(|op| op.target != target)
                {
                    return Err("call accounting tracks one operation per function".into());
                }
                let prior_sum = prior.and_then(|operation| operation.sum);
                if prior_sum.is_some() && sum.is_some() && prior_sum != sum {
                    return Err("call accounting tracks one sum per function".into());
                }
                self.counted_callee.set(Some(crate::proof::CallAggregate {
                    target,
                    count_calls: sum.is_none() || prior.is_some_and(|op| op.count_calls),
                    sum: sum.or(prior_sum),
                }));
                match sum {
                    None => Term::CallCount,
                    Some(CallSum::Returns) => Term::CallReturnSum,
                    Some(CallSum::CapturedLengths) => Term::CallCaptureSum,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["to_natural"] => {
                let [value] = args.as_slice() else {
                    return Err("to_natural requires one argument".into());
                };
                let value = self.proof_term_inner(value, scope, context)?;
                if value.is_lex_rank() {
                    return Err("a lexical rank cannot be converted to a natural number".into());
                }
                return Ok(value);
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["lex_rank"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [keys, at, bytes] = args.as_slice() else {
                    return Err("lex_rank requires descriptors, a row, and a byte arena".into());
                };
                let at = self.proof_term_inner(at, scope, context)?;
                if at.is_lex_rank() {
                    return Err("a lexical rank cannot select a byte descriptor".into());
                }
                Term::LexRank {
                    view: self.lex_rank_view(keys, bytes, scope)?,
                    index: Box::new(at),
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() => {
                return self.elaborate_model_term(path, args, scope, context);
            }
            Expr::Binary(op, left, right, ..) => {
                let construct: fn(Box<Term>, Box<Term>) -> Term = match op {
                    Op::Add => Term::Add,
                    Op::Subtract => Term::Subtract,
                    Op::Multiply => Term::Multiply,
                    _ => return Err("proof terms use affine integer arithmetic".into()),
                };
                let left = Box::new(self.proof_term_inner(left, scope, context)?);
                let right = Box::new(self.proof_term_inner(right, scope, context)?);
                if left.is_lex_rank() || right.is_lex_rank() {
                    return Err("affine arithmetic requires integer operands".into());
                }
                construct(left, right)
            }
            _ => return Err("unsupported proof term".into()),
        };
        Ok(term)
    }

    fn lex_rank_view(
        &self,
        keys: &'a Expr,
        bytes: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<crate::proof::LexRankSpec> {
        let (Expr::Name(keys), Expr::Name(bytes)) = (keys, bytes) else {
            return Err("lex_rank requires named descriptor and arena views".into());
        };
        let keys = lookup(scope, keys)?;
        let bytes = lookup(scope, bytes)?;
        let keys_element = match keys.ty {
            Ty::Storage { element } => Some(element),
            sequence => sequence.sequence_element(),
        };
        let Some(Element::Record { id, words }) = keys_element else {
            return Err("lex_rank requires a sequence of copyable byte descriptors".into());
        };
        if keys.proof_offset.is_some()
            || bytes.proof_offset.is_some()
            || !matches!(
                bytes.ty,
                Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable: false,
                } | Ty::Storage {
                    element: Element::Unsigned(8)
                }
            )
        {
            return Err("lex_rank requires a named byte owner or read-only byte slice".into());
        }
        let record = Ty::Aggregate { id, words };
        let mut fields = [0; 3];
        for (slot, name) in fields.iter_mut().zip(["offset", "length", "index"]) {
            let field = self.field(record, name)?;
            if field.ty != Ty::Unsigned(64) || field.offset >= 8 {
                return Err(
                    "lex_rank requires UInt64 fields in the first eight descriptor words".into(),
                );
            }
            *slot = field.offset;
        }
        Ok(crate::proof::LexRankSpec {
            keys: keys.id,
            bytes: bytes.id,
            record,
            fields,
        })
    }

    fn proof_integer_field(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Term> {
        self.proof_projected_field(source, scope, context, ProofProjection::Integer)
            .map(|(term, _)| term)
    }

    fn proof_projected_field(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
        projection: ProofProjection,
    ) -> Check<(Term, Ty)> {
        let mut base = source;
        let mut fields = Vec::new();
        loop {
            match base {
                Expr::Field(parent, name) => {
                    fields.push(name.as_str());
                    base = parent;
                }
                Expr::Length(parent) => {
                    fields.push("len");
                    base = parent;
                }
                _ => break,
            }
        }
        if let Expr::Index(sequence, index) = base {
            let (local, storage_offset, element) = match sequence.as_ref() {
                Expr::Name(name) => {
                    let local = lookup(scope, name)?;
                    let element = match local.ty {
                        Ty::Storage { element } => Some(element),
                        _ if local.proof_offset.is_none() => local.ty.sequence_element(),
                        _ => None,
                    };
                    (local, local.proof_offset, element)
                }
                Expr::Field(..) => {
                    let (local, field) = self.record_place(sequence, scope)?;
                    let element = match field.ty {
                        Ty::Storage { element } => Some(element),
                        _ => None,
                    };
                    (local, Some(field.offset), element)
                }
                _ => return Err("proof record indexing requires a named sequence".into()),
            };
            let Some(element @ Element::Record { .. }) = element else {
                return Err("proof record indexing requires a sequence of copyable records".into());
            };
            let record = element.ty();
            let mut ty = record;
            let mut offset = 0;
            for name in fields.into_iter().rev() {
                let field = self.field(ty, name)?;
                ty = field.ty;
                offset += field.offset;
            }
            let scalar = self.proof_field_scalar(ty, projection)?;
            let index = self.proof_term_inner(index, scope, context)?;
            if index.is_lex_rank() {
                return Err("a sequence index must be an integer".into());
            }
            if local.proof_entry {
                return Ok((
                    Term::EntryIndex {
                        local: local.id,
                        storage: storage_offset.map(|field| (field, element)),
                        index: Box::new(index),
                        projection: PrefixProjection::Record {
                            record,
                            offset,
                            ty: scalar,
                        },
                    },
                    ty,
                ));
            }
            return Ok((
                Term::RecordIndex {
                    local: local.id,
                    storage_offset,
                    index: Box::new(index),
                    record,
                    offset,
                    ty: scalar,
                },
                ty,
            ));
        }
        let (local, field) = self.record_place(source, scope)?;
        let scalar = self.proof_field_scalar(field.ty, projection)?;
        Ok((
            local.observe(Term::Field {
                local: local.id,
                offset: field.offset,
                ty: scalar,
            }),
            field.ty,
        ))
    }

    fn proof_field_scalar(&self, ty: Ty, projection: ProofProjection) -> Check<Ty> {
        match projection {
            ProofProjection::Integer if ty.integer_bits().is_some() => Ok(ty),
            ProofProjection::Equality if ty == Ty::Bool => Ok(ty),
            ProofProjection::Equality if self.proof_enum_type(ty) => Ok(Ty::Unsigned(64)),
            ProofProjection::CopyValue => Ok(ty),
            _ => Err("proof field is not an integer or an admitted equality operand".into()),
        }
    }

    fn proof_copy_operand(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<(Term, Ty)> {
        if let Expr::Name(name) = source {
            let local = lookup(scope, name)?;
            if local.proof_offset.is_none() && !matches!(local.ty, Ty::Aggregate { .. }) {
                return Ok((local.observe(Term::Local(local.id)), local.ty));
            }
        }
        match source {
            Expr::Name(_) | Expr::Field(..) => {
                self.proof_projected_field(source, scope, context, ProofProjection::CopyValue)
            }
            _ => Err("expected a copyable value place".into()),
        }
    }

    fn proof_copy_lanes(&self, ty: Ty, offset: usize, lanes: &mut Vec<(usize, Ty)>) -> Check<()> {
        if ty == Ty::Bool || ty.integer_bits().is_some() || self.proof_enum_type(ty) {
            lanes.push((offset, ty));
            return Ok(());
        }
        for field in self.types.record(ty)?.values() {
            self.proof_copy_lanes(field.ty, offset + field.offset, lanes)?;
        }
        Ok(())
    }

    fn proof_copy_lane(term: &Term, lane: usize, scalar: Ty) -> Check<Term> {
        Ok(match term {
            Term::Local(_) if lane == 0 => term.clone(),
            Term::Field { local, offset, .. } => Term::Field {
                local: *local,
                offset: offset + lane,
                ty: scalar,
            },
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ..
            } => Term::RecordIndex {
                local: *local,
                storage_offset: *storage_offset,
                index: index.clone(),
                record: *record,
                offset: offset + lane,
                ty: scalar,
            },
            Term::EntryIndex {
                local,
                storage,
                index,
                projection: PrefixProjection::Record { record, offset, .. },
            } => Term::EntryIndex {
                local: *local,
                storage: *storage,
                index: index.clone(),
                projection: PrefixProjection::Record {
                    record: *record,
                    offset: offset + lane,
                    ty: scalar,
                },
            },
            Term::Old(inner) => Term::Old(Box::new(Self::proof_copy_lane(inner, lane, scalar)?)),
            _ => return Err("unsupported proof value projection".into()),
        })
    }

    fn proof_indexed_copy_equality(
        &self,
        left: &'a Expr,
        right: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Option<Predicate>> {
        let (Ok((left, left_ty)), Ok((right, right_ty))) = (
            self.proof_copy_operand(left, scope, context),
            self.proof_copy_operand(right, scope, context),
        ) else {
            return Ok(None);
        };
        if left.contains_index() || !right.contains_index() {
            return Ok(None);
        }
        if left_ty != right_ty {
            return Err("copy equality requires the same type".into());
        }
        let mut lanes = Vec::new();
        self.proof_copy_lanes(left_ty, 0, &mut lanes)?;
        let mut equality = Predicate::Truth(true);
        for (lane, ty) in lanes {
            let scalar = if self.proof_enum_type(ty) {
                Ty::Unsigned(64)
            } else {
                ty
            };
            let point = Self::proof_equality_comparison(
                Comparison::Equal,
                Self::proof_copy_lane(&left, lane, scalar)?,
                Self::proof_copy_lane(&right, lane, scalar)?,
                ty,
            );
            equality = Predicate::And(Box::new(equality), Box::new(point));
        }
        context.uses_indexed_reads = true;
        Ok(Some(equality))
    }

    fn proof_enum_type(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { words: 1, .. }) && self.types.supports_equality(ty)
    }

    fn proof_typed_equality_operand(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
        expected: Option<Ty>,
    ) -> Check<(Term, Ty)> {
        match source {
            Expr::Bool(value) => Ok((Term::Constant(i128::from(*value)), Ty::Bool)),
            Expr::Name(name)
                if let Some(local) = scope.get(name.as_str())
                    && local.ty == Ty::Bool
                    && local.proof_offset.is_none() =>
            {
                Ok((local.observe(Term::Local(local.id)), Ty::Bool))
            }
            Expr::Name(name) if scope.get(name.as_str()).is_none() => {
                let ty = expected.ok_or("proof enum constant needs a typed operand")?;
                let tag = self
                    .types
                    .tags(ty)?
                    .iter()
                    .find(|tag| tag.name == name)
                    .ok_or("unknown proof enum constant")?;
                Ok((Term::Constant(i128::from(tag.index)), ty))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["old"] && type_arguments.is_empty() => {
                let [operand] = args.as_slice() else {
                    return Err("old requires one proof operand".into());
                };
                let (term, ty) =
                    self.proof_typed_equality_operand(operand, scope, context, expected)?;
                Ok((Term::Old(Box::new(term)), ty))
            }
            Expr::Name(_) | Expr::Field(..) => {
                self.proof_projected_field(source, scope, context, ProofProjection::Equality)
            }
            _ => Err("expected a boolean or enum proof operand".into()),
        }
    }

    fn proof_typed_equality(
        &self,
        left: &'a Expr,
        right: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Option<(Term, Term, Ty)>> {
        let (left, right, left_ty, right_ty) =
            if let Ok((left, ty)) = self.proof_typed_equality_operand(left, scope, context, None) {
                let right = self.proof_typed_equality_operand(right, scope, context, Some(ty));
                let (right, right_ty) = match right {
                    Err(_) if ty == Ty::Bool => return Ok(None),
                    other => other?,
                };
                (left, right, ty, right_ty)
            } else if let Ok((right, ty)) =
                self.proof_typed_equality_operand(right, scope, context, None)
            {
                let left = self.proof_typed_equality_operand(left, scope, context, Some(ty));
                let (left, left_ty) = match left {
                    Err(_) if ty == Ty::Bool => return Ok(None),
                    other => other?,
                };
                (left, right, left_ty, ty)
            } else {
                return Ok(None);
            };
        if left_ty != right_ty {
            return Err("typed proof equality requires operands of the same type".into());
        }
        Ok(Some((left, right, left_ty)))
    }

    fn proof_equality_comparison(
        comparison: Comparison,
        left: Term,
        right: Term,
        ty: Ty,
    ) -> Predicate {
        if ty == Ty::Bool {
            Predicate::EqualBool(
                Box::new(Predicate::BooleanTerm(Box::new(left))),
                Box::new(Predicate::BooleanTerm(Box::new(right))),
                comparison == Comparison::Equal,
            )
        } else {
            Predicate::Compare(comparison, left, right)
        }
    }

    pub(super) fn proof_predicate(
        &mut self,
        source: &'a Expr,
        scope: &Scope<'a>,
        clause: ProofClause,
    ) -> Check<Predicate> {
        let mut context = PredicateContext::new(clause);
        let predicate = self.proof_predicate_with_context(source, scope, clause, &mut context)?;
        self.track_proof_usage(&context);
        self.uses_record_reads |= predicate.contains_record_index();
        Ok(predicate)
    }

    fn track_proof_usage(&mut self, context: &PredicateContext<'a>) {
        self.tracks_storage_contents |= context.uses_storage_contents;
        self.uses_stored_elements |= context.uses_stored_elements;
        self.uses_mapped_elements |= context.uses_mapped_elements;
        self.uses_indexed_reads |= context.uses_indexed_reads;
    }

    fn proof_predicate_with_context(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        clause: ProofClause,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        crate::proof_budget::source_depth(source)?;
        let capture = if matches!(clause, ProofClause::Assertion) {
            self.parse_capture_bytes(source, scope, context)?
        } else {
            self.parse_capture_signature(source, scope, clause, context)?
        };
        let predicate = if let Some(capture) = capture {
            capture
        } else if matches!(clause, ProofClause::Assertion)
            && let Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } = source
            && path == &["byte_pattern_conflict"]
            && type_arguments.is_empty()
        {
            let [view, start, matched, bytes @ ..] = args.as_slice() else {
                return Err("byte_pattern_conflict requires an absent window, an offset, a match window, and literal bytes".into());
            };
            let target = self.parse_byte_pattern(view, bytes, scope, context)?;
            let contents = self.parse_byte_parts(matched, scope, context)?;
            if contents.last.is_some() {
                return Err("byte pattern conflict requires one contiguous match window".into());
            }
            Predicate::BytePatternAbsent(Box::new(crate::proof::BytePatternSpec {
                witness: Some(crate::proof::BytePatternWitness {
                    offset: self.proof_term(start, scope)?,
                    contents: contents.first,
                }),
                ..target
            }))
        } else {
            self.elaborate_proof_predicate(source, scope, context)?
        };
        if matches!(clause, ProofClause::Requirement) {
            predicate.check_requirement_placement()?;
        } else {
            predicate.check_range_placement(true)?;
        }
        Ok(predicate)
    }

    fn parse_byte_pattern(
        &self,
        view: &'a Expr,
        bytes: &'a [Expr],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<crate::proof::BytePatternSpec> {
        if bytes.is_empty() || bytes.len() > 8 {
            return Err("a byte pattern contains one to eight bytes".into());
        }
        let pattern = bytes
            .iter()
            .map(|byte| match byte {
                Expr::Number(value) => u8::try_from(*value)
                    .map_err(|_| String::from("pattern must contain literal bytes")),
                _ => Err("pattern must contain literal bytes".into()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let view = self.parse_byte_parts(view, scope, context)?;
        context.uses_indexed_reads = true;
        Ok(crate::proof::BytePatternSpec {
            view,
            pattern,
            witness: None,
        })
    }

    pub(super) fn elaborate_proof_models(&mut self) -> Check<Vec<ir::Function>> {
        let mut lemmas = Vec::new();
        let proof_models = self.proof_models;
        for (binding, models) in proof_models.iter().enumerate() {
            for (&name, model) in models {
                if let Some(steps) = self.caller_steps {
                    let kind = match model.body {
                        ModelBody::Predicate(_) => ModelDeclaration::Predicate,
                        ModelBody::Integer(_) | ModelBody::Ranked(_) => {
                            ModelDeclaration::IntegerFunction
                        }
                        ModelBody::Lemma(_) => ModelDeclaration::Lemma,
                    };
                    steps.begin_declaration(binding, name, kind);
                }
                let mut scope = Scope::model(binding);
                for (id, &(parameter, ty)) in model.params.iter().enumerate() {
                    scope.insert(
                        parameter,
                        Local {
                            id,
                            ty,
                            mutable: false,
                            proof_offset: None,
                            proof_entry: false,
                        },
                    );
                    if model.sequences.contains(parameter)
                        && let Ty::Slice { element, .. } = ty
                    {
                        scope.logical_sequences.insert(
                            parameter,
                            std::rc::Rc::new(crate::proof::QuantifiedSequence::View {
                                element,
                                place: crate::proof::QuantifiedPlace {
                                    local: id,
                                    field: None,
                                    element,
                                    old: false,
                                },
                            }),
                        );
                    }
                }
                match model.body {
                    ModelBody::Predicate(body) => {
                        if model.refinement.is_some() || model.opaque_declaration {
                            continue;
                        }
                        let mut context = PredicateContext::new(ProofClause::Requirement);
                        context.active_models.push((binding, name));
                        self.elaborate_proof_predicate(body, &scope, &mut context)
                            .and_then(|predicate| Ok(predicate.check_range_placement(true)?))
                            .map_err(|error| format!("model predicate {name}: {error}"))?;
                    }
                    ModelBody::Integer(body) => {
                        let mut context = PredicateContext::new(ProofClause::Requirement);
                        context.active_models.push((binding, name));
                        self.proof_term_inner(body, &scope, &mut context)
                            .map_err(|error| format!("model function {name}: {error}"))?;
                    }
                    ModelBody::Ranked(declaration) => lemmas.push(
                        self.elaborate_ranked_model(binding, name, model, declaration, &scope)
                            .map_err(|error| format!("ranked model function {name}: {error}"))?,
                    ),
                    ModelBody::Lemma(lemma) => {
                        let saved = self.representation_scope;
                        self.representation_scope = model.provider_assertions.map(|_| binding);
                        let verified = self.elaborate_lemma(name, model, lemma, &scope);
                        self.representation_scope = saved;
                        lemmas.push(
                            verified.map_err(|error| format!("model lemma {name}: {error}"))?,
                        );
                    }
                }
                if let Some(steps) = self.caller_steps {
                    steps.finish();
                }
            }
        }
        Ok(lemmas)
    }

    fn elaborate_lemma(
        &mut self,
        name: &'a str,
        model: &Model<'a>,
        lemma: &'a crate::syntax::ModelLemma,
        scope: &Scope<'a>,
    ) -> Check<ir::Function> {
        let mut proof = crate::proof::FunctionProof {
            no_trap: true,
            lemma_binding: scope.proof_model,
            ..Default::default()
        };
        let mut body_scope = scope.clone();
        body_scope.active_lemma = Some(name);
        body_scope.proof_refinement = self.representation_scope;
        let mut parse = |source: &'a Expr, clause| -> Check<Predicate> {
            let mut context = PredicateContext::new(clause);
            let scope = if matches!(clause, ProofClause::Assertion) {
                &body_scope
            } else {
                scope
            };
            let predicate = self.elaborate_proof_predicate(source, scope, &mut context)?;
            if matches!(clause, ProofClause::Requirement) {
                predicate.check_requirement_placement()?;
            } else {
                predicate.check_range_placement(true)?;
            }
            proof.uses_indexed_reads |= context.uses_indexed_reads;
            proof.tracks_storage_contents |= context.uses_storage_contents;
            proof.uses_stored_elements |= context.uses_stored_elements;
            proof.uses_record_reads |= predicate.contains_record_index();
            Ok(predicate)
        };
        let requirements = lemma
            .requires
            .iter()
            .map(|clause| parse(clause, ProofClause::Requirement))
            .collect::<Check<Vec<_>>>()?;
        let guarantee = parse(&lemma.ensures, ProofClause::Guarantee)?;
        let mut locals: Vec<_> = model.params.iter().map(|(_, ty)| *ty).collect();
        let parameters = locals.len();
        locals.push(Ty::Unit);
        let (body, mutable_locals) = match &lemma.proof {
            ModelLemmaProof::Provider | ModelLemmaProof::Assertions(_) => {
                let assertions = match &lemma.proof {
                    ModelLemmaProof::Assertions(values) => values.as_slice(),
                    _ => model
                        .provider_assertions
                        .ok_or("missing provider lemma proof")?,
                };
                let statements = assertions
                    .iter()
                    .map(|clause| parse(clause, ProofClause::Assertion).map(Stmt::Assert))
                    .collect::<Check<Vec<_>>>()?;
                (
                    ir::Block {
                        statements,
                        tail: None,
                    },
                    Vec::new(),
                )
            }
            ModelLemmaProof::Ranked { decreases, body } => {
                let rank = self.proof_term(decreases, scope)?;
                proof.uses_indexed_reads |= rank.contains_index();
                proof.uses_record_reads |= rank.contains_record_index();
                proof.lemma_rank = Some(rank);
                let lowered = self.ranked_lemma_block(body, &body_scope, locals, parameters)?;
                locals = lowered.locals;
                proof.uses_indexed_reads |= lowered.uses_indexed_reads;
                proof.uses_record_reads |= lowered.uses_record_reads;
                proof.tracks_storage_contents |= lowered.tracks_storage_contents;
                proof.uses_stored_elements |= lowered.uses_stored_elements;
                (lowered.body, lowered.mutable_locals)
            }
        };
        proof.requires = requirements;
        proof.ensures = Some((parameters, guarantee));
        Ok(ir::Function {
            name: format!("model lemma {name}"),
            representation_scope: self.representation_scope,
            provider_specialization: None,
            parameters,
            locals,
            mutable_locals,
            host_io: false,
            reads: Vec::new(),
            has_proof: true,
            proof,
            calls: Vec::new(),
            result: Ty::Unit,
            borrowed_result: None,
            body,
        })
    }

    fn resolve_model(
        &self,
        path: &[String],
        caller: &Scope<'a>,
    ) -> Check<(usize, &'a str, &Model<'a>)> {
        let (binding, name) = match path {
            [name] => (
                caller
                    .proof_model
                    .or(self.declaration_model_scope)
                    .or(self.representation_scope),
                name,
            ),
            [alias, name] if let Some(scope) = caller.proof_refinement => {
                (self.types.model_declaration_binding(scope, alias), name)
            }
            [alias, name] if caller.proof_model.is_none() => {
                (self.aliases.get(alias.as_str()).copied(), name)
            }
            _ => return Err("invalid model path".into()),
        };
        let binding = binding.ok_or_else(|| format!("unknown model {}", path.join(".")))?;
        let Some((&name, model)) = self.proof_models[binding].get_key_value(name.as_str()) else {
            return Err(format!("unknown model {}", path.join(".")).into());
        };
        Ok((binding, name, model))
    }

    fn bind_model(
        &self,
        binding: usize,
        name: &str,
        model: &Model<'a>,
        args: &'a [Expr],
        caller: &Scope<'a>,
        has_result: bool,
    ) -> Check<Scope<'a>> {
        if args.len() != model.params.len() {
            return Err(format!("model {name} requires {} arguments", model.params.len()).into());
        }
        let mut scope = Scope::model(binding);
        scope.ranked_model = caller.ranked_model;
        for (&(parameter, expected), arg) in model.params.iter().zip(args) {
            if model.erased.contains(parameter) {
                let slot = match arg {
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } if path == &["captured_bytes"] && type_arguments.is_empty() => {
                        let [slot] = args.as_slice() else {
                            return Err("captured_bytes requires exactly one slot".into());
                        };
                        self.capture_slot(slot)?
                    }
                    Expr::Name(name) => *caller
                        .erased_parameters
                        .get(name.as_str())
                        .ok_or("ErasedBytes requires an erased byte witness")?,
                    _ => return Err("ErasedBytes requires an erased byte witness".into()),
                };
                scope.erased_parameters.insert(parameter, slot);
                continue;
            }
            if model.sequences.contains(parameter) {
                let value = self.quantified_sequence(arg, caller, &[])?;
                if !matches!(expected, Ty::Slice { element, .. } if element == value.element()) {
                    return Err(format!(
                        "argument {parameter} of model {name} has a different element type"
                    )
                    .into());
                }
                // This formal never denotes a machine local. A legacy proof
                // operation which ignores the logical binding fails closed.
                let id = usize::MAX - 32 - scope.logical_sequences.len();
                scope
                    .logical_sequences
                    .insert(parameter, std::rc::Rc::new(value));
                scope.insert(
                    parameter,
                    Local {
                        id,
                        ty: expected,
                        mutable: false,
                        proof_offset: None,
                        proof_entry: false,
                    },
                );
                continue;
            }
            let computed_word = expected.integer_bits().is_some()
                && match arg {
                    Expr::Name(name) => {
                        caller.logical_integers.contains_key(name.as_str())
                            || !caller.contains_key(name.as_str())
                            || matches!(model.body, ModelBody::Lemma(_))
                                && caller
                                    .get(name.as_str())
                                    .is_some_and(quantified::is_mathematical_index)
                    }
                    _ => true,
                };
            if computed_word {
                if model.refinement.is_some()
                    || model.opaque_declaration
                    || !matches!(model.body, ModelBody::Predicate(_) | ModelBody::Lemma(_))
                {
                    return Err(
                        "computed word arguments require a transparent predicate or lemma".into(),
                    );
                }
                let value = self.quantified_term(arg, caller, &[])?;
                let checked = match value {
                    QuantifiedTerm::WordArgument { ty, .. } if ty == expected => value,
                    _ => QuantifiedTerm::WordArgument {
                        value: Box::new(value),
                        ty: expected,
                    },
                };
                scope
                    .logical_integers
                    .insert(parameter, std::rc::Rc::new(checked));
                continue;
            }
            if let Some(provider) = caller.proof_refinement
                && provider != binding
                && model.params.len() == 1
                && model.refinement.is_some()
                && matches!(arg, Expr::Field(base, _) if matches!(base.as_ref(), Expr::Name(_)))
                && let Some(target) = expected.record_pointee()
            {
                let (mut local, field) = self.record_place(arg, caller)?;
                let delegated = self
                    .types
                    .model_owner_delegate(local.ty, provider)
                    .ok_or("a delegated opaque model requires a single owner field")?;
                if field.ty != target || delegated.ty != target || delegated.offset != 0 {
                    return Err("a delegated opaque model must use the exact foreign owner".into());
                }
                local.ty = expected;
                local.proof_offset = Some(field.offset);
                scope.insert(parameter, local);
                continue;
            }
            let (arg, entry) = match arg {
                Expr::Name(arg) => (arg, false),
                Expr::Call {
                    path,
                    type_arguments,
                    args,
                    ..
                } if path == &["old"]
                    && type_arguments.is_empty()
                    && (model.refinement.is_some()
                        || model.opaque_declaration
                        || model.provider_assertions.is_some())
                    && matches!(expected, Ty::RecordRef { mutable: false, .. }) =>
                {
                    let [Expr::Name(arg)] = args.as_slice() else {
                        return Err("old model owner must be a named entry parameter".into());
                    };
                    (arg, true)
                }
                _ => return Err("model arguments must be named places".into()),
            };
            let mut local = lookup(caller, arg)?;
            if !proof_models::accepts(expected, local.ty)
                || matches!(expected, Ty::Slice { .. })
                    && (arg == "result" && has_result || local.proof_offset.is_some())
            {
                return Err(
                    format!("argument {parameter} of model {name} has a different type").into(),
                );
            }
            if entry && (local.id >= self.signature.args.len() || local.proof_offset.is_some()) {
                return Err("old model owner must be an entry parameter".into());
            }
            local.proof_entry |= entry;
            local.ty = expected;
            scope.insert(parameter, local);
        }
        Ok(scope)
    }

    pub(super) fn apply_model_lemma(
        &mut self,
        expression: &'a Expr,
        caller: &Scope<'a>,
    ) -> Check<Stmt> {
        let LemmaApplication {
            theorem,
            requirements,
            guarantee,
            recursive_rank,
            usage,
            ..
        } = self.model_lemma_application(expression, caller)?;
        self.track_proof_usage(&usage);
        self.uses_record_reads |= guarantee.contains_record_index()
            || requirements.iter().any(Predicate::contains_record_index);
        if let Some(rank) = &recursive_rank {
            self.uses_indexed_reads |= rank.contains_index();
            self.uses_record_reads |= rank.contains_record_index();
        }
        Ok(Stmt::ApplyLemma {
            theorem,
            requirements,
            guarantee,
            recursive_rank,
        })
    }

    fn model_lemma_application(
        &self,
        expression: &'a Expr,
        caller: &Scope<'a>,
    ) -> Check<LemmaApplication<'a>> {
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expression
        else {
            return Err("apply requires a named lemma call".into());
        };
        let (binding, name, model) = self.resolve_model(path, caller)?;
        let ModelBody::Lemma(lemma) = model.body else {
            let kind = if matches!(model.body, ModelBody::Integer(_) | ModelBody::Ranked(_)) {
                "function"
            } else {
                "predicate"
            };
            return Err(format!("{name} is a model {kind}").into());
        };
        if !type_arguments.is_empty() {
            return Err("model lemma arguments use declared types".into());
        }
        let recursive = if let Some(current) = caller.active_lemma {
            if caller.proof_model != Some(binding)
                || (name != current
                    && model.lemma_order >= self.proof_models[binding][current].lemma_order)
            {
                return Err("a model lemma can apply only an earlier lemma in its contract or itself at a smaller rank".into());
            }
            name == current
        } else {
            false
        };
        let scope = self.bind_model(binding, name, model, args, caller, false)?;
        let recursive_rank = if recursive {
            match &lemma.proof {
                ModelLemmaProof::Ranked { decreases, .. } => {
                    let rank = self.proof_term(decreases, &scope)?;
                    Some(Box::new(rank))
                }
                _ => return Err("recursive application requires a decreases clause".into()),
            }
        } else {
            None
        };
        self.record_model_step(
            (binding, name),
            model,
            &scope,
            true,
            recursive_rank.as_deref(),
        )?;
        // Check the application even when a formal is unused in the lemma.
        let argument_requirement = |comparison, left, right| {
            Predicate::Quantified(Box::new(QuantifiedClaim {
                formula: QuantifiedBody::Compare(comparison, left, right),
                action: QuantifiedAction::Claim,
            }))
        };
        let mut requirements = Vec::new();
        for value in scope.logical_integers.values() {
            let value = value.as_ref();
            requirements.push(argument_requirement(
                Comparison::Equal,
                value.clone(),
                value.clone(),
            ));
        }
        for sequence in scope.logical_sequences.values() {
            // Checked model lemmas receive Slice-shaped sequence parameters.
            // Their checked premises include the representable length.
            requirements.push(argument_requirement(
                Comparison::LessEqual,
                QuantifiedTerm::SequenceLength(Box::new(sequence.as_ref().clone())),
                QuantifiedTerm::Free(Term::Constant(i128::from(u64::MAX))),
            ));
        }
        let mut usage = PredicateContext::new(ProofClause::Requirement);
        usage.uses_indexed_reads = !requirements.is_empty();
        for source in &lemma.requires {
            let mut context = PredicateContext::new(ProofClause::Requirement);
            requirements.push(self.proof_predicate_with_context(
                source,
                &scope,
                ProofClause::Requirement,
                &mut context,
            )?);
            usage.include_usage(&context);
        }
        let mut context = PredicateContext::new(ProofClause::Guarantee);
        let guarantee = self.proof_predicate_with_context(
            &lemma.ensures,
            &scope,
            ProofClause::Guarantee,
            &mut context,
        )?;
        usage.include_usage(&context);
        Ok(LemmaApplication {
            theorem: LemmaReference {
                binding,
                name: name.to_owned(),
            },
            requirements,
            guarantee,
            recursive_rank,
            usage,
        })
    }

    fn proof_using_lemma(
        &self,
        args: &'a [Expr],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        let [call] = args else {
            return Err("using requires one model lemma application".into());
        };
        if !context.allow_instantiation
            || scope.proof_model.is_some() && scope.active_lemma.is_none()
        {
            return Err("using requires an executable or model lemma proof assertion".into());
        }
        let LemmaApplication {
            theorem,
            requirements,
            guarantee,
            recursive_rank,
            usage,
        } = self.model_lemma_application(call, scope)?;
        if recursive_rank.is_some() {
            return Err("recursive lemma application requires apply and a checked decrease".into());
        }
        context.include_usage(&usage);
        Ok(Predicate::Quantified(Box::new(QuantifiedClaim {
            formula: QuantifiedBody::Truth(true),
            action: QuantifiedAction::UsingLemma {
                theorem,
                requirements,
                guarantee: Box::new(guarantee),
            },
        })))
    }

    fn elaborate_model_call(
        &self,
        path: &[String],
        args: &'a [Expr],
        caller: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        let (binding, name, model) = self.resolve_model(path, caller)?;
        if caller.proof_refinement.is_some()
            && path.len() == 2
            && !(model.refinement.is_some()
                && model.params.len() == 1
                && matches!(args, [Expr::Field(base, _)] if matches!(base.as_ref(), Expr::Name(_))))
        {
            return Err("a delegated model must be a unary opaque owner predicate".into());
        }
        let body = match model.body {
            ModelBody::Predicate(body) => body,
            ModelBody::Integer(_) | ModelBody::Ranked(_) => {
                return Err(format!("model function {name} returns Integer").into());
            }
            ModelBody::Lemma(_) => return Err(format!("use apply for model lemma {name}").into()),
        };
        if context.active_models.contains(&(binding, name)) {
            return Err(format!("recursive model predicate {name}").into());
        }
        if context.model_expansions == 0
            || context.active_models.len() == proof_models::MAX_MODEL_DEPTH
        {
            return Err("model expansion exceeds proof checker capacity".into());
        }
        let mut scope = self.bind_model(
            binding,
            name,
            model,
            args,
            caller,
            context.allow_result_match,
        )?;
        self.record_model_step((binding, name), model, &scope, false, None)?;
        context.model_expansions -= 1;
        context.active_models.push((binding, name));
        let predicate = if model.refinement.is_some() || model.opaque_declaration {
            let concrete = if let Some(refinement) = model.refinement
                && self.representation_scope == Some(binding)
            {
                scope.proof_refinement = Some(binding);
                Some(Box::new(
                    self.elaborate_proof_predicate(refinement, &scope, context)?,
                ))
            } else {
                None
            };
            let arguments = model
                .params
                .iter()
                .map(|&(name, ty)| {
                    use crate::proof::OpaqueModelOperand;
                    if let Some(slot) = scope.erased_parameters.get(name) {
                        return Ok(OpaqueModelOperand::Capture(*slot));
                    }
                    let local = lookup(&scope, name)?;
                    Ok(match ty {
                        Ty::RecordRef { words, .. } => OpaqueModelOperand::Owner {
                            local: local.id,
                            offset: local.proof_offset.unwrap_or(0),
                            words: usize::from(words),
                            entry: local.proof_entry,
                        },
                        Ty::Slice { .. } => OpaqueModelOperand::Sequence(local.id),
                        _ => OpaqueModelOperand::Scalar(local.id, local.proof_offset, ty),
                    })
                })
                .collect::<Check<Vec<_>>>()?;
            Ok(Predicate::OpaqueModel(Box::new(
                crate::proof::OpaqueModelSpec {
                    binding,
                    name: name.into(),
                    arguments,
                    concrete,
                },
            )))
        } else {
            self.elaborate_proof_predicate(body, &scope, context)
        };
        context.active_models.pop();
        predicate
    }

    fn elaborate_model_term(
        &self,
        path: &[String],
        args: &'a [Expr],
        caller: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Term> {
        let (binding, name, model) = self.resolve_model(path, caller)?;
        let ModelBody::Integer(body) = model.body else {
            return Err(format!("{name} is not an integer model function").into());
        };
        if context.active_models.contains(&(binding, name)) {
            return Err(format!("recursive model function {name}").into());
        }
        if context.model_expansions == 0
            || context.active_models.len() == proof_models::MAX_MODEL_DEPTH
        {
            return Err("model expansion exceeds proof checker capacity".into());
        }
        let scope = self.bind_model(
            binding,
            name,
            model,
            args,
            caller,
            context.allow_result_match,
        )?;
        self.record_model_step((binding, name), model, &scope, false, None)?;
        context.model_expansions -= 1;
        context.active_models.push((binding, name));
        let term = self.proof_term_inner(body, &scope, context);
        context.active_models.pop();
        term
    }

    fn record_model_step(
        &self,
        (binding, name): (usize, &str),
        model: &Model<'a>,
        scope: &Scope<'a>,
        application: bool,
        rank: Option<&Term>,
    ) -> Check<()> {
        if let Some(steps) = self.caller_steps {
            let arguments = model.params.iter().map(|(parameter, _)| {
                use crate::caller_derivation::ModelArgument;
                if let Some(slot) = scope.erased_parameters.get(parameter) {
                    ModelArgument::Erased(*slot)
                } else if let Some(value) = scope.logical_integers.get(parameter) {
                    ModelArgument::Integer(value)
                } else if let Some(value) = scope.logical_sequences.get(parameter) {
                    ModelArgument::Sequence(value)
                } else {
                    let local = scope.get(parameter).expect("bound model parameter");
                    ModelArgument::Place(local.id, local.proof_offset, local.proof_entry)
                }
            });
            steps.model(binding, name, arguments, application, rank)?;
        }
        Ok(())
    }

    fn probe_operand(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        historical: bool,
    ) -> Check<crate::proof::ProbeOperand> {
        let (source, old) = if historical {
            match source {
                Expr::Call {
                    path,
                    type_arguments,
                    args,
                    ..
                } if type_arguments.is_empty() && path == &["old"] => {
                    let [value] = args.as_slice() else {
                        return Err("old probe view needs exactly one entry operand".into());
                    };
                    (value, true)
                }
                _ => (source, false),
            }
        } else {
            (source, false)
        };
        let (local, field) = self.record_place(source, scope)?;
        if old && (scope.proof_model.is_some() || local.id >= self.signature.args.len()) {
            return Err("old probe view must refer to an entry parameter".into());
        }
        let offset = match source {
            Expr::Name(_) => local.proof_offset,
            Expr::Field(..) => Some(field.offset),
            _ => return Err("probe_index needs a named sequence or a storage field".into()),
        };
        if offset.is_some() && !matches!(field.ty, Ty::Storage { .. })
            || local
                .ty
                .record_pointee()
                .is_some_and(|ty| !self.types.resource_has_storage(ty))
        {
            return Err("probe_index needs a directly owned projected sequence".into());
        }
        Ok(crate::proof::ProbeOperand {
            local: local.id,
            offset,
            ty: field.ty,
            old: old || local.proof_entry,
        })
    }

    fn stable_handle(&self, source: &Expr, scope: &Scope<'a>) -> Check<Local> {
        let Expr::Name(name) = source else {
            return Err("stable_file needs a borrowed file parameter".into());
        };
        let file = lookup(scope, name)?;
        let Ty::RecordRef { mutable: false, .. } = file.ty else {
            return Err("stable_file needs an immutable borrowed file parameter".into());
        };
        if file.id >= self.signature.args.len()
            || !self
                .types
                .is_opaque_resource(file.ty.record_pointee().unwrap())
        {
            return Err("stable_file needs a borrowed opaque resource parameter".into());
        }
        Ok(file)
    }

    fn proof_sequence(&self, source: &'a Expr, scope: &Scope<'a>) -> Check<ProofSequence> {
        if let Expr::Name(name) = source
            && let Some(slot) = scope.erased_parameters.get(name.as_str())
        {
            return Ok(ProofSequence {
                capture: Some(*slot),
                file_image: false,
                local: 0,
                region_offset: None,
                inline_bytes: None,
                storage: false,
                old: false,
            });
        }
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["file_image"]
            && type_arguments.is_empty()
        {
            let [handle] = args.as_slice() else {
                return Err("file_image needs a stable file".into());
            };
            let file = self.stable_handle(handle, scope)?;
            return Ok(ProofSequence {
                capture: None,
                file_image: true,
                local: file.id,
                region_offset: None,
                inline_bytes: None,
                storage: false,
                old: false,
            });
        }
        let (source, old) = match source {
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["old"] => {
                let [place] = args.as_slice() else {
                    return Err("same_bytes requires a named byte sequence inside old".into());
                };
                (place, true)
            }
            _ => (source, false),
        };
        if !matches!(source, Expr::Name(_) | Expr::Field(..)) {
            return Err("same_bytes requires named byte sequences".into());
        }
        let entry = old.then(|| scope.entry_snapshot());
        let (local, field) = self.record_place(source, entry.as_ref().unwrap_or(scope))?;
        let old = old || local.proof_entry;
        let storage = field.ty
            == (Ty::Storage {
                element: Element::Unsigned(8),
            });
        let named = matches!(source, Expr::Name(_));
        let base = local.ty.record_pointee().unwrap_or(local.ty);
        let inline_bytes = match field.ty {
            Ty::Array {
                element: Element::Unsigned(8),
                len,
            } if !named
                && len != 0
                && self.representation_scope.is_some()
                && self.types.is_opaque_owner(base, self.representation_scope)
                && field.offset == 0
                && (if let Some(binding) = scope.proof_refinement {
                    self.types.model_refinement_record(base, binding)?
                } else {
                    self.types.record(base)?
                })
                .len()
                    == 1 =>
            {
                Some(len)
            }
            _ => None,
        };
        if inline_bytes.is_none()
            && (local.ty.record_pointee().is_some()
                && !(storage && self.types.resource_has_storage(base))
                || !storage
                    && (!named
                        || (field.ty.sequence_element() != Some(Element::Unsigned(8))
                            && field.ty != Ty::ByteRegion)))
        {
            return Err("same_bytes requires byte sequences".into());
        }
        if old
            && (scope.proof_model.is_some() && !local.proof_entry
                || local.id >= self.signature.args.len())
        {
            return Err("same_bytes old sequence must be an entry parameter".into());
        }
        if local.proof_offset.is_some() && field.ty != Ty::ByteRegion && !storage {
            return Err("same_bytes needs a ByteRegion for a tagged byte payload".into());
        }
        Ok(ProofSequence {
            capture: None,
            file_image: false,
            local: local.id,
            region_offset: if named {
                local.proof_offset
            } else {
                Some(field.offset)
            },
            inline_bytes,
            storage,
            old,
        })
    }

    fn proof_storage(
        &self,
        predicate: &str,
        source: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<(ProofStorage, Element)> {
        self.proof_storage_place(predicate, source, scope, false)
    }

    fn proof_storage_place(
        &self,
        predicate: &str,
        source: &'a Expr,
        scope: &Scope<'a>,
        allow_slice: bool,
    ) -> Check<(ProofStorage, Element)> {
        let (source, old) = match source {
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["old"] => {
                let [place] = args.as_slice() else {
                    return Err(format!("{predicate} requires one storage place inside old").into());
                };
                (place, true)
            }
            _ => (source, false),
        };
        if !matches!(source, Expr::Name(_) | Expr::Field(..)) {
            return Err(format!("{predicate} requires a named storage place").into());
        }
        let (local, field) = self.record_place(source, scope)?;
        let element = match field.ty {
            Ty::Storage { element } => element,
            Ty::Slice { element, .. }
                if allow_slice
                    && matches!(source, Expr::Name(_))
                    && local.proof_offset.is_none() =>
            {
                element
            }
            _ if allow_slice => {
                return Err(format!("{predicate} requires typed storage or slice operands").into());
            }
            _ => return Err(format!("{predicate} requires typed storage operands").into()),
        };
        let old = old || local.proof_entry;
        if old && local.id >= self.signature.args.len() {
            return Err(format!("{predicate} old storage must be an entry parameter").into());
        }
        let offset = if matches!(source, Expr::Name(_)) && local.proof_offset.is_none() {
            None
        } else {
            Some(field.offset)
        };
        Ok((
            ProofStorage {
                local: local.id,
                offset,
                old,
            },
            element,
        ))
    }

    fn proof_element_value_place(
        &self,
        predicate: &str,
        value: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<(ProofStorage, Ty)> {
        let (value, old) = match value {
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["old"] && type_arguments.is_empty() => {
                let [place] = args.as_slice() else {
                    return Err(format!("{predicate} requires one value place inside old").into());
                };
                (place, true)
            }
            _ => (value, false),
        };
        if !matches!(value, Expr::Name(_) | Expr::Field(..)) {
            return Err(format!("{predicate} requires a named value or field").into());
        }
        let (local, field) = self.record_place(value, scope)?;
        if matches!(local.ty, Ty::RecordRef { .. }) {
            return Err(
                format!("{predicate} requires a value place without a borrowed base").into(),
            );
        }
        if old && local.id >= self.signature.args.len() {
            return Err(format!("{predicate} old value must be an entry parameter").into());
        }
        let offset = if matches!(value, Expr::Name(_)) && local.proof_offset.is_none() {
            None
        } else {
            Some(field.offset)
        };
        Ok((
            ProofStorage {
                local: local.id,
                offset,
                old,
            },
            field.ty,
        ))
    }

    fn elaborate_proof_predicate(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        if !matches!(source, Expr::Binary(Op::And | Op::Or, ..))
            && (quantified::sequence_observation(source, scope)
                || self.has_ranked_model_expression(source, scope)
                || self.has_compositional_model_predicate(source, scope))
        {
            return self.proof_sequence_proposition(source, scope, context);
        }
        let predicate = match source {
            Expr::Bool(value) => Predicate::Truth(*value),
            Expr::Name(name) => {
                if scope.proof_model.is_none()
                    && !scope.contains_key(name.as_str())
                    && let Some(value) = self.types.constant(name)
                {
                    if value.ty != Ty::Bool {
                        return Err(format!("{name} is not a boolean proof value").into());
                    }
                    return Ok(Predicate::Truth(value.bits != 0));
                }
                let local = lookup(scope, name)?;
                if local.ty != Ty::Bool {
                    return Err(format!("{name} is not a boolean proof value").into());
                }
                match local.proof_offset {
                    Some(offset) => Predicate::BooleanField {
                        local: local.id,
                        offset,
                    },
                    None => Predicate::Boolean(local.id),
                }
            }
            Expr::Field(..) | Expr::Length(..) => {
                if let Ok((term, Ty::Bool)) =
                    self.proof_projected_field(source, scope, context, ProofProjection::Equality)
                    && term.contains_index()
                {
                    context.uses_indexed_reads = true;
                    return Ok(Predicate::BooleanTerm(Box::new(term)));
                }
                let (local, field) = self.record_place(source, scope)?;
                if field.ty != Ty::Bool {
                    return Err("proof field is not boolean".into());
                }
                Predicate::BooleanField {
                    local: local.id,
                    offset: field.offset,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["using"] => {
                self.proof_using_lemma(args, scope, context)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [form] if matches!(form.as_str(), "forall" | "instantiate" | "exists" | "witness" | "eliminate" | "prove_forall")) =>
            {
                self.proof_bounded_claim(&path[0], args, scope, context)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["lex_rank_witness"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [keys, left, right, bytes, matched] = args.as_slice() else {
                    return Err("lex_rank_witness requires descriptors, two rows, an arena, and the matching length".into());
                };
                if !context.allow_instantiation {
                    return Err("lex_rank_witness is supported only in proof assertions".into());
                }
                let left = self.proof_term(left, scope)?;
                let right = self.proof_term(right, scope)?;
                let matched = self.proof_term(matched, scope)?;
                if [&left, &right, &matched].into_iter().any(Term::is_lex_rank) {
                    return Err("lex_rank_witness requires integer positions and length".into());
                }
                context.uses_indexed_reads = true;
                Predicate::LexWitness(Box::new(crate::proof::LexWitnessSpec {
                    view: self.lex_rank_view(keys, bytes, scope)?,
                    left,
                    right,
                    matched,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["radix_fits"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [value, exponent, Expr::Number(radix)] = args.as_slice() else {
                    return Err(
                        "radix_fits requires a value, an exponent, and a literal radix".into(),
                    );
                };
                if *radix < 2 {
                    return Err("radix_fits requires a radix of at least two".into());
                }
                let value = self.proof_term(value, scope)?;
                let exponent = self.proof_term(exponent, scope)?;
                context.uses_indexed_reads |= value.contains_index() || exponent.contains_index();
                Predicate::RadixFits(Box::new(crate::proof::RadixFitSpec {
                    value,
                    exponent,
                    radix: *radix,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if matches!(name.as_str(), "probe_vacancy" | "probe_vacancy_at"))
                && self.resolve_model(path, scope).is_err() =>
            {
                let [buckets, hash, rest @ ..] = args.as_slice() else {
                    return Err("probe vacancy needs buckets and hash".into());
                };
                let buckets = self.probe_operand(buckets, scope, false)?;
                if !matches!(
                    buckets.ty,
                    Ty::Storage {
                        element: Element::Unsigned(64)
                    } | Ty::Slice {
                        element: Element::Unsigned(64),
                        ..
                    }
                ) {
                    return Err("probe vacancy needs UInt64 bucket storage".into());
                }
                let (home, position) = match (path[0].as_str(), rest) {
                    ("probe_vacancy", [slot]) => (None, self.proof_term(slot, scope)?),
                    ("probe_vacancy_at", [home, slot]) if context.allow_instantiation => (
                        Some(self.proof_term(home, scope)?),
                        self.proof_term(slot, scope)?,
                    ),
                    _ => return Err("invalid probe vacancy arguments or assertion context".into()),
                };
                context.uses_indexed_reads = true;
                context.uses_storage_contents = true;
                Predicate::ProbeVacancy(Box::new(crate::proof::ProbeVacancy {
                    buckets,
                    hash: self.proof_term(hash, scope)?,
                    position,
                    home,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["allocation_rejected"] => {
                let (reason, bytes) = match args.as_slice() {
                    [reason] => (reason, None),
                    [reason, extent] => (reason, Some(self.proof_term(extent, scope)?)),
                    _ => return Err(
                        "allocation_rejected requires an allocation error and optional byte extent"
                            .into(),
                    ),
                };
                if scope.proof_model.is_some() || !matches!(reason, Expr::Name(_) | Expr::Field(..))
                {
                    return Err(
                        "allocation_rejected requires a named allocation error or field".into(),
                    );
                }
                let (local, field) = self.record_place(reason, scope)?;
                if !self.types.is_allocation_error(field.ty) {
                    return Err("allocation_rejected requires AllocationError".into());
                }
                context.uses_indexed_reads |= bytes.as_ref().is_some_and(Term::contains_index);
                Predicate::AllocationRejected {
                    local: local.id,
                    offset: field.offset,
                    bytes,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if matches!(name.as_str(),
                    "chain_index" | "chain_index_or_empty" | "chain_index_prepend" | "chain_index_refresh"
                        | "chain_cursor" | "chain_cursor_advance" | "chain_cursor_absence"))
                && self.resolve_model(path, scope).is_err() =>
            {
                use crate::proof::{ChainClaim, ChainLayout, ChainSpec};
                let [rows, buckets, used, rest @ ..] = args.as_slice() else {
                    return Err("chain proof requires rows, buckets, and a used extent".into());
                };
                let rows = self.probe_operand(rows, scope, false)?;
                let buckets = self.probe_operand(buckets, scope, false)?;
                let copyable_record = |ty| {
                    let element = match ty {
                        Ty::Storage { element } | Ty::Slice { element, .. } => element,
                        _ => return Err("chain proof requires record sequence views"),
                    };
                    if matches!(element, Element::Record { .. }) {
                        Ok(element)
                    } else {
                        Err("chain proof requires copyable records")
                    }
                };
                let row = copyable_record(rows.ty)?;
                let bucket = copyable_record(buckets.ty)?;
                let field = |element: Element, name: &str| -> Check<usize> {
                    let record = self.types.record(element.ty())?;
                    let field = record
                        .get(name)
                        .ok_or("chain record is missing a required field")?;
                    if field.ty != Ty::Unsigned(64) {
                        return Err("chain key, head, and next fields must be UInt64".into());
                    }
                    Ok(field.offset)
                };
                let term = |value| self.proof_term(value, scope);
                let claim = match (path[0].as_str(), rest) {
                    ("chain_index", []) => ChainClaim::Index,
                    ("chain_index_or_empty", []) => ChainClaim::IndexOrEmpty,
                    ("chain_cursor", [key, home, link]) => ChainClaim::Cursor {
                        key: term(key)?,
                        home: term(home)?,
                        link: term(link)?,
                    },
                    ("chain_index_prepend", [home]) if context.allow_instantiation => {
                        ChainClaim::Prepend { home: term(home)? }
                    }
                    ("chain_index_refresh", [index]) if context.allow_instantiation => {
                        ChainClaim::Refresh {
                            index: term(index)?,
                        }
                    }
                    ("chain_cursor_advance", [key, home, previous, link])
                        if context.allow_instantiation =>
                    {
                        ChainClaim::Advance {
                            key: term(key)?,
                            home: term(home)?,
                            previous: term(previous)?,
                            link: term(link)?,
                        }
                    }
                    ("chain_cursor_absence", [key, home]) if context.allow_instantiation => {
                        ChainClaim::Absent {
                            key: term(key)?,
                            home: term(home)?,
                        }
                    }
                    _ => return Err("invalid chain proof arguments or assertion context".into()),
                };
                context.uses_indexed_reads = true;
                context.uses_storage_contents = true;
                Predicate::ChainIndex(Box::new(ChainSpec {
                    rows,
                    buckets,
                    used: term(used)?,
                    layout: ChainLayout {
                        row,
                        bucket,
                        key: field(row, "key")?,
                        head: field(bucket, "head")?,
                        next: field(bucket, "next")?,
                    },
                    claim,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if matches!(name.as_str(), "probe_index" | "probe_index_or_empty" | "probe_index_add" | "probe_index_refresh" | "probe_rejected" | "probe_reject_add" | "probe_stopped" | "probe_stop_at" | "probe_key_absent" | "probe_absent_at" | "word_key_absent" | "word_key_conflict" | "word_key_same_row" | "word_key_prefix" | "word_key_reject_at" | "unique_word_keys" | "word_keys_append" | "word_keys_refresh"))
                && self.resolve_model(path, scope).is_err() =>
            {
                let row_keys = matches!(
                    path[0].as_str(),
                    "word_key_absent"
                        | "word_key_conflict"
                        | "word_key_same_row"
                        | "word_key_prefix"
                        | "word_key_reject_at"
                );
                let uniqueness = matches!(
                    path[0].as_str(),
                    "unique_word_keys" | "word_keys_append" | "word_keys_refresh"
                );
                let (rows, arena, buckets, count, rest) = if uniqueness {
                    let [rows, arena, rest @ ..] = args.as_slice() else {
                        return Err("unique-word proof needs rows and byte arena".into());
                    };
                    (rows, arena, None, arena, rest)
                } else if row_keys {
                    let [rows, arena, key, rest @ ..] = args.as_slice() else {
                        return Err("word key proof needs rows, byte arena and query key".into());
                    };
                    (rows, arena, None, key, rest)
                } else {
                    let [rows, arena, buckets, count, rest @ ..] = args.as_slice() else {
                        return Err(
                            "probe_index needs rows, byte arena, buckets, and row count".into()
                        );
                    };
                    (rows, arena, Some(buckets), count, rest)
                };
                let rows = self.probe_operand(
                    rows,
                    scope,
                    matches!(
                        path[0].as_str(),
                        "word_key_absent" | "word_key_conflict" | "word_key_same_row"
                    ),
                )?;
                let arena = self.probe_operand(
                    arena,
                    scope,
                    matches!(
                        path[0].as_str(),
                        "word_key_absent" | "word_key_conflict" | "word_key_same_row"
                    ),
                )?;
                let buckets = buckets
                    .map(|operand| self.probe_operand(operand, scope, false))
                    .transpose()?;
                let read_only_element = |ty| match ty {
                    Ty::Storage { element }
                    | Ty::Slice {
                        element,
                        mutable: false,
                    } => Some(element),
                    _ => None,
                };
                let Some(Element::Record { id, words }) = read_only_element(rows.ty) else {
                    return Err(
                        "probe_index needs copyable records with byte offsets and lengths".into(),
                    );
                };
                let bucket_elements = buckets.map(|buckets| match buckets.ty {
                    Ty::Storage { element } => Some(element),
                    ty => ty.sequence_element(),
                });
                if read_only_element(arena.ty) != Some(Element::Unsigned(8))
                    || bucket_elements.is_some_and(|element| element != Some(Element::Unsigned(64)))
                {
                    return Err(
                        "probe_index needs an immutable row/byte view or owner and UInt64 buckets"
                            .into(),
                    );
                }
                let row_type = Ty::Aggregate { id, words };
                let offset = self.field(row_type, "offset")?;
                let length = self.field(row_type, "length")?;
                if offset.ty != Ty::Unsigned(64) || length.ty != Ty::Unsigned(64) {
                    return Err("probe_index requires UInt64 record offsets and lengths".into());
                }
                let uniqueness = if uniqueness {
                    use crate::proof::UniqueKeysProof;
                    Some(match (path[0].as_str(), rest) {
                        ("unique_word_keys", []) => UniqueKeysProof::Claim,
                        ("word_keys_append", [key, count]) if context.allow_instantiation => {
                            let key = self.probe_operand(key, scope, false)?;
                            if key.ty
                                != (Ty::Slice {
                                    element: Element::Unsigned(8),
                                    mutable: false,
                                })
                            {
                                return Err(
                                    "word key append requires an immutable UInt8 key slice".into(),
                                );
                            }
                            UniqueKeysProof::Append {
                                key,
                                previous_count: self.proof_term(count, scope)?,
                            }
                        }
                        ("word_keys_refresh", [at]) if context.allow_instantiation => {
                            UniqueKeysProof::Refresh {
                                changed: self.proof_term(at, scope)?,
                            }
                        }
                        _ => {
                            return Err(
                                "incorrect unique-word proof arguments or assertion context".into(),
                            );
                        }
                    })
                } else {
                    None
                };
                let refresh = if path[0] == "probe_index_refresh" {
                    let [changed] = rest else {
                        return Err("probe_index_refresh needs one changed row".into());
                    };
                    if !context.allow_instantiation {
                        return Err("probe_index_refresh needs assertion context".into());
                    }
                    Some(self.proof_term(changed, scope)?)
                } else {
                    None
                };
                let (initialized, placement, rejection) = if uniqueness.is_some() {
                    (Term::Constant(0), None, None)
                } else {
                    match (path[0].as_str(), rest) {
                        ("probe_index_refresh", [_]) => {
                            (self.proof_term(count, scope)?, None, None)
                        }
                        ("probe_index" | "probe_index_or_empty", []) => {
                            (self.proof_term(count, scope)?, None, None)
                        }
                        ("probe_index_add", [hash, home, position])
                            if context.allow_instantiation =>
                        {
                            (
                                self.proof_term(count, scope)?,
                                Some(crate::proof::ProbePlacement {
                                    hash: self.proof_term(hash, scope)?,
                                    home: self.proof_term(home, scope)?,
                                    position: self.proof_term(position, scope)?,
                                }),
                                None,
                            )
                        }
                        (
                            name @ ("word_key_absent" | "word_key_conflict" | "word_key_same_row"
                            | "word_key_prefix" | "word_key_reject_at"),
                            rest,
                        ) => {
                            let key = self.probe_operand(count, scope, false)?;
                            if key.ty
                                != (Ty::Slice {
                                    element: Element::Unsigned(8),
                                    mutable: false,
                                })
                            {
                                return Err(
                                    "word key proof needs an immutable query byte slice".into()
                                );
                            }
                            let zero = Term::Constant(0);
                            let conflict = if name == "word_key_conflict" {
                                match rest {
                                    [rank] if context.allow_instantiation => Some(self.proof_term(rank, scope)?),
                                    _ => return Err("word key conflict needs a selected row in a proof assertion".into()),
                                }
                            } else {
                                None
                            };
                            let same_row = if name == "word_key_same_row" {
                                match rest {
                                    [first, second] if context.allow_instantiation => {
                                        Some((self.proof_term(first, scope)?, self.proof_term(second, scope)?))
                                    }
                                    _ => return Err("word key row equality needs two selected indices in a proof assertion".into()),
                                }
                            } else {
                                None
                            };
                            let (visited, step) = match (name, rest) {
                                ("word_key_absent", [])
                                | ("word_key_conflict", [_])
                                | ("word_key_same_row", [_, _]) => (zero.clone(), None),
                                ("word_key_prefix", [visited]) => {
                                    (self.proof_term(visited, scope)?, None)
                                }
                                ("word_key_reject_at", [visited, witness])
                                    if context.allow_instantiation =>
                                {
                                    (
                                        self.proof_term(visited, scope)?,
                                        Some((self.proof_term(witness, scope)?, zero.clone())),
                                    )
                                }
                                _ => {
                                    return Err(
                                        "incorrect word key proof arguments or assertion context"
                                            .into(),
                                    );
                                }
                            };
                            (
                                visited,
                                None,
                                Some(crate::proof::ProbeRejection {
                                    key,
                                    home: zero,
                                    kind: crate::proof::ProbeQueryKind::RowKeys,
                                    whole_rows: matches!(
                                        name,
                                        "word_key_absent"
                                            | "word_key_conflict"
                                            | "word_key_same_row"
                                    ),
                                    conflict,
                                    same_row,
                                    step,
                                }),
                            )
                        }
                        (
                            name @ ("probe_rejected" | "probe_reject_add" | "probe_stopped"
                            | "probe_stop_at" | "probe_key_absent" | "probe_absent_at"),
                            rest,
                        ) => {
                            use crate::proof::ProbeQueryKind;
                            let key = self.probe_operand(count, scope, false)?;
                            if key.ty
                                != (Ty::Slice {
                                    element: Element::Unsigned(8),
                                    mutable: false,
                                })
                            {
                                return Err(
                                    "probe proof requires an immutable query byte slice".into()
                                );
                            }
                            let zero = Term::Constant(0);
                            let (kind, home, visited, step) = match (name, rest) {
                                ("probe_rejected", [home, seen]) => (
                                    ProbeQueryKind::Rejected,
                                    self.proof_term(home, scope)?,
                                    self.proof_term(seen, scope)?,
                                    None,
                                ),
                                ("probe_reject_add", [home, seen, slot, witness])
                                    if context.allow_instantiation =>
                                {
                                    (
                                        ProbeQueryKind::Rejected,
                                        self.proof_term(home, scope)?,
                                        self.proof_term(seen, scope)?,
                                        Some((
                                            self.proof_term(slot, scope)?,
                                            self.proof_term(witness, scope)?,
                                        )),
                                    )
                                }
                                ("probe_stopped", [home, seen]) => (
                                    ProbeQueryKind::Stopped,
                                    self.proof_term(home, scope)?,
                                    self.proof_term(seen, scope)?,
                                    None,
                                ),
                                ("probe_stop_at", [home, seen, slot])
                                    if context.allow_instantiation =>
                                {
                                    (
                                        ProbeQueryKind::Stopped,
                                        self.proof_term(home, scope)?,
                                        self.proof_term(seen, scope)?,
                                        Some((self.proof_term(slot, scope)?, zero)),
                                    )
                                }
                                ("probe_key_absent", []) => {
                                    (ProbeQueryKind::Absent, zero.clone(), zero, None)
                                }
                                ("probe_absent_at", [home, seen, hash])
                                    if context.allow_instantiation =>
                                {
                                    (
                                        ProbeQueryKind::Absent,
                                        self.proof_term(home, scope)?,
                                        self.proof_term(seen, scope)?,
                                        Some((self.proof_term(hash, scope)?, zero)),
                                    )
                                }
                                _ => {
                                    return Err(
                                        "incorrect probe query arguments or placement context"
                                            .into(),
                                    );
                                }
                            };
                            (
                                visited,
                                None,
                                Some(crate::proof::ProbeRejection {
                                    key,
                                    home,
                                    kind,
                                    whole_rows: false,
                                    conflict: None,
                                    same_row: None,
                                    step,
                                }),
                            )
                        }
                        _ => return Err("incorrect probe proof arguments".into()),
                    }
                };
                context.uses_indexed_reads = true;
                context.uses_storage_contents = true;
                if buckets.is_some() {
                    self.fingerprint_compatibility.set(true);
                }
                Predicate::ProbeIndex(Box::new(crate::proof::ProbeIndexSpec {
                    rows,
                    arena,
                    buckets,
                    initialized,
                    row_type,
                    row_fields: [offset.offset, length.offset],
                    placement,
                    rejection,
                    refresh,
                    uniqueness,
                    allows_empty_ring: path[0] == "probe_index_or_empty",
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["fnv1a64_fold"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [Expr::Name(name), start, end, expected] = args.as_slice() else {
                    return Err("fnv1a64_fold requires a named byte slice, start and end, and expected value".into());
                };
                let local = lookup(scope, name)?;
                if !matches!(local.ty, Ty::Slice { .. })
                    || local.ty.sequence_element() != Some(Element::Unsigned(8))
                    || local.proof_offset.is_some()
                    || name == "result"
                {
                    return Err("fnv1a64_fold requires a named byte slice".into());
                }
                context.uses_indexed_reads = true;
                self.fingerprint_compatibility.set(true);
                Predicate::RadixFold(Box::new(crate::proof::FoldSpec {
                    local: local.id,
                    inline_bytes: None,
                    start: self.proof_term(start, scope)?,
                    end: self.proof_term(end, scope)?,
                    initial: Term::Constant(14695981039346656037),
                    radix: 1,
                    alphabet: crate::proof::FoldAlphabet::Fnv1a64,
                    expected: self.proof_term(expected, scope)?,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["byte_pattern_absent"] => {
                let [view, bytes @ ..] = args.as_slice() else {
                    return Err(
                        "byte_pattern_absent requires a byte window and a literal byte pattern"
                            .into(),
                    );
                };
                Predicate::BytePatternAbsent(Box::new(
                    self.parse_byte_pattern(view, bytes, scope, context)?,
                ))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["escaped_prefix"] => {
                let [
                    Expr::Name(name),
                    start,
                    end,
                    Expr::Number(delimiter),
                    Expr::Number(escape),
                ] = args.as_slice()
                else {
                    return Err("escaped_prefix requires a named byte slice, start, end and two literal bytes".into());
                };
                let local = lookup(scope, name)?;
                if local.ty
                    != (Ty::Slice {
                        element: Element::Unsigned(8),
                        mutable: false,
                    })
                    || local.proof_offset.is_some()
                    || name == "result"
                {
                    return Err("escaped_prefix requires a named immutable byte slice".into());
                }
                let delimiter = u8::try_from(*delimiter).map_err(|_| "delimiter must be a byte")?;
                let escape = u8::try_from(*escape).map_err(|_| "escape must be a byte")?;
                if delimiter == escape {
                    return Err("escape and delimiter must differ".into());
                }
                context.uses_indexed_reads = true;
                Predicate::EscapedPrefix(Box::new(crate::proof::EscapedPrefixSpec {
                    local: local.id,
                    start: self.proof_term(start, scope)?,
                    end: self.proof_term(end, scope)?,
                    delimiter,
                    escape,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["radix_fold_pair"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [
                    Expr::Name(name),
                    first,
                    second,
                    Expr::Number(width),
                    Expr::Number(radix),
                    alphabet,
                    Expr::Number(span),
                    Expr::Number(first_minimum),
                    Expr::Number(second_minimum),
                    expected,
                ] = args.as_slice()
                else {
                    return Err("radix_fold_pair requires a byte slice, two starts, literal width, radix and alphabet, literal span and minima, and expected value".into());
                };
                let local = lookup(scope, name)?;
                if !matches!(local.ty, Ty::Slice { .. })
                    || local.ty.sequence_element() != Some(Element::Unsigned(8))
                    || local.proof_offset.is_some()
                    || name == "result"
                    || *radix < 2
                    || *width == 0
                    || *span == 0
                {
                    return Err("radix_fold_pair needs a named byte slice, positive width and span, and radix of at least two".into());
                }
                let alphabet =
                    match alphabet {
                        Expr::Number(bias) => crate::proof::FoldAlphabet::Consecutive(*bias),
                        Expr::Name(name) if name == "ascii_hex" && *radix == 16 => {
                            crate::proof::FoldAlphabet::AsciiHex
                        }
                        _ => return Err(
                            "radix_fold_pair needs a literal bias or ascii_hex with radix sixteen"
                                .into(),
                        ),
                    };
                context.uses_indexed_reads = true;
                Predicate::RadixFoldPair(Box::new(crate::proof::FoldPairSpec {
                    local: local.id,
                    start: [
                        self.proof_term(first, scope)?,
                        self.proof_term(second, scope)?,
                    ],
                    width: *width,
                    radix: *radix,
                    alphabet,
                    span: *span,
                    minimum: [*first_minimum, *second_minimum],
                    expected: self.proof_term(expected, scope)?,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && path == &["radix_fold"]
                && self.resolve_model(path, scope).is_err() =>
            {
                let [
                    operand,
                    start,
                    end,
                    initial,
                    Expr::Number(radix),
                    alphabet,
                    expected,
                ] = args.as_slice()
                else {
                    return Err("radix_fold requires a named byte slice, start and end, initial value, literal radix and alphabet, and expected value".into());
                };
                if *radix < 2 {
                    return Err("radix_fold requires a radix of at least two".into());
                }
                let (local, inline_bytes) = if let Expr::Name(name) = operand {
                    let local = lookup(scope, name)?;
                    if !matches!(local.ty, Ty::Slice { .. })
                        || local.ty.sequence_element() != Some(Element::Unsigned(8))
                        || local.proof_offset.is_some()
                        || name == "result"
                    {
                        return Err("radix_fold requires a named byte slice".into());
                    }
                    (local.id, None)
                } else {
                    let view = self.proof_sequence(operand, scope)?;
                    if view.old {
                        return Err("radix_fold requires a current inline byte field".into());
                    }
                    let inline_bytes = view.region_offset.zip(view.inline_bytes).ok_or(
                        "radix_fold requires a named byte slice or a private inline byte field",
                    )?;
                    (view.local, Some(inline_bytes))
                };

                let alphabet =
                    match alphabet {
                        Expr::Number(bias) => crate::proof::FoldAlphabet::Consecutive(*bias),
                        Expr::Name(name) if name == "ascii_hex" && *radix == 16 => {
                            crate::proof::FoldAlphabet::AsciiHex
                        }
                        Expr::Name(name) if name == "ascii_base64" && *radix == 64 => {
                            crate::proof::FoldAlphabet::AsciiBase64
                        }
                        _ => return Err(
                            "radix_fold requires a literal bias, ascii_hex with radix sixteen, or ascii_base64 with radix sixty-four"
                                .into(),
                        ),
                    };
                context.uses_indexed_reads = true;
                Predicate::RadixFold(Box::new(crate::proof::FoldSpec {
                    local,
                    inline_bytes,
                    start: self.proof_term(start, scope)?,
                    end: self.proof_term(end, scope)?,
                    initial: self.proof_term(initial, scope)?,
                    radix: *radix,
                    alphabet,
                    expected: self.proof_term(expected, scope)?,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["block_digest"] => {
                if scope.proof_model.is_some() {
                    return Err("block_digest requires a function clause or assertion".into());
                }
                let [
                    Expr::Name(operation),
                    output,
                    input,
                    seed,
                    width,
                    delimiter,
                    trailer,
                    scale,
                ] = args.as_slice()
                else {
                    return Err("block_digest expects a block operation, two byte windows, a seed, width, delimiter, trailer width, and scale".into());
                };
                let Expr::Array(words) = seed else {
                    return Err("block_digest requires a seed literal".into());
                };
                let [Expr::Number(bits), values @ ..] = words.as_slice() else {
                    return Err("missing seed width".into());
                };
                let bits: u8 = (*bits).try_into().map_err(|_| "invalid seed width")?;
                if !matches!(bits, 8 | 16 | 32 | 64) || values.is_empty() || values.len() > 8 {
                    return Err("invalid block_digest seed layout".into());
                }
                let seed = values
                    .iter()
                    .map(|value| match value {
                        Expr::Number(n) if bits == 64 || *n < (1_u64 << bits) => Ok(*n),
                        _ => Err("invalid block_digest seed word"),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let Expr::Number(width) = width else {
                    return Err("block width must be literal".into());
                };
                let Expr::Number(delimiter) = delimiter else {
                    return Err("delimiter must be literal".into());
                };
                let Expr::Number(trailer) = trailer else {
                    return Err("trailer width must be literal".into());
                };
                let Expr::Number(scale) = scale else {
                    return Err("length scale must be literal".into());
                };
                if *width == 0 || *delimiter > 255 || !(1..=8).contains(trailer) || *scale == 0 {
                    return Err("invalid block_digest layout".into());
                }
                let operation = if let Some(declarations) = &self.declaration_digests {
                    if !context.allow_result_match || self.ordinary.contains_key(operation.as_str())
                    {
                        return Err("block_digest requires an unambiguous private compressor in a declaration postcondition".into());
                    }
                    declarations.set(declarations.get() + 1);
                    crate::proof::BlockDigestOperation::Declaration(operation.clone())
                } else {
                    let local = self
                        .ordinary
                        .get(operation.as_str())
                        .copied()
                        .and_then(super::Callable::concrete)
                        .ok_or("block_digest requires a local operation")?;
                    crate::proof::BlockDigestOperation::Local(local)
                };
                let output = self.parse_byte_parts(output, scope, context)?;
                let input = self.parse_byte_parts(input, scope, context)?;
                if output.last.is_some() || input.last.is_some() {
                    return Err("block_digest requires two single byte windows".into());
                }
                context.uses_indexed_reads = true;
                Predicate::BlockDigest(Box::new(crate::proof::BlockDigestSpec {
                    config: crate::proof::BlockDigestConfig {
                        operation,
                        width: *width,
                        bits,
                        seed,
                        delimiter: *delimiter as u8,
                        trailer: *trailer as u8,
                        scale: *scale,
                    },
                    output: output.first,
                    input: input.first,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["computed_bytes"] => {
                let (role, operation, identity, output, input, summary) = match args.as_slice() {
                    [Expr::Field(role, operation), Expr::Array(identity), output, input] => {
                        (role, operation, identity, output, input, None)
                    }
                    [Expr::Field(role, operation), Expr::Array(identity), output, input,
                        Expr::Field(summary_role, summary_operation), Expr::Array(summary_identity)] => {
                        (role, operation, identity, output, input, Some((summary_role, summary_operation, summary_identity)))
                    }
                    _ => return Err("computed_bytes expects a pinned operation, two byte windows, and an optional pinned proof source".into()),
                };
                let model = scope
                    .proof_model
                    .ok_or("computed_bytes resolves its reference under a public contract")?;
                let Expr::Name(role) = role.as_ref() else {
                    return Err("expected the contract dependency name".into());
                };
                let binding = *self.model_dependencies[model]
                    .get(role.as_str())
                    .ok_or("computed_bytes requires a separately declared contract dependency")?;
                let approved = self.provider_definition_ids[binding].to_string();
                if identity.len() != approved.len() || !approved.bytes().zip(identity)
                    .all(|(character, literal)| matches!(literal, Expr::Number(value) if *value == u64::from(character)))
                {
                    return Err("computed_bytes reference definition differs from the public pin".into());
                }
                let mut members = self
                    .imports
                    .iter()
                    .filter_map(|(&(peer, name), call)| {
                        if name == operation
                            && self.provider_definition_ids[peer]
                                == self.provider_definition_ids[binding]
                        {
                            call.concrete()
                        } else {
                            None
                        }
                    })
                    .collect::<Vec<_>>();
                members.sort_unstable();
                let callee = *members
                    .first()
                    .ok_or("computed_bytes requires a named concrete contract operation")?;
                for id in members {
                    self.computed_references.borrow_mut().insert(id, callee);
                }
                let summary = summary.map(|(role, operation, identity)| {
                    let Expr::Name(role) = role.as_ref() else {
                        return Err("expected the proof source's dependency name");
                    };
                    let binding = *self.model_dependencies[model].get(role.as_str())
                        .ok_or("computed_bytes proof source must be a named dependency")?;
                    let approved = self.provider_definition_ids[binding].to_string();
                    if identity.len() != approved.len() || !approved.bytes().zip(identity)
                        .all(|(character, literal)| matches!(literal, Expr::Number(value) if *value == u64::from(character))) {
                        return Err("computed_bytes proof source differs from its public pin");
                    }
                    self.imports.get(&(binding, operation.as_str())).and_then(|call| call.concrete())
                        .ok_or("computed_bytes proof source must be a concrete contract operation")
                }).transpose()?;
                let output = self.parse_byte_parts(output, scope, context)?;
                let input = self.parse_byte_parts(input, scope, context)?;
                if output.last.is_some() || input.last.is_some() && summary.is_none() {
                    return Err("computed_bytes requires a single output window and a checked digest summary for concatenated input".into());
                }
                context.uses_indexed_reads = true;
                Predicate::ComputedBytes(Box::new(crate::proof::ComputedBytesSpec {
                    callee,
                    summary,
                    output: output.first,
                    input,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["block_history"] => {
                if (scope.proof_refinement != self.representation_scope
                    || scope.proof_refinement.is_none())
                    && (self.registry.definitions[self.definition].use_interface_types
                        || scope.proof_model.is_some())
                {
                    return Err("block_history requires a local function proof".into());
                }
                let [
                    Expr::Name(operation),
                    output,
                    seed,
                    transcript,
                    count,
                    width,
                    packing,
                ] = args.as_slice()
                else {
                    return Err("block_history requires a local operation, three sequences, count, block width and packing offset".into());
                };
                let callee = self
                    .ordinary
                    .get(operation.as_str())
                    .copied()
                    .and_then(super::Callable::concrete)
                    .ok_or("block_history requires a named local operation")?;
                let (seed, element) = match seed {
                    Expr::Name(name) => {
                        let seed = lookup(scope, name)?;
                        let element = match seed.ty {
                            Ty::Slice {
                                element: element @ Element::Unsigned(_),
                                mutable: false,
                            } => element,
                            Ty::Array {
                                element: element @ Element::Unsigned(_),
                                ..
                            } if !seed.mutable => element,
                            _ => {
                                return Err(
                                    "block_history requires immutable unsigned seed words".into()
                                );
                            }
                        };
                        (crate::proof::HistorySeed::Local(seed.id), element)
                    }
                    Expr::Array(items) => {
                        let [Expr::Number(width @ (8 | 16 | 32 | 64)), values @ ..] =
                            items.as_slice()
                        else {
                            return Err("literal history seed needs a word width and words".into());
                        };
                        if values.is_empty() || values.len() > 8 {
                            return Err("literal history seed requires one to eight words".into());
                        }
                        let values = values
                            .iter()
                            .map(|item| match item {
                                Expr::Number(value) if *value <= u64::MAX >> (64 - *width) => {
                                    Ok(*value)
                                }
                                _ => Err("literal history seed word exceeds its width"),
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        (
                            crate::proof::HistorySeed::Literal(values),
                            Element::Unsigned(*width as u8),
                        )
                    }
                    _ => {
                        return Err("block_history seed needs a named view or literal words".into());
                    }
                };
                let transcript = if let Expr::Name(name) = transcript {
                    let local = lookup(scope, name)?;
                    if local.ty
                        != (Ty::Slice {
                            element: Element::Unsigned(8),
                            mutable: false,
                        })
                    {
                        return Err(
                            "block_history requires an immutable byte slice or byte windows".into(),
                        );
                    }
                    crate::proof::HistoryTranscript::Whole(local.id)
                } else if let Expr::Call {
                    path,
                    type_arguments,
                    args,
                    ..
                } = transcript
                    && path == &["byte_pad"]
                    && type_arguments.is_empty()
                {
                    let [message, extent, delimiter, trailer_bytes, value] = args.as_slice() else {
                        return Err("byte_pad requires one message window, padded length, delimiter, trailer width, and trailer value".into());
                    };
                    let parts = self.parse_byte_parts(message, scope, context)?;
                    let Term::Constant(delimiter) = self.proof_term(delimiter, scope)? else {
                        return Err("byte_pad requires a literal byte delimiter".into());
                    };
                    let delimiter =
                        u8::try_from(delimiter).map_err(|_| "invalid byte_pad delimiter")?;
                    let Term::Constant(trailer_bytes) = self.proof_term(trailer_bytes, scope)?
                    else {
                        return Err("byte_pad requires a literal trailer width".into());
                    };
                    if parts.last.is_some() || !(1..=8).contains(&trailer_bytes) {
                        return Err("byte_pad requires one message window and a trailer width from one to eight".into());
                    }
                    crate::proof::HistoryTranscript::Padded(Box::new(
                        crate::proof::HistoryPaddingSpec {
                            message: parts.first,
                            padded_length: self.proof_term(extent, scope)?,
                            delimiter,
                            trailer_bytes: trailer_bytes as u8,
                            value: self.proof_term(value, scope)?,
                        },
                    ))
                } else {
                    crate::proof::HistoryTranscript::Windows(Box::new(
                        self.parse_byte_parts(transcript, scope, context)?,
                    ))
                };
                let Term::Constant(width) = self.proof_term(width, scope)? else {
                    return Err("block width must be constant".into());
                };
                let (packing, explicit_packing) = match packing {
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } if path == &["packed_bytes"]
                        && type_arguments.is_empty()
                        && args.len() == 1 =>
                    {
                        (&args[0], true)
                    }
                    _ => (packing, false),
                };
                let Term::Constant(packing) = self.proof_term(packing, scope)? else {
                    return Err("packing offset must be constant".into());
                };
                let packed = explicit_packing || packing != 0;
                let output_element = if packed {
                    Element::Unsigned(8)
                } else {
                    element
                };
                let (output, output_inline) = if let Expr::Name(name) = output {
                    let output = lookup(scope, name)?;
                    if !matches!(output.ty,
                        Ty::Slice { element, .. } | Ty::Array { element, .. } if element == output_element)
                    {
                        return Err("invalid block history output".into());
                    }
                    (output.id, None)
                } else {
                    let view = self.proof_sequence(output, scope)?;
                    if !packed || view.old {
                        return Err("block history inline output must be current and packed".into());
                    }
                    (
                        view.local,
                        Some(view.region_offset.zip(view.inline_bytes).ok_or(
                            "block history output requires a slice or an inline byte field",
                        )?),
                    )
                };
                if width <= 0 || packing < 0 {
                    return Err("invalid block history layout".into());
                }
                context.uses_indexed_reads = true;
                Predicate::BlockHistory(Box::new(crate::proof::BlockHistorySpec {
                    callee,
                    output,
                    output_inline,
                    seed,
                    transcript,
                    element,
                    count: self.proof_term(count, scope)?,
                    width,
                    packing: packed.then_some(packing),
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["same_sequence"] => {
                self.proof_byte_sequence_equality(args, scope, context)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["stable_file"] => {
                let [file] = args.as_slice() else {
                    return Err("stable_file needs a borrowed opaque resource".into());
                };
                Predicate::StableFile(self.stable_handle(file, scope)?.id)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["same_bytes"] => {
                let [destination, at, source, offset, count] = args.as_slice() else {
                    return Err(
                        "same_bytes requires two byte sequences, their offsets, and a count".into(),
                    );
                };
                let (at, offset, count) = (
                    self.proof_term(at, scope)?,
                    self.proof_term(offset, scope)?,
                    self.proof_term(count, scope)?,
                );
                context.uses_indexed_reads |=
                    at.contains_index() || offset.contains_index() || count.contains_index();
                Predicate::SameBytes {
                    destination: self.proof_sequence(destination, scope)?,
                    at,
                    source: self.proof_sequence(source, scope)?,
                    offset,
                    count,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && (path == &["same_elements"] || path == &["same_allocation"]) =>
            {
                let predicate = path[0].as_str();
                let [destination, source] = args.as_slice() else {
                    return Err(format!("{predicate} requires two typed storage operands").into());
                };
                let (destination, element) = self.proof_storage(predicate, destination, scope)?;
                let (source, source_element) = self.proof_storage(predicate, source, scope)?;
                if element != source_element {
                    return Err(
                        format!("{predicate} operands must have the same element type").into(),
                    );
                }
                context.uses_storage_contents = true;
                if predicate == "same_allocation" {
                    Predicate::SameAllocation {
                        destination,
                        source,
                        element,
                    }
                } else {
                    Predicate::SameElements {
                        destination,
                        source,
                        element,
                    }
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["stored_element"] => {
                let [owner, index, value] = args.as_slice() else {
                    return Err(
                        "stored_element requires typed storage, an index, and a typed value".into(),
                    );
                };
                let (storage, ty) =
                    self.proof_element_value_place("stored_element", owner, scope)?;
                let Ty::Storage { element } = ty else {
                    return Err("stored_element requires typed storage".into());
                };
                let (value, ty) = self.proof_element_value_place("stored_element", value, scope)?;
                if ty != element.ty() {
                    return Err(
                        "stored_element requires an operand of the storage element type".into(),
                    );
                }
                let index = self.proof_term(index, scope)?;
                context.uses_storage_contents = true;
                context.uses_stored_elements = true;
                context.uses_indexed_reads |= !element.owned() || index.contains_index();
                Predicate::StoredElement {
                    storage,
                    index,
                    value,
                    element,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["same_element_value"] => {
                let [left, right] = args.as_slice() else {
                    return Err("same_element_value requires two typed values".into());
                };
                if let Some(equality) =
                    self.proof_indexed_copy_equality(left, right, scope, context)?
                {
                    return Ok(equality);
                }
                let (left, left_ty) =
                    self.proof_element_value_place("same_element_value", left, scope)?;
                let (right, right_ty) =
                    self.proof_element_value_place("same_element_value", right, scope)?;
                if left_ty != right_ty {
                    return Err(
                        "same_element_value requires operands of the same element type".into(),
                    );
                }
                let element = self.types.resolved_storage_element(left_ty)?;
                context.uses_storage_contents = true;
                context.uses_stored_elements = true;
                Predicate::SameElementValue {
                    left,
                    right,
                    element,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["same_elements_range"] => {
                let [destination, source, start, count] = args.as_slice() else {
                    return Err(
                        "same_elements_range requires two typed owners or slices, start, and count"
                            .into(),
                    );
                };
                let predicate = "same_elements_range";
                let (destination, element) =
                    self.proof_storage_place(predicate, destination, scope, true)?;
                let (source, source_element) =
                    self.proof_storage_place(predicate, source, scope, true)?;
                if element != source_element {
                    return Err("same_elements_range requires matching element types".into());
                }
                context.uses_storage_contents = true;
                context.uses_indexed_reads |= !element.owned();
                Predicate::SameElementsRange {
                    destination,
                    source,
                    start: self.proof_term(start, scope)?,
                    count: self.proof_term(count, scope)?,
                    element,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["mapped_elements"] => {
                if scope.proof_model.is_some() || self.representation_scope.is_some() {
                    return Err("mapped_elements requires an ordinary function proof".into());
                }
                let [
                    destination,
                    source,
                    start,
                    count,
                    Expr::Name(operation),
                    arguments @ ..,
                ] = args.as_slice()
                else {
                    return Err("mapped_elements requires two sequences, start, count, and a scalar function".into());
                };
                let (destination, element) =
                    self.proof_storage_place("mapped_elements", destination, scope, true)?;
                let (source, source_element) =
                    self.proof_storage_place("mapped_elements", source, scope, true)?;
                let Some(function) = self
                    .ordinary
                    .get(operation.as_str())
                    .copied()
                    .and_then(super::Callable::concrete)
                else {
                    return Err("mapped_elements requires a named scalar function".into());
                };
                let definition = &self.registry.definitions[function];
                let signature = &definition.signature;
                let ty = element.ty();
                if element != source_element
                    || ty.integer_bits().is_none()
                    || signature.args.len() != arguments.len() + 1
                    || !signature.args.iter().all(|arg| *arg == ty)
                    || signature.result != ty
                    || Some(function) == self.entry
                    || definition.provider.is_some()
                    || signature.stdin
                    || signature.stdout
                    || signature.stderr
                    || signature.host_io
                    || signature.preserves_stdout
                    || signature.has_requirements
                    || !definition.interface.terminates
                {
                    return Err("mapped_elements requires a total effect-free function over the sequence's integer element type".into());
                }
                context.uses_storage_contents = true;
                context.uses_mapped_elements = true;
                context.uses_indexed_reads = true;
                Predicate::MappedElements(MapSpec {
                    destination,
                    source,
                    start: self.proof_term_inner(start, scope, context)?,
                    count: self.proof_term_inner(count, scope, context)?,
                    function,
                    arguments: arguments
                        .iter()
                        .map(|arg| self.proof_term_inner(arg, scope, context))
                        .collect::<Check<_>>()?,
                    element,
                })
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if matches!(name.as_str(),
                    "permuted_pairs" | "transposed_pairs" | "permuted_elements" | "transposed_elements"))
                && self.resolve_model(path, scope).is_err() =>
            {
                let single = matches!(
                    path[0].as_str(),
                    "permuted_elements" | "transposed_elements"
                );
                let swapping =
                    matches!(path[0].as_str(), "transposed_pairs" | "transposed_elements");
                if scope.proof_model.is_some() || swapping && !context.allow_frames {
                    return Err("a transposition requires a direct guarantee or assertion".into());
                }
                let (keys, values, endpoints) = match (single, swapping, args.as_slice()) {
                    (true, false, [Expr::Name(values)]) => (None, values, None),
                    (true, true, [Expr::Name(values), first, second]) => {
                        (None, values, Some([first, second]))
                    }
                    (false, false, [Expr::Name(keys), Expr::Name(values)]) => {
                        (Some(keys), values, None)
                    }
                    (false, true, [Expr::Name(keys), Expr::Name(values), first, second]) => {
                        (Some(keys), values, Some([first, second]))
                    }
                    _ => return Err(
                        "expected mutable slice parameters and transposition endpoints for a swap"
                            .into(),
                    ),
                };
                let swap = endpoints
                    .map(|[first, second]| -> Check<_> {
                        Ok([
                            self.proof_term(first, scope)?,
                            self.proof_term(second, scope)?,
                        ])
                    })
                    .transpose()?;
                let values = lookup(scope, values)?;
                let Ty::Slice {
                    element: value_element,
                    mutable: true,
                } = values.ty
                else {
                    return Err("permutations require a mutable payload slice parameter".into());
                };
                if values.id >= self.signature.args.len() {
                    return Err("permutations require a payload slice parameter".into());
                }
                let keys = keys
                    .map(|keys| -> Check<_> {
                        let keys = lookup(scope, keys)?;
                        if keys.id >= self.signature.args.len()
                            || keys.ty
                                != (Ty::Slice {
                                    element: Element::Unsigned(64),
                                    mutable: true,
                                })
                        {
                            return Err(
                                "paired permutations require a mutable UInt64 key slice parameter"
                                    .into(),
                            );
                        }
                        Ok(keys.id)
                    })
                    .transpose()?;
                let value_fields = match value_element {
                    Element::Unsigned(_) => Vec::new(),
                    Element::Record {
                        words: words @ 1..=8,
                        ..
                    } => {
                        let mut fields = self
                            .types
                            .record(value_element.ty())?
                            .values()
                            .map(|field| (field.offset, field.ty))
                            .collect::<Vec<_>>();
                        fields.sort_unstable_by_key(|&(offset, _)| offset);
                        if fields.len() != usize::from(words)
                            || fields.is_empty()
                            || fields.iter().enumerate().any(|(lane, &(offset, ty))| {
                                lane != offset || ty.integer_bits().is_none()
                            })
                        {
                            return Err("permuted records require only flat integer fields".into());
                        }
                        fields
                    }
                    _ => {
                        return Err(
                            "permuted elements require an unsigned scalar or a flat integer record"
                                .into(),
                        );
                    }
                };
                context.uses_indexed_reads = true;
                Predicate::Pairs(Box::new(PairSpec {
                    keys,
                    values: values.id,
                    value_element,
                    value_fields,
                    swap,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if name == "paired_sum" || name == "paired_sum_at")
                && self.resolve_model(path, scope).is_err() =>
            {
                let (keys, values, field, bound, total, witness) = match args.as_slice() {
                    [
                        Expr::Name(keys),
                        Expr::Name(values),
                        Expr::Name(field),
                        bound,
                        total,
                    ] if path[0] == "paired_sum" => (keys, values, field, bound, total, None),
                    [
                        Expr::Name(keys),
                        Expr::Name(values),
                        Expr::Name(field),
                        bound,
                        total,
                        witness,
                    ] if path[0] == "paired_sum_at" && context.allow_instantiation => (
                        keys,
                        values,
                        field,
                        bound,
                        total,
                        Some(self.proof_term(witness, scope)?),
                    ),
                    _ => {
                        return Err(
                            "expected paired views, integer field, prefix bound, and total".into(),
                        );
                    }
                };
                if scope.proof_model.is_some() {
                    return Err("paired_sum requires concrete checked sequence places".into());
                }
                let keys = lookup(scope, keys)?;
                let values = lookup(scope, values)?;
                if scope
                    .get("result")
                    .is_some_and(|result| result.id == keys.id || result.id == values.id)
                {
                    return Err("paired_sum requires current named operands".into());
                }
                let element = |ty: Ty| match ty {
                    Ty::Slice { element, .. } | Ty::Storage { element } => Some(element),
                    _ => None,
                };
                if keys.proof_offset.is_some()
                    || values.proof_offset.is_some()
                    || element(keys.ty) != Some(Element::Unsigned(64))
                {
                    return Err(
                        "paired_sum requires a named UInt64 sequence and a record sequence".into(),
                    );
                }
                let Some(Element::Record {
                    id,
                    words: words @ 1..=8,
                }) = element(values.ty)
                else {
                    return Err("paired_sum requires a copyable record sequence".into());
                };
                let record = Ty::Aggregate { id, words };
                let fields = self.types.record(record)?;
                let field = fields
                    .get(field.as_str())
                    .filter(|field| matches!(field.ty, Ty::Unsigned(_)))
                    .ok_or("paired_sum field must name an unsigned integer field")?;
                context.uses_indexed_reads = true;
                context.uses_storage_contents = true;
                Predicate::PairSum(Box::new(PairSumSpec {
                    keys: keys.id,
                    values: values.id,
                    record: Element::Record { id, words },
                    field: (field.offset, field.ty),
                    bound: self.proof_term(bound, scope)?,
                    total: self.proof_term(total, scope)?,
                    witness,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["same_elements_except"] => {
                if !context.allow_frames || scope.proof_model.is_some() {
                    return Err(
                        "same_elements_except is supported in postconditions and assertions".into(),
                    );
                }
                let (name, index, second) = match args.as_slice() {
                    [Expr::Name(name), index] => (name, index, None),
                    [Expr::Name(name), index, second] => (name, index, Some(second)),
                    _ => return Err(
                        "same_elements_except requires a slice parameter and one or two indices"
                            .into(),
                    ),
                };
                let local = lookup(scope, name)?;
                let Ty::Slice {
                    element,
                    mutable: true,
                } = local.ty
                else {
                    return Err("same_elements_except requires a mutable slice parameter".into());
                };
                if local.id >= self.signature.args.len() || element.owned() {
                    return Err("same_elements_except requires a mutable slice parameter with copyable elements".into());
                }
                context.uses_indexed_reads = true;
                Predicate::SameElementsExcept {
                    local: local.id,
                    index: self.proof_term(index, scope)?,
                    second: second
                        .map(|term| self.proof_term(term, scope))
                        .transpose()?,
                    element,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["unchanged"] => {
                if !context.allow_frames || scope.proof_model.is_some() {
                    return Err("unchanged is supported in postconditions and assertions".into());
                }
                let [Expr::Name(name)] = args.as_slice() else {
                    return Err("unchanged requires one borrowed parameter".into());
                };
                let local = lookup(scope, name)?;
                if local.id >= self.signature.args.len()
                    || !matches!(
                        local.ty,
                        Ty::Slice { mutable: true, .. } | Ty::RecordRef { mutable: true, .. }
                    )
                {
                    return Err("unchanged requires a mutable slice or record parameter".into());
                }
                Predicate::Unchanged(local.id)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() && path == &["old"] => {
                if scope.proof_model.is_some() {
                    return Err("old belongs at the use site of a model predicate".into());
                }
                let [value] = args.as_slice() else {
                    return Err("old requires one proof predicate".into());
                };
                Predicate::Old(Box::new(self.elaborate_proof_predicate(
                    value,
                    &scope.entry_snapshot(),
                    context,
                )?))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() => {
                self.elaborate_model_call(path, args, scope, context)?
            }
            Expr::Match { value, arms } if scope.proof_model.is_none() => {
                self.proof_result_match(value, arms, scope, context)?
            }
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                context.conditionals = context
                    .conditionals
                    .checked_sub(1)
                    .ok_or("proof conditional count exceeds checker capacity")?;
                let otherwise = else_block
                    .as_ref()
                    .ok_or("proof conditional requires an else branch")?;
                let yes =
                    self.elaborate_proof_predicate(proof_branch(then_block)?, scope, context)?;
                let no =
                    self.elaborate_proof_predicate(proof_branch(otherwise)?, scope, context)?;
                Predicate::Conditional {
                    condition: Box::new(self.elaborate_proof_predicate(condition, scope, context)?),
                    then_predicate: Box::new(yes),
                    else_predicate: Box::new(no),
                }
            }
            Expr::Binary(op @ (Op::And | Op::Or), left, right, ..) => {
                let left = Box::new(self.elaborate_proof_predicate(left, scope, context)?);
                let right = Box::new(self.elaborate_proof_predicate(right, scope, context)?);
                if *op == Op::And {
                    Predicate::And(left, right)
                } else {
                    Predicate::Or(left, right)
                }
            }
            Expr::Binary(op, left, right, ..) => {
                let comparison = match op {
                    Op::Equal => Comparison::Equal,
                    Op::NotEqual => Comparison::NotEqual,
                    Op::Less => Comparison::Less,
                    Op::LessEqual => Comparison::LessEqual,
                    Op::Greater => Comparison::Greater,
                    Op::GreaterEqual => Comparison::GreaterEqual,
                    _ => return Err("expected a comparison in the proof clause".into()),
                };
                if matches!(comparison, Comparison::Equal | Comparison::NotEqual)
                    && let Some(predicate) =
                        self.proof_result_error_comparison(left, right, scope, comparison)
                {
                    return Ok(predicate);
                }
                if matches!(comparison, Comparison::Equal | Comparison::NotEqual)
                    && let Some((left, right, ty)) =
                        self.proof_typed_equality(left, right, scope, context)?
                {
                    let indexed = left.contains_index() || right.contains_index();
                    if indexed || ty != Ty::Bool {
                        context.uses_indexed_reads |= indexed;
                        return Ok(Self::proof_equality_comparison(comparison, left, right, ty));
                    }
                }
                match (
                    self.proof_term_inner(left, scope, context),
                    self.proof_term_inner(right, scope, context),
                ) {
                    (Ok(left), Ok(right)) => {
                        if left.is_lex_rank() != right.is_lex_rank() {
                            return Err(
                                "lexical ranks can only be compared with lexical ranks".into()
                            );
                        }
                        context.uses_indexed_reads |=
                            left.contains_index() || right.contains_index();
                        Predicate::Compare(comparison, left, right)
                    }
                    _ if matches!(comparison, Comparison::Equal | Comparison::NotEqual) => {
                        let left = Box::new(self.elaborate_proof_predicate(left, scope, context)?);
                        let right =
                            Box::new(self.elaborate_proof_predicate(right, scope, context)?);
                        Predicate::EqualBool(left, right, comparison == Comparison::Equal)
                    }
                    (Err(error), _) | (_, Err(error)) => return Err(error),
                }
            }
            _ => return Err("unsupported proof predicate".into()),
        };
        Ok(predicate)
    }

    fn proof_result_error_comparison(
        &self,
        result: &Expr,
        value: &Expr,
        scope: &Scope<'a>,
        comparison: Comparison,
    ) -> Option<Predicate> {
        let Expr::Name(result) = result else {
            return None;
        };
        let local = scope.get(result.as_str())?;
        if result != "result" || scope.proof_result != Some(local.id) {
            return None;
        }
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = value
        else {
            return None;
        };
        if path != &["Error"] || !type_arguments.is_empty() {
            return None;
        }
        let [variant] = args.as_slice() else {
            return None;
        };
        let variant = match variant {
            Expr::Name(name) => name,
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path.len() == 1 && type_arguments.is_empty() && args.is_empty() => &path[0],
            _ => return None,
        };
        if scope.contains_key(variant.as_str()) || self.types.constant(variant).is_some() {
            return None;
        }
        let (_, error_ty) = self.types.result_payloads(local.ty)?;
        let error_variants = self.types.tags(error_ty).ok()?;
        if error_variants.iter().any(|tag| !tag.fields.is_empty()) {
            return None;
        }
        let expected = error_variants.iter().find(|tag| tag.name == variant)?;
        let [success, error] = self.types.tags(local.ty).ok()? else {
            return None;
        };
        let [field] = error.fields.as_slice() else {
            return None;
        };
        // The enum payload is an ordinal in the active Error arm.
        let payload = Predicate::Compare(
            comparison,
            Term::Field {
                local: local.id,
                offset: field.offset,
                ty: Ty::Unsigned(64),
            },
            Term::Constant(i128::from(expected.index)),
        );
        Some(Predicate::ResultMatch {
            local: local.id,
            offset: 0,
            check_tag: false,
            arms: vec![
                (
                    success.index,
                    Predicate::Truth(comparison == Comparison::NotEqual),
                ),
                (error.index, payload),
            ],
        })
    }

    fn proof_result_match(
        &self,
        value: &Expr,
        arms: &'a [(Pattern, Block)],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        let error = "proof match requires a tagged result or result field of a postcondition";
        if !context.allow_result_match {
            return Err(error.into());
        }
        let mut base = value;
        while let Expr::Field(parent, _) | Expr::Length(parent) = base {
            base = parent;
        }
        let Expr::Name(name) = base else {
            return Err(error.into());
        };
        let (result, subject) = self.record_place(value, scope)?;
        if (name != "result" && result.proof_offset.is_none())
            || result.ty.record_pointee().is_some()
        {
            return Err(error.into());
        }
        let offset = subject.offset;
        let tags = self.types.tags(subject.ty)?;
        context.conditionals = context
            .conditionals
            .checked_sub(tags.len())
            .ok_or("proof match exceeds checker capacity")?;
        let mut seen = std::collections::BTreeSet::new();
        let mut lowered = Vec::new();
        for (pattern, body) in arms {
            let (name, bindings) = pattern.parts();
            let tag = tags.iter().find(|tag| tag.name == name).ok_or_else(|| {
                format!("proof match variant {name} does not belong to this type")
            })?;
            if !seen.insert(tag.index) || tag.fields.len() != bindings.len() {
                return Err(format!("invalid proof match arm for {name}").into());
            }
            let mut bound = std::collections::BTreeSet::new();
            let mut scope = scope.clone();
            for (binding, field) in bindings.into_iter().zip(&tag.fields) {
                if let Some(binding) = binding {
                    if !bound.insert(binding) {
                        return Err(format!("duplicate proof match binding {binding}").into());
                    }
                    scope.insert(
                        binding,
                        Local {
                            id: result.id,
                            ty: field.ty,
                            mutable: false,
                            proof_offset: Some(offset + field.offset),
                            proof_entry: false,
                        },
                    );
                }
            }
            let predicate = self.elaborate_proof_predicate(proof_branch(body)?, &scope, context)?;
            lowered.push((tag.index, predicate));
        }
        if let Some(tag) = tags.iter().find(|tag| !seen.contains(&tag.index)) {
            return Err(format!("non-exhaustive proof match is missing {}", tag.name).into());
        }
        Ok(Predicate::ResultMatch {
            local: result.id,
            offset,
            check_tag: result.proof_offset.is_some() && matches!(value, Expr::Name(_)),
            arms: lowered,
        })
    }
}

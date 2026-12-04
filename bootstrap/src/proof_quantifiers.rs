// Copyright Bret Taylor

use super::{Builder, Check, Local, PredicateContext, ProofClause, Scope, proof_branch};
use crate::{
    ir::Ty,
    proof::{
        Comparison, FoldAlphabet, FoldPrefixSpec, Predicate, PrefixMaskSpec, PrefixProjection,
        PrefixRhs, PrefixSpec, Term,
    },
    proof::{RowFieldSpec, RowPrefixSpec, RowRelationSpec, RowWindowSpec},
    syntax::{Expr, Op},
};

// The lexical binding exists only while elaborating the affine body. Every
// occurrence is substituted before handing the predicate to the checker.
const BOUND_INDEX: usize = usize::MAX;

impl<'a> Builder<'a, '_> {
    pub(super) fn proof_bounded_claim(
        &self,
        form: &str,
        args: &'a [Expr],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        if form == "instantiate" && context.quantified_slots != 0
            || super::quantified::uses_compositional_quantifiers(self, scope, form, args)
        {
            return self.compositional_quantifiers(form, args, scope, context);
        }
        let (binder, end, body, witness) = match (form, args) {
            ("forall", [Expr::Name(binder), end, body]) => (binder, end, body, None),
            ("instantiate", [Expr::Name(binder), end, body, witness]) => {
                if !context.allow_instantiation {
                    return Err("instantiate is supported only in proof assertions".into());
                }
                (binder, end, body, Some(witness))
            }
            ("exists", [Expr::Name(binder), end, body, witness]) => {
                (binder, end, body, Some(witness))
            }
            _ => {
                return Err(format!(
                    "{form} requires an index name, bound, predicate, and a witness for exists or instantiate"
                ).into());
            }
        };
        if scope.contains_key(binder)
            || scope.proof_model.is_none() && self.types.constant(binder).is_some()
            || matches!(
                binder.as_str(),
                "_" | "result"
                    | "old"
                    | "to_natural"
                    | "unchanged"
                    | "same_bytes"
                    | "same_elements"
                    | "same_elements_range"
                    | "mapped_elements"
                    | "same_elements_except"
                    | "same_allocation"
                    | "forall"
                    | "instantiate"
                    | "exists"
            )
        {
            return Err("bounded proof index must use a fresh name".into());
        }
        let end = substitute_term(&self.proof_term(end, scope)?, None, false)?;
        let witness = witness
            .map(|source| substitute_term(&self.proof_term(source, scope)?, None, false))
            .transpose()?;
        if let (Some(steps), Some(witness)) = (self.caller_steps, &witness) {
            steps.witness(form == "exists", &end, witness);
        }
        let mut body_scope = scope.clone();
        body_scope.insert(
            binder,
            Local {
                id: BOUND_INDEX,
                ty: Ty::Unsigned(64),
                mutable: false,
                proof_offset: None,
                proof_entry: false,
            },
        );
        let zero = Term::Constant(0);
        if form == "exists" {
            let witness = witness.ok_or("exists requires a witness")?;
            let old_point = matches!(body, Expr::Binary(_, left, ..)
                if matches!(left.as_ref(), Expr::Call { path, .. } if path == &["old"]));
            if old_point && let Some(prefix) = self.proof_prefix(body, &body_scope, true)? {
                context.uses_indexed_reads = true;
                let storage = prefix
                    .operand
                    .storage_offset
                    .map(|field| {
                        prefix
                            .operand
                            .projection
                            .element()
                            .map(|element| (field, element))
                    })
                    .transpose()?;
                let point = Term::EntryIndex {
                    storage,
                    local: prefix.operand.local,
                    index: Box::new(witness.clone()),
                    projection: prefix.operand.projection,
                };
                let length = match prefix.operand.storage_offset {
                    Some(offset) => Term::Field {
                        local: prefix.operand.local,
                        offset: offset + 1,
                        ty: Ty::Unsigned(64),
                    },
                    None => Term::Length(prefix.operand.local),
                };
                let extent = Term::Old(Box::new(length));
                let rhs = match prefix.rhs {
                    PrefixRhs::Fixed(term) => term,
                    PrefixRhs::Index => witness.clone(),
                    PrefixRhs::Adjacent | PrefixRhs::HeapChild(_) | PrefixRhs::Lookup { .. } => {
                        return Err("entry witness cannot use a two-point sequence claim".into());
                    }
                };
                let operand_type = if matches!(
                    prefix.operand.projection,
                    PrefixProjection::Record { ty: Ty::Bool, .. }
                ) {
                    Ty::Bool
                } else {
                    Ty::Unsigned(64)
                };
                return Ok(Predicate::And(
                    Box::new(index_bounds(&end, &witness)),
                    Box::new(Predicate::And(
                        Box::new(Predicate::Compare(Comparison::Less, witness, extent)),
                        Box::new(Self::proof_equality_comparison(
                            prefix.comparison,
                            point,
                            rhs,
                            operand_type,
                        )),
                    )),
                ));
            }
            let instance = self.index_claim_at(body, &body_scope, &witness, true)?;
            context.uses_indexed_reads |= instance.needs_path_evaluation();
            return Ok(Predicate::And(
                Box::new(index_bounds(&end, &witness)),
                Box::new(instance),
            ));
        }
        if let Some(relation) = self.proof_row_relation(body, &body_scope)? {
            context.uses_indexed_reads = true;
            return Ok(Predicate::RowPrefix(Box::new(RowPrefixSpec {
                bound: end,
                witness,
                relation,
            })));
        }
        if has_radix_fold(body) {
            let typed = self.elaborate_proof_predicate(body, &body_scope, context)?;
            let spec = if let Predicate::RadixFold(fold) = &typed {
                if fold.inline_bytes.is_some() {
                    return Err("fixed radix rows require a byte slice".into());
                }
                fixed_radix_prefix(fold, end, witness, &self.locals)
                    .ok_or("bounded fixed radix fold requires a contiguous window and a same-rank unsigned element")?
            } else {
                framed_radix_prefix(&typed, end, witness)
                    .ok_or("bounded radix record requires its width bounds, exact digit fold and separator, and canonical first digit")?
            };
            context.uses_indexed_reads = true;
            return Ok(Predicate::FoldPrefix(Box::new(spec)));
        }
        let (body, mask) = self.adjacent_mask(body, &body_scope)?;
        let domain = self.heap_edge_domain(body, &body_scope)?;
        if let Some(prefix) = self.proof_prefix(domain.claim, &body_scope, false)? {
            if (domain.lower.is_some() || domain.excluded.is_some())
                && !matches!(prefix.rhs, PrefixRhs::HeapChild(_))
            {
                return Err("a guarded index domain requires a heap edge comparison".into());
            }
            if mask.is_some()
                && (!matches!(prefix.rhs, PrefixRhs::Adjacent)
                    || !matches!(prefix.operand.projection, PrefixProjection::LexRank { .. }))
            {
                return Err("an adjacent record mask requires adjacent lexical rank order".into());
            }
            context.uses_indexed_reads = true;
            return Ok(Predicate::SequencePrefix(Box::new(PrefixSpec {
                local: prefix.operand.local,
                storage_offset: prefix.operand.storage_offset,
                entry: prefix.operand.entry,
                bound: end,
                shift: prefix.operand.shift.map(Box::new),
                projection: prefix.operand.projection,
                comparison: prefix.comparison,
                rhs: prefix.rhs,
                lower: domain.lower,
                excluded: domain.excluded,
                mask,
                witness,
            })));
        }
        if mask.is_some() {
            return Err("a masked adjacent clause requires a sequence universal".into());
        }
        let last = Term::Subtract(Box::new(end.clone()), Box::new(Term::Constant(1)));
        let endpoints = match (
            self.index_claim_at(body, &body_scope, &zero, false),
            self.index_claim_at(body, &body_scope, &last, false),
        ) {
            (Ok(first), Ok(last)) => Predicate::And(Box::new(first), Box::new(last)),
            // The source form has a quantified meaning even when it does not
            // fit the original two-endpoint affine optimization.
            _ => return self.compositional_quantifiers(form, args, scope, context),
        };
        context.conditionals = context
            .conditionals
            .checked_sub(1)
            .ok_or("proof conditional count exceeds checker capacity")?;
        let universal = Predicate::Conditional {
            condition: Box::new(Predicate::Compare(Comparison::Greater, end.clone(), zero)),
            then_predicate: Box::new(endpoints),
            else_predicate: Box::new(Predicate::Truth(true)),
        };
        let Some(witness) = witness else {
            return Ok(universal);
        };
        Ok(Predicate::And(
            Box::new(index_bounds(&end, &witness)),
            Box::new(Predicate::And(
                Box::new(universal),
                Box::new(self.index_claim_at(body, &body_scope, &witness, false)?),
            )),
        ))
    }

    fn proof_row_relation(
        &self,
        body: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<Option<RowRelationSpec>> {
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = body
            && path == &["same_bytes"]
            && type_arguments.is_empty()
        {
            let [destination, at, source, offset, count] = args.as_slice() else {
                return Err("quantified same_bytes requires five arguments".into());
            };
            let destination = self.proof_row_window(destination, at, scope)?;
            let source = self.proof_row_window(source, offset, scope)?;
            let count = self
                .proof_row_field(count, scope)?
                .ok_or("quantified same_bytes count must select an unsigned row field")?;
            return Ok(Some(RowRelationSpec::Bytes {
                destination,
                source: Box::new(source),
                count,
            }));
        }
        let Expr::Binary(Op::Equal, left, right, ..) = body else {
            return Ok(None);
        };
        let Some(left) = self.proof_row_field(left, scope)? else {
            return Ok(None);
        };
        let Some(right) = self.proof_row_field(right, scope)? else {
            return Ok(None);
        };
        Ok(Some(RowRelationSpec::Equal { left, right }))
    }

    fn proof_row_window(
        &self,
        bytes: &'a Expr,
        at: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<RowWindowSpec> {
        let at = self
            .proof_row_field(at, scope)?
            .ok_or("quantified same_bytes offset must select an unsigned row field")?;
        let (sequence, extent) = match bytes {
            Expr::SliceRange { base, start, end } if matches!(start.as_ref(), Expr::Number(0)) => {
                let extent = substitute_term(&self.proof_term(end, scope)?, None, false)?;
                (self.proof_sequence(base, scope)?, Some(Box::new(extent)))
            }
            _ => (self.proof_sequence(bytes, scope)?, None),
        };
        Ok(RowWindowSpec {
            sequence,
            extent,
            at,
        })
    }

    fn proof_row_field(&self, source: &'a Expr, scope: &Scope<'a>) -> Check<Option<RowFieldSpec>> {
        fn simple_index(expr: &Expr) -> bool {
            matches!(expr, Expr::Name(_) | Expr::Binary(Op::Add, ..))
        }

        let entry = if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["old"]
            && type_arguments.is_empty()
        {
            let [field] = args.as_slice() else {
                return Ok(None);
            };
            field
        } else {
            source
        };
        if !matches!(entry, Expr::Field(indexed, _) if
            matches!(indexed.as_ref(), Expr::Index(_, index) if simple_index(index)))
        {
            return Ok(None);
        }
        let Some(operand) = self.proof_prefix_operand(source, scope, None)? else {
            return Ok(None);
        };
        if !matches!(
            operand.projection,
            PrefixProjection::Record {
                ty: Ty::Unsigned(_),
                ..
            }
        ) {
            return Ok(None);
        }
        if operand.entry && operand.local >= self.signature.args.len() {
            return Err("old quantified row fields require a direct input sequence".into());
        }
        Ok(Some(RowFieldSpec {
            local: operand.local,
            storage_offset: operand.storage_offset,
            entry: operand.entry,
            shift: operand.shift.map(Box::new),
            projection: operand.projection,
        }))
    }

    fn adjacent_mask(
        &self,
        body: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<(&'a Expr, Option<PrefixMaskSpec>)> {
        let Expr::If {
            condition,
            then_block,
            else_block: Some(otherwise),
        } = body
        else {
            return Ok((body, None));
        };
        let Expr::Binary(Op::Equal, first, next, ..) = condition.as_ref() else {
            return Ok((body, None));
        };
        if !matches!(proof_branch(otherwise)?, Expr::Bool(true)) {
            return Ok((body, None));
        }
        let claim = proof_branch(then_block)?;
        let Expr::Binary(Op::LessEqual | Op::GreaterEqual, rank, ..) = claim else {
            return Ok((body, None));
        };
        if !matches!(rank.as_ref(), Expr::Call { path, .. } if path == &["lex_rank"]) {
            return Ok((body, None));
        }
        let Expr::Field(indexed, _) = first.as_ref() else {
            return Ok((body, None));
        };
        let Expr::Index(view, _) = indexed.as_ref() else {
            return Ok((body, None));
        };
        let Expr::Name(name) = view.as_ref() else {
            return Ok((body, None));
        };
        if !scope.get(name).is_some_and(|place| {
            matches!(
                place.ty,
                Ty::Slice { mutable: false, .. } | Ty::Storage { .. }
            )
        }) {
            return Ok((body, None));
        }
        let (Ok(Some(first)), Ok(Some(next))) = (
            self.proof_prefix_operand(first, scope, None),
            self.proof_prefix_operand(next, scope, None),
        ) else {
            return Ok((body, None));
        };
        if first.local != next.local
            || first.storage_offset.is_some()
            || next.storage_offset.is_some()
            || first.entry
            || next.entry
            || first.projection != next.projection
            || !matches!(first.projection, PrefixProjection::Record { .. })
            || !adjacent_starts(first.shift.as_ref(), next.shift.as_ref())
        {
            return Ok((body, None));
        }
        Ok((
            claim,
            Some(PrefixMaskSpec {
                local: first.local,
                shift: first.shift.map(Box::new),
                projection: first.projection,
            }),
        ))
    }

    fn heap_edge_domain(&self, body: &'a Expr, scope: &Scope<'a>) -> Check<HeapEdgeDomain<'a>> {
        let unrestricted = HeapEdgeDomain {
            claim: body,
            lower: None,
            excluded: None,
        };
        let Expr::If {
            condition,
            then_block,
            else_block: Some(otherwise),
        } = body
        else {
            return Ok(unrestricted);
        };
        if !matches!(proof_branch(otherwise)?, Expr::Bool(true)) {
            return Ok(unrestricted);
        }
        let (floor, exclusion) = match condition.as_ref() {
            Expr::Binary(Op::And, floor, exclusion, ..) => {
                (Some(floor.as_ref()), Some(exclusion.as_ref()))
            }
            floor @ Expr::Binary(Op::GreaterEqual, ..) => (Some(floor), None),
            exclusion @ Expr::Binary(Op::NotEqual, ..) => (None, Some(exclusion)),
            _ => return Ok(unrestricted),
        };
        let lower = if let Some(Expr::Binary(Op::GreaterEqual, left, right, ..)) = floor {
            if !matches!(self.proof_term(left, scope)?, Term::Local(BOUND_INDEX)) {
                return Ok(unrestricted);
            }
            let lower = self.proof_term(right, scope)?;
            let lower = substitute_term(&lower, None, false)
                .map_err(|_| "heap window lower bound must be independent of its parent")?;
            Some(Box::new(lower))
        } else if floor.is_some() {
            return Ok(unrestricted);
        } else {
            None
        };
        let excluded = if let Some(Expr::Binary(Op::NotEqual, left, right, ..)) = exclusion {
            let term = match (
                self.proof_term(left, scope)?,
                self.proof_term(right, scope)?,
            ) {
                (Term::Local(BOUND_INDEX), term) | (term, Term::Local(BOUND_INDEX)) => term,
                _ => return Ok(unrestricted),
            };
            Some(Box::new(substitute_term(&term, None, false)?))
        } else if exclusion.is_some() {
            return Ok(unrestricted);
        } else {
            None
        };
        Ok(HeapEdgeDomain {
            claim: proof_branch(then_block)?,
            lower,
            excluded,
        })
    }

    fn proof_prefix(
        &self,
        body: &'a Expr,
        scope: &Scope<'a>,
        point_witness: bool,
    ) -> Check<Option<PrefixBody>> {
        let Expr::Binary(operator, left, right, ..) = body else {
            return Ok(None);
        };
        let comparison = match operator {
            Op::Equal => Comparison::Equal,
            Op::NotEqual => Comparison::NotEqual,
            Op::Less => Comparison::Less,
            Op::LessEqual => Comparison::LessEqual,
            Op::Greater => Comparison::Greater,
            Op::GreaterEqual => Comparison::GreaterEqual,
            _ => return Ok(None),
        };
        let typed_equality = if matches!(comparison, Comparison::Equal | Comparison::NotEqual) {
            self.proof_typed_equality(
                left,
                right,
                scope,
                &mut PredicateContext::new(ProofClause::Requirement),
            )?
        } else {
            None
        };
        if comparison == Comparison::Equal
            && matches!(left.as_ref(), Expr::Field(..))
            && matches!(right.as_ref(), Expr::Field(..))
            && let (Ok(left), Ok(right)) = (
                self.proof_ordering_term(left, scope),
                self.proof_ordering_term(right, scope),
            )
            && let Some(lookup) =
                ranked_lookup(&left, &right).or_else(|| ranked_lookup(&right, &left))
        {
            return Ok(Some(lookup));
        }
        let (typed_left, typed_right) = match typed_equality {
            Some((left, right, _)) => (Some(left), Some(right)),
            None => (None, None),
        };
        let Some(operand) = self.proof_prefix_operand(left, scope, typed_left)? else {
            return Ok(None);
        };
        if scope.proof_model.is_none() && operand.storage_offset.is_none() {
            let ty = self.locals.get(operand.local).copied();
            let owner = matches!(ty, Some(Ty::Storage { .. }));
            let read_view = ty.is_some_and(|ty| ty.sequence_element().is_some())
                && scope
                    .get("result")
                    .is_none_or(|result| result.id != operand.local);
            if !owner && !read_view {
                return Err(
                    "sequence universal requires a named array, slice, or storage owner".into(),
                );
            }
        }
        if operand.entry && operand.local >= self.signature.args.len() {
            return Err("old sequence universals require a direct input sequence".into());
        }
        let term = match typed_right {
            Some(typed) => typed,
            None => self.proof_ordering_term(right, scope)?,
        };
        if matches!(operand.projection, PrefixProjection::LexRank { .. }) != term.is_lex_rank() {
            return Err("lexical ranks can only be compared with lexical ranks".into());
        }
        if let PrefixProjection::RecordPair { difference, .. } = operand.projection {
            if difference {
                if comparison != Comparison::Equal || !matches!(term, Term::Constant(0)) {
                    return Err("record difference universals require equality to zero".into());
                }
            } else if comparison != Comparison::LessEqual
                || matches!(term, Term::Local(BOUND_INDEX))
            {
                return Err(
                    "record-sum universals require <= and an independent affine bound".into(),
                );
            }
        }
        if matches!(operand.projection, PrefixProjection::StridedByte(_))
            && matches!(term, Term::Local(BOUND_INDEX))
        {
            return Err("strided byte universals require an independent affine bound".into());
        }
        let adjacent = matches!(comparison, Comparison::LessEqual | Comparison::GreaterEqual)
            && matches!(
                operand.projection,
                PrefixProjection::Integer(_)
                    | PrefixProjection::Record { .. }
                    | PrefixProjection::LexRank { .. }
            )
            && !operand.entry
            && matches!(
                term,
                Term::Index { .. } | Term::RecordIndex { .. } | Term::LexRank { .. }
            )
            && self
                .proof_prefix_operand(right, scope, None)?
                .is_some_and(|next| {
                    !next.entry
                        && next.local == operand.local
                        && next.storage_offset == operand.storage_offset
                        && next.projection == operand.projection
                        && adjacent_starts(operand.shift.as_ref(), next.shift.as_ref())
                });
        let heap_child = match &term {
            Term::Index {
                local,
                index,
                ty: Ty::Unsigned(64),
            } if !operand.entry
                && operand.shift.is_none()
                && operand.storage_offset.is_none()
                && operand.local == *local
                && operand.projection == PrefixProjection::Integer(Ty::Unsigned(64))
                && comparison == Comparison::GreaterEqual =>
            {
                heap_child_offset(index)
            }
            Term::LexRank { view, index }
                if !operand.entry
                    && operand.shift.is_none()
                    && operand.local == view.keys
                    && comparison == Comparison::GreaterEqual
                    && operand.projection
                        == (PrefixProjection::LexRank {
                            record: view.record,
                            fields: view.fields,
                            bytes: view.bytes,
                        }) =>
            {
                heap_child_offset(index)
            }
            _ => None,
        };
        let lookup = match &term {
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ty,
            } if matches!(operand.projection, PrefixProjection::Record { .. }) => {
                match index.as_ref() {
                    Term::RecordIndex {
                        local: index_local,
                        storage_offset: index_storage_offset,
                        index,
                        record: index_record,
                        offset: index_offset,
                        ty: index_ty @ Ty::Unsigned(_),
                    } if *index_local == operand.local
                        && *index_storage_offset == operand.storage_offset
                        && !operand.entry
                        && operand.shift.is_none()
                        && matches!(**index, Term::Local(BOUND_INDEX)) =>
                    {
                        Some(PrefixRhs::Lookup {
                            local: *local,
                            storage_offset: *storage_offset,
                            projection: PrefixProjection::Record {
                                record: *record,
                                offset: *offset,
                                ty: *ty,
                            },
                            index: PrefixProjection::Record {
                                record: *index_record,
                                offset: *index_offset,
                                ty: *index_ty,
                            },
                            positional: false,
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let rhs = if let Some(lookup) = lookup {
            lookup
        } else if adjacent {
            PrefixRhs::Adjacent
        } else if let Some(offset) = heap_child {
            PrefixRhs::HeapChild(offset)
        } else if matches!(term, Term::Local(BOUND_INDEX)) {
            PrefixRhs::Index
        } else {
            // A concrete entry witness checks the bounds of both reads.
            // A prefix summary still needs a single affine threshold.
            PrefixRhs::Fixed(substitute_term(&term, None, point_witness)?)
        };
        Ok(Some(PrefixBody {
            operand,
            comparison,
            rhs,
        }))
    }

    fn proof_prefix_operand(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        typed: Option<Term>,
    ) -> Check<Option<PrefixOperand>> {
        if let Expr::Index(sequence, index) = source
            && let Ok((place, element)) = self.proof_storage("sequence universal", sequence, scope)
            && !place.old
            && element.ty().integer_bits().is_some()
            && let Some((projection, shift)) =
                prefix_subscript(&self.proof_term(index, scope)?, element.ty(), false)?
        {
            return Ok(Some(PrefixOperand {
                local: place.local,
                storage_offset: place.offset,
                projection,
                entry: false,
                shift,
            }));
        }
        let term = match typed {
            Some(typed) => typed,
            None => self.proof_ordering_term(source, scope)?,
        };
        let (term, entry) = match term {
            Term::Old(point) => (*point, true),
            term => (term, false),
        };
        let difference = matches!(&term, Term::Subtract(..));
        let operand = match term {
            Term::EntryIndex {
                local,
                storage,
                index,
                projection,
            } => {
                let Some(shift) = contiguous_prefix_shift(&index, true)? else {
                    return Ok(None);
                };
                PrefixOperand {
                    local,
                    storage_offset: storage.map(|(offset, _)| offset),
                    projection,
                    entry: true,
                    shift,
                }
            }
            Term::Index { local, index, ty } => {
                let Some((projection, shift)) = prefix_subscript(&index, ty, entry)? else {
                    return Ok(None);
                };
                PrefixOperand {
                    local,
                    storage_offset: None,
                    projection,
                    entry,
                    shift,
                }
            }
            Term::StorageIndex {
                local,
                storage_offset,
                index,
                element,
            } => {
                let Some((projection, shift)) = prefix_subscript(&index, element.ty(), entry)?
                else {
                    return Ok(None);
                };
                PrefixOperand {
                    local,
                    storage_offset: Some(storage_offset),
                    projection,
                    entry,
                    shift,
                }
            }
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ty,
            } => {
                let Some(shift) = contiguous_prefix_shift(&index, entry)? else {
                    return Ok(None);
                };
                PrefixOperand {
                    local,
                    storage_offset,
                    projection: PrefixProjection::Record { offset, ty, record },
                    entry,
                    shift,
                }
            }
            Term::LexRank { view, index } if !entry => {
                let Some(shift) = contiguous_prefix_shift(&index, false)? else {
                    return Ok(None);
                };
                PrefixOperand {
                    local: view.keys,
                    storage_offset: None,
                    projection: PrefixProjection::LexRank {
                        record: view.record,
                        fields: view.fields,
                        bytes: view.bytes,
                    },
                    entry: false,
                    shift,
                }
            }
            Term::Add(first, second) | Term::Subtract(first, second) if !entry => {
                let Term::RecordIndex {
                    local,
                    storage_offset,
                    index,
                    record,
                    offset,
                    ty: ty @ Ty::Unsigned(_),
                } = *first
                else {
                    return Ok(None);
                };
                let Term::RecordIndex {
                    local: second_local,
                    storage_offset: second_storage,
                    index: second_index,
                    record: second_record,
                    offset: second_offset,
                    ty: second_ty @ Ty::Unsigned(_),
                } = *second
                else {
                    return Ok(None);
                };
                if local != second_local
                    || storage_offset != second_storage
                    || record != second_record
                    || !matches!(*index, Term::Local(BOUND_INDEX))
                    || !matches!(*second_index, Term::Local(BOUND_INDEX))
                {
                    return Ok(None);
                }
                PrefixOperand {
                    local,
                    storage_offset,
                    projection: PrefixProjection::RecordPair {
                        first: (offset, ty),
                        second: (second_offset, second_ty),
                        record,
                        difference,
                    },
                    entry,
                    shift: None,
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(operand))
    }

    fn index_claim_at(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        index: &Term,
        sequence_reads: bool,
    ) -> Check<Predicate> {
        match source {
            Expr::Bool(value) => Ok(Predicate::Truth(*value)),
            Expr::Binary(Op::And, left, right, ..) => Ok(Predicate::And(
                Box::new(self.index_claim_at(left, scope, index, sequence_reads)?),
                Box::new(self.index_claim_at(right, scope, index, sequence_reads)?),
            )),
            Expr::Binary(operator, left, right, ..) => {
                let comparison = match operator {
                    Op::Equal => Comparison::Equal,
                    Op::NotEqual if sequence_reads => Comparison::NotEqual,
                    Op::Less => Comparison::Less,
                    Op::LessEqual => Comparison::LessEqual,
                    Op::Greater => Comparison::Greater,
                    Op::GreaterEqual => Comparison::GreaterEqual,
                    _ => {
                        return Err(
                            "bounded proof body requires affine comparisons joined by and".into(),
                        );
                    }
                };
                let (left, right, ty) =
                    if matches!(comparison, Comparison::Equal | Comparison::NotEqual)
                        && let Some(typed) = self.proof_typed_equality(
                            left,
                            right,
                            scope,
                            &mut PredicateContext::new(ProofClause::Requirement),
                        )?
                    {
                        typed
                    } else {
                        (
                            self.proof_term(left, scope)?,
                            self.proof_term(right, scope)?,
                            Ty::Unsigned(64),
                        )
                    };
                Ok(Self::proof_equality_comparison(
                    comparison,
                    substitute_term(&left, Some(index), sequence_reads)?,
                    substitute_term(&right, Some(index), sequence_reads)?,
                    ty,
                ))
            }
            _ => Err("bounded proof body requires affine comparisons joined by and".into()),
        }
    }
}

struct PrefixOperand {
    local: usize,
    storage_offset: Option<usize>,
    projection: PrefixProjection,
    entry: bool,
    shift: Option<Term>,
}

struct HeapEdgeDomain<'a> {
    claim: &'a Expr,
    lower: Option<Box<Term>>,
    excluded: Option<Box<Term>>,
}

fn ranked_lookup(selected: &Term, fixed: &Term) -> Option<PrefixBody> {
    let Term::RecordIndex {
        local,
        storage_offset,
        index,
        record,
        offset,
        ty,
    } = selected
    else {
        return None;
    };
    let Term::RecordIndex {
        local: fixed_local,
        storage_offset: fixed_storage,
        index: fixed_index,
        record: fixed_record,
        offset: fixed_offset,
        ty: fixed_ty,
    } = fixed
    else {
        return None;
    };
    if local != fixed_local
        || storage_offset != fixed_storage
        || record != fixed_record
        || offset != fixed_offset
        || ty != fixed_ty
        || !matches!(**fixed_index, Term::Local(BOUND_INDEX))
    {
        return None;
    }
    let Term::RecordIndex {
        local: descriptor,
        storage_offset: descriptor_storage,
        index,
        record: descriptor_record,
        offset: descriptor_field,
        ty: descriptor_ty @ Ty::Unsigned(_),
    } = index.as_ref()
    else {
        return None;
    };
    if !matches!(**index, Term::Local(BOUND_INDEX)) {
        return None;
    }
    let selector = PrefixProjection::Record {
        record: *descriptor_record,
        offset: *descriptor_field,
        ty: *descriptor_ty,
    };
    Some(PrefixBody {
        operand: PrefixOperand {
            local: *descriptor,
            storage_offset: *descriptor_storage,
            projection: selector,
            entry: false,
            shift: None,
        },
        comparison: Comparison::Equal,
        rhs: PrefixRhs::Lookup {
            local: *local,
            storage_offset: *storage_offset,
            projection: PrefixProjection::Record {
                record: *record,
                offset: *offset,
                ty: *ty,
            },
            index: selector,
            positional: true,
        },
    })
}

struct PrefixBody {
    operand: PrefixOperand,
    comparison: Comparison,
    rhs: PrefixRhs,
}

fn heap_child_offset(term: &Term) -> Option<u8> {
    let Term::Add(left, right) = term else {
        return None;
    };
    let (product, offset) = match (left.as_ref(), right.as_ref()) {
        (product @ Term::Multiply(..), Term::Constant(offset @ (1 | 2)))
        | (Term::Constant(offset @ (1 | 2)), product @ Term::Multiply(..)) => (product, *offset),
        _ => return None,
    };
    let Term::Multiply(first, second) = product else {
        return None;
    };
    matches!(
        (first.as_ref(), second.as_ref()),
        (Term::Local(BOUND_INDEX), Term::Constant(2))
            | (Term::Constant(2), Term::Local(BOUND_INDEX))
    )
    .then_some(offset as u8)
}

fn adjacent_starts(first: Option<&Term>, second: Option<&Term>) -> bool {
    match (first, second) {
        (None, Some(Term::Constant(1))) => true,
        (Some(Term::Local(view_start)), Some(Term::Add(left, right))) => {
            matches!(
                (left.as_ref(), right.as_ref()),
                (Term::Local(next_start), Term::Constant(1))
                    | (Term::Constant(1), Term::Local(next_start)) if view_start == next_start
            )
        }
        _ => false,
    }
}

fn contiguous_prefix_shift(index: &Term, entry: bool) -> Check<Option<Option<Term>>> {
    if matches!(index, Term::Local(BOUND_INDEX)) {
        return Ok(Some(None));
    }
    let Term::Add(left, right) = index else {
        return Ok(None);
    };
    let shift = match (left.as_ref(), right.as_ref()) {
        (Term::Local(BOUND_INDEX), shift) | (shift, Term::Local(BOUND_INDEX)) => shift,
        _ => return Ok(None),
    };
    if entry {
        return Err("shifted sequence claims require current contents".into());
    }
    Ok(Some(Some(substitute_term(shift, None, false)?)))
}

fn prefix_subscript(
    index: &Term,
    ty: Ty,
    entry: bool,
) -> Check<Option<(PrefixProjection, Option<Term>)>> {
    if let Some(shift) = contiguous_prefix_shift(index, entry)? {
        return Ok(Some((PrefixProjection::Integer(ty), shift)));
    }
    if ty != Ty::Unsigned(8) || entry {
        return Ok(None);
    }
    let Term::Multiply(first, second) = index else {
        return Ok(None);
    };
    let stride = match (&**first, &**second) {
        (Term::Constant(stride), Term::Local(BOUND_INDEX))
        | (Term::Local(BOUND_INDEX), Term::Constant(stride)) => u64::try_from(*stride).ok(),
        _ => None,
    };
    Ok(stride
        .filter(|&stride| stride != 0)
        .map(|stride| (PrefixProjection::StridedByte(stride), None)))
}

pub(crate) fn index_bounds(end: &Term, witness: &Term) -> Predicate {
    Predicate::And(
        Box::new(Predicate::Compare(
            Comparison::LessEqual,
            Term::Constant(0),
            witness.clone(),
        )),
        Box::new(Predicate::Compare(
            Comparison::Less,
            witness.clone(),
            end.clone(),
        )),
    )
}

fn substitute_term(term: &Term, index: Option<&Term>, sequence_reads: bool) -> Check<Term> {
    let rewrite = |term| substitute_term(term, index, sequence_reads).map(Box::new);
    Ok(match term {
        Term::Local(BOUND_INDEX) => index
            .cloned()
            .ok_or("bounded proof index cannot occur inside old")?,
        Term::Index {
            local,
            index: subscript,
            ty,
        } if sequence_reads => Term::Index {
            local: *local,
            index: Box::new(substitute_term(subscript, index, false)?),
            ty: *ty,
        },
        Term::StorageIndex {
            local,
            storage_offset,
            index: subscript,
            element,
        } if sequence_reads => Term::StorageIndex {
            local: *local,
            storage_offset: *storage_offset,
            index: Box::new(substitute_term(subscript, index, false)?),
            element: *element,
        },
        Term::RecordIndex {
            local,
            storage_offset,
            index: subscript,
            record,
            offset,
            ty,
        } if sequence_reads => Term::RecordIndex {
            local: *local,
            storage_offset: *storage_offset,
            index: Box::new(substitute_term(subscript, index, false)?),
            record: *record,
            offset: *offset,
            ty: *ty,
        },
        Term::LexRank {
            view,
            index: subscript,
        } => Term::LexRank {
            view: *view,
            index: Box::new(substitute_term(
                subscript,
                if sequence_reads { index } else { None },
                false,
            )?),
        },
        Term::Index { .. } | Term::StorageIndex { .. } | Term::RecordIndex { .. } => {
            return Err("bounded proof terms cannot read sequence elements".into());
        }
        Term::Old(term) => Term::Old(Box::new(substitute_term(term, None, sequence_reads)?)),
        Term::Add(left, right) => Term::Add(rewrite(left)?, rewrite(right)?),
        Term::Subtract(left, right) => Term::Subtract(rewrite(left)?, rewrite(right)?),
        Term::Multiply(left, right) => {
            if !matches!(left.as_ref(), Term::Constant(_))
                && !matches!(right.as_ref(), Term::Constant(_))
            {
                return Err("bounded proof multiplication requires a literal coefficient".into());
            }
            Term::Multiply(rewrite(left)?, rewrite(right)?)
        }
        _ => term.clone(),
    })
}

fn has_radix_fold(body: &Expr) -> bool {
    match body {
        Expr::Binary(Op::And, left, right, ..) => has_radix_fold(left) || has_radix_fold(right),
        Expr::Call { path, .. } => path == &["radix_fold"],
        _ => false,
    }
}

fn framed_radix_prefix(
    body: &Predicate,
    bound: Term,
    witness: Option<Term>,
) -> Option<FoldPrefixSpec> {
    fn conjuncts<'a>(body: &'a Predicate, parts: &mut Vec<&'a Predicate>) {
        if let Predicate::And(left, right) = body {
            conjuncts(left, parts);
            conjuncts(right, parts);
        } else {
            parts.push(body);
        }
    }
    let mut parts = Vec::new();
    conjuncts(body, &mut parts);
    let [width_nonzero, width_bound, digits, separator, canonical] = parts.as_slice() else {
        return None;
    };
    let Predicate::RadixFold(fold) = digits else {
        return None;
    };
    let FoldAlphabet::Consecutive(bias) = fold.alphabet else {
        return None;
    };
    if fold.inline_bytes.is_some() {
        return None;
    }
    let stride = digit_start_stride(&fold.start)?;
    if stride < 3
        || bias > 255
        || fold.radix > 256 - bias
        || !matches!(fold.initial, Term::Constant(0))
        || !digit_end(&fold.end, fold.local, stride)
    {
        return None;
    }
    let Predicate::Compare(Comparison::Greater, width, Term::Constant(0)) = width_nonzero else {
        return None;
    };
    let Predicate::Compare(Comparison::LessEqual, bounded, Term::Constant(maximum)) = width_bound
    else {
        return None;
    };
    let maximum_width = u64::try_from(*maximum).ok()?;
    if !(1..=stride - 2).contains(&maximum_width)
        || !width_byte(width, fold.local, stride)
        || !width_byte(bounded, fold.local, stride)
    {
        return None;
    }
    let Predicate::Compare(Comparison::Equal, tab, Term::Constant(separator)) = separator else {
        return None;
    };
    if !byte_index(tab, fold.local).is_some_and(|index| digit_end(index, fold.local, stride)) {
        return None;
    }
    let Predicate::Conditional {
        condition,
        then_predicate,
        else_predicate,
    } = canonical
    else {
        return None;
    };
    let Predicate::Compare(Comparison::Greater, guard, Term::Constant(1)) = condition.as_ref()
    else {
        return None;
    };
    let Predicate::Compare(Comparison::Greater, first, Term::Constant(zero)) =
        then_predicate.as_ref()
    else {
        return None;
    };
    if !width_byte(guard, fold.local, stride)
        || digit_start_stride(byte_index(first, fold.local)?)? != stride
        || *zero != i128::from(bias)
        || !matches!(else_predicate.as_ref(), Predicate::Truth(true))
    {
        return None;
    }
    let Term::RecordIndex {
        local,
        storage_offset,
        index,
        record,
        offset,
        ty: ty @ Ty::Unsigned(_),
    } = &fold.expected
    else {
        return None;
    };
    if !matches!(index.as_ref(), Term::Local(BOUND_INDEX)) {
        return None;
    }
    Some(FoldPrefixSpec {
        bytes: fold.local,
        values: *local,
        storage_offset: *storage_offset,
        projection: PrefixProjection::Record {
            record: *record,
            offset: *offset,
            ty: *ty,
        },
        bound,
        witness,
        stride,
        maximum_width,
        radix: fold.radix,
        bias,
        separator: u8::try_from(*separator).ok()?,
        fixed_base: None,
    })
}

fn fixed_radix_prefix(
    fold: &crate::proof::FoldSpec,
    bound: Term,
    witness: Option<Term>,
    locals: &[Ty],
) -> Option<FoldPrefixSpec> {
    if !matches!(fold.initial, Term::Constant(0)) {
        return None;
    }
    let (radix, bias) = match fold.alphabet {
        FoldAlphabet::Consecutive(bias) if bias <= 255 && fold.radix <= 256 - bias => {
            (fold.radix, bias)
        }
        FoldAlphabet::AsciiBase64 if fold.radix == 64 => (0, 1),
        _ => return None,
    };
    let (stride, base) = fixed_digit_start(&fold.start, locals)?;
    if stride == 0 {
        return None;
    }
    let Term::Add(left, right) = &fold.end else {
        return None;
    };
    let end_start = match (left.as_ref(), right.as_ref()) {
        (start, Term::Constant(width)) | (Term::Constant(width), start)
            if *width == i128::from(stride) =>
        {
            start
        }
        _ => return None,
    };
    let (end_stride, end_base) = fixed_digit_start(end_start, locals)?;
    let equal_base = match (&base, &end_base) {
        (Term::Constant(a), Term::Constant(b)) => a == b,
        (Term::Local(a), Term::Local(b)) => a == b,
        _ => false,
    };
    if stride != end_stride || !equal_base {
        return None;
    }
    let (local, ty) = if radix == 0 {
        if stride != 4 {
            return None;
        }
        (fixed_base64_packed(&fold.expected)?, Ty::Unsigned(8))
    } else {
        let Term::Index {
            local,
            index,
            ty: ty @ Ty::Unsigned(_),
        } = &fold.expected
        else {
            return None;
        };
        if !matches!(index.as_ref(), Term::Local(BOUND_INDEX)) {
            return None;
        }
        (*local, *ty)
    };
    Some(FoldPrefixSpec {
        bytes: fold.local,
        values: local,
        storage_offset: None,
        projection: PrefixProjection::Integer(ty),
        bound,
        witness,
        stride,
        maximum_width: stride,
        radix,
        bias,
        separator: 0,
        fixed_base: Some(Box::new(base)),
    })
}

fn fixed_base64_packed(term: &Term) -> Option<usize> {
    let Term::Add(high, low) = term else {
        return None;
    };
    let Term::Add(first, middle) = high.as_ref() else {
        return None;
    };
    let first = base64_packed_cell(first, 65536, 0)?;
    let middle = base64_packed_cell(middle, 256, 1)?;
    let low = base64_packed_cell(low, 1, 2)?;
    (first == middle && first == low).then_some(first)
}

fn base64_packed_cell(term: &Term, expected_weight: i128, offset: i128) -> Option<usize> {
    let byte = if expected_weight == 1 {
        term
    } else {
        let Term::Multiply(weight, byte) = term else {
            return None;
        };
        if !matches!(weight.as_ref(), Term::Constant(value) if *value == expected_weight) {
            return None;
        }
        byte.as_ref()
    };
    let Term::Index {
        local,
        index,
        ty: Ty::Unsigned(8),
    } = byte
    else {
        return None;
    };
    let group = if offset == 0 {
        index.as_ref()
    } else {
        let Term::Add(group, displacement) = index.as_ref() else {
            return None;
        };
        if !matches!(displacement.as_ref(), Term::Constant(value) if *value == offset) {
            return None;
        }
        group.as_ref()
    };
    (byte_stride(group) == Some(3)).then_some(*local)
}

fn fixed_digit_start(term: &Term, locals: &[Ty]) -> Option<(u64, Term)> {
    if let Some(stride) = byte_stride(term) {
        return Some((stride, Term::Constant(0)));
    }
    let Term::Add(left, right) = term else {
        return None;
    };
    for (part, base) in [(left, right), (right, left)] {
        if let Some(stride) = byte_stride(part)
            && (matches!(base.as_ref(), Term::Local(index) if matches!(locals.get(*index), Some(Ty::Unsigned(_))))
                || matches!(base.as_ref(), Term::Constant(value) if *value >= 0))
        {
            return Some((stride, base.as_ref().clone()));
        }
    }
    None
}

fn byte_index(term: &Term, bytes: usize) -> Option<&Term> {
    let Term::Index {
        local,
        index,
        ty: Ty::Unsigned(8),
    } = term
    else {
        return None;
    };
    (*local == bytes).then_some(index.as_ref())
}

fn byte_stride(term: &Term) -> Option<u64> {
    let Term::Multiply(left, right) = term else {
        return None;
    };
    match (left.as_ref(), right.as_ref()) {
        (Term::Constant(stride), Term::Local(BOUND_INDEX))
        | (Term::Local(BOUND_INDEX), Term::Constant(stride)) => u64::try_from(*stride).ok(),
        _ => None,
    }
}

fn width_byte(term: &Term, bytes: usize, stride: u64) -> bool {
    byte_index(term, bytes).and_then(byte_stride) == Some(stride)
}

fn digit_start_stride(term: &Term) -> Option<u64> {
    let Term::Add(left, right) = term else {
        return None;
    };
    if matches!(right.as_ref(), Term::Constant(1)) {
        byte_stride(left)
    } else if matches!(left.as_ref(), Term::Constant(1)) {
        byte_stride(right)
    } else {
        None
    }
}

fn digit_end(term: &Term, bytes: usize, stride: u64) -> bool {
    let Term::Add(left, right) = term else {
        return false;
    };
    (digit_start_stride(left) == Some(stride) && width_byte(right, bytes, stride))
        || (digit_start_stride(right) == Some(stride) && width_byte(left, bytes, stride))
}

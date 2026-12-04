// Copyright Bret Taylor

//! Reconstruct affine verification conditions from typed scalar control flow.
//! Only the producer can search for a derivation of the resulting judgments.

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

use truss::digest::{Digest, sha256};

#[path = "portable_affine_relevance.rs"]
mod relevance;

use crate::{
    host::{Import, Projection},
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, Program, ScopeCheck, Stmt, Ty},
    linear::{self, Certificate, Linear},
    proof::{Comparison, Predicate, Term},
    proof_budget, proof_cache,
};

#[path = "portable_affine_byte_pattern.rs"]
mod byte_pattern;
#[path = "portable_affine_capture.rs"]
mod capture;
#[path = "portable_affine_deferred_bytes.rs"]
mod deferred_bytes;
#[path = "portable_affine_division.rs"]
mod division;
#[path = "portable_affine_escaped_prefix.rs"]
mod escaped_prefix;
#[path = "portable_affine_fold.rs"]
mod fold;
#[path = "portable_affine_fold_prefix.rs"]
mod fold_prefix;
#[path = "portable_affine_foreign_models.rs"]
mod foreign_models;
#[path = "portable_affine_generic.rs"]
mod generic;
#[path = "portable_affine_generic_owners.rs"]
mod generic_owners;
#[path = "portable_affine_history.rs"]
mod history;
pub(crate) use generic_owners::{
    ImportedReserve, StorageMotion, candidate as generic_owner_candidate,
    subject as generic_owner_subject,
};
#[path = "portable_affine_reserve_call.rs"]
mod reserve_call;
pub(crate) use generic::{
    ImportedEquality, has_nominal_slice, private_bounded_subject, private_slice_subject,
    provider_slice_subject, pure_word_record, readonly_word_slice, writable_record_prefix_summary,
};
#[path = "portable_affine_adjacent.rs"]
mod adjacent;
#[path = "portable_affine_chain.rs"]
mod chain;
#[path = "portable_affine_heap_edges.rs"]
mod heap_edges;
#[path = "portable_affine_lex.rs"]
mod lex;
#[path = "portable_affine_pairs.rs"]
mod pairs;
#[path = "portable_affine_prefix.rs"]
mod prefixes;
#[path = "portable_affine_radix.rs"]
mod radix;
#[path = "portable_affine_loop.rs"]
mod ranked_loop;
#[path = "portable_affine_record_writes.rs"]
mod record_writes;
#[path = "portable_affine_records.rs"]
mod records;
#[path = "portable_affine_regions.rs"]
mod regions;
#[path = "portable_affine_resource.rs"]
mod resources;
#[path = "portable_affine_row_prefix.rs"]
mod row_prefix;
#[path = "portable_affine_stable_file.rs"]
mod stable_file;
#[path = "portable_affine_windows.rs"]
mod windows;
pub(crate) use generic::{
    provider_subject as bounded_provider_subject, reject_cycles as reject_bounded_call_cycles,
};

type Check<T> = Result<T, String>;
type Key = [u8; 32];

const OUTSIDE: &str = "operation is outside the portable affine control-flow fragment";
const SPENT: &str = "portable affine control-flow budget exhausted";
const PATHS: usize = 256;
const MAX_TAGGED_VARIANTS: usize = 128;
const VIEW_LIMIT: usize = 16;
const ARRAY_LITERAL_ELEMENTS: usize = 64;
const LITERAL_ORIGIN: usize = 1 << 20;
pub(crate) const STEPS: usize = 65_536;
pub(crate) const MAX_ROOTS: usize = 128;
const MAX_PLANNED_ROOTS: usize = 2 * MAX_ROOTS;
const LEAF_HEADER: usize = 36;
pub(crate) const MAX_WITNESS_BYTES: usize = LEAF_HEADER + 4 + 37 * linear::MAX_STEPS;

/// The premises and goal have already been normalized. The digest is a
/// lookup hint and a shared wire identity, never a substitute for replay.
#[derive(Debug)]
pub(crate) struct Judgment {
    pub(crate) key: Key,
    premises: Vec<Linear>,
    goal: Linear,
}

impl Judgment {
    pub(crate) fn from_affine(premises: &[Linear], goal: &Linear) -> Check<Self> {
        let (premises, goal) = linear::canonical(premises, goal).ok_or(SPENT)?;
        let key = proof_cache::key(&premises, &goal, false);
        Ok(Self {
            key,
            premises,
            goal,
        })
    }

    /// The normalized premises exclude their scope if two inequalities
    /// cancel every coefficient and add to a strictly negative constant.
    pub(crate) fn directly_inconsistent(&self) -> bool {
        self.premises.iter().enumerate().any(|(index, left)| {
            self.premises[index..].iter().any(|right| {
                left.constant
                    .checked_add(right.constant)
                    .is_some_and(|sum| sum < 0)
                    && left.terms.len() == right.terms.len()
                    && left
                        .terms
                        .iter()
                        .zip(&right.terms)
                        .all(|((key, a), (other, b))| key == other && a.checked_add(*b) == Some(0))
            })
        })
    }

    pub(crate) fn prove(&self) -> Check<Vec<u8>> {
        let certificate = linear::derive(&self.premises, &self.goal)
            .map_err(String::from)?
            .ok_or("could not prove an affine source obligation")?;
        linear::replay(&self.premises, &self.goal, &certificate)?;
        let mut bytes = Vec::with_capacity(LEAF_HEADER + certificate.encoded_len());
        bytes.extend_from_slice(&self.key);
        bytes.extend_from_slice(&(certificate.encoded_len() as u32).to_le_bytes());
        certificate.encode_into(&mut bytes);
        Ok(bytes)
    }

    pub(crate) fn replay(&self, bytes: &[u8]) -> Check<()> {
        if witness_key(bytes) != Some(self.key) {
            return Err("affine certificate has a different judgment".into());
        }
        let certificate = Certificate::decode(&bytes[LEAF_HEADER..])?;
        linear::replay(&self.premises, &self.goal, &certificate)
    }
}

pub(crate) fn witness_key(bytes: &[u8]) -> Option<Key> {
    let (header, certificate) = bytes.split_first_chunk::<LEAF_HEADER>()?;
    let extent = u32::from_le_bytes(header[32..].try_into().ok()?) as usize;
    if extent != certificate.len() || !(LEAF_HEADER + 5..=MAX_WITNESS_BYTES).contains(&bytes.len())
    {
        return None;
    }
    header[..32].try_into().ok()
}

pub(crate) fn function_subject(
    definition: Digest,
    program: &Program,
    function: &Function,
    callees: &BTreeSet<usize>,
    transfers: &BTreeMap<usize, usize>,
    published: Option<&crate::package_proof::PublishedClaims>,
) -> Check<(Key, Vec<Judgment>)> {
    let mut proofs = compact_if_needed(reconstruct(
        program,
        function,
        callees,
        transfers,
        &[],
        &BTreeMap::new(),
        &[],
        None,
        published,
    )?);
    if !function.calls.is_empty() && scalar_write::origin(function).is_some() {
        subsume_roots(&mut proofs);
    }
    let subject = subject_for_judgments(definition, &function.name, &proofs)?;
    Ok((subject, proofs))
}

fn compact_if_needed(proofs: Vec<Judgment>) -> Vec<Judgment> {
    if proofs.len() <= MAX_ROOTS {
        return proofs;
    }
    let mut compacted = BTreeMap::new();
    for mut judgment in proofs {
        relevance::project(&mut judgment.premises, &judgment.goal);
        judgment.key = proof_cache::key(&judgment.premises, &judgment.goal, false);
        compacted.entry(judgment.key).or_insert(judgment);
    }
    let mut compacted = compacted.into_values().collect::<Vec<_>>();
    if compacted.len() > MAX_ROOTS {
        subsume_roots(&mut compacted);
    }
    compacted
}

fn subsume_roots(roots: &mut Vec<Judgment>) {
    // A checked goal under fewer premises holds under their superset.
    let keep = roots
        .iter()
        .map(|root| {
            !roots.iter().any(|candidate| {
                candidate.goal == root.goal
                    && candidate.premises.len() < root.premises.len()
                    && candidate
                        .premises
                        .iter()
                        .all(|premise| root.premises.binary_search(premise).is_ok())
            })
        })
        .collect::<Vec<_>>();
    let mut keep = keep.into_iter();
    roots.retain(|_| keep.next().unwrap_or(false));
}

pub(crate) fn subject_for_judgments(
    definition: Digest,
    name: &str,
    proofs: &[Judgment],
) -> Check<Key> {
    if proofs.len() > MAX_ROOTS {
        return Err(format!(
            "portable affine declaration has {} distinct obligations (maximum {})",
            proofs.len(),
            MAX_ROOTS
        ));
    }
    if proofs.windows(2).any(|pair| pair[0].key >= pair[1].key) {
        return Err("portable affine roots must be sorted and unique".into());
    }
    let mut subject = b"truss-package-affine-provider-v1\0".to_vec();
    subject.extend_from_slice(definition.as_bytes());
    let name = name.as_bytes();
    subject.extend_from_slice(
        &u32::try_from(name.len())
            .map_err(|_| OUTSIDE)?
            .to_le_bytes(),
    );
    subject.extend_from_slice(name);
    subject.extend_from_slice(&(proofs.len() as u32).to_le_bytes());
    for proof in proofs {
        subject.extend_from_slice(&proof.key);
    }
    Ok(*sha256(&subject).as_bytes())
}

fn bounds(ty: Ty) -> Option<(i128, i128)> {
    match ty {
        Ty::Bool => Some((0, 1)),
        Ty::Unsigned(_) | Ty::Signed(_) => ty.integer_range(),
        _ => None,
    }
}

fn enum_maximum(program: &Program, ty: Ty) -> Option<i128> {
    let Ty::Aggregate { id, words: 1 } = ty else {
        return None;
    };
    Some(program.payload_free_enums.get(&id)?.checked_sub(1)? as i128)
}

fn cell_bounds(program: &Program, ty: Ty) -> Option<(i128, i128)> {
    bounds(ty).or_else(|| enum_maximum(program, ty).map(|last| (0, last)))
}

fn record_cell_bounds(program: &Program, ty: Ty) -> Option<(i128, i128)> {
    cell_bounds(program, ty).or_else(|| resources::tag_limit(program, ty).map(|last| (0, last)))
}

fn product(left: Linear, right: Linear) -> Check<Linear> {
    if left.terms.is_empty() {
        return right.scale(left.constant);
    }
    if right.terms.is_empty() {
        return left.scale(right.constant);
    }
    Err("portable affine multiplication needs a constant operand".into())
}

fn admits_signature(function: &Function) -> bool {
    let parameters = &function.locals[..function.parameters];
    let mutable_record = parameters.iter().any(|ty| {
        matches!(
            ty,
            Ty::Slice {
                element: Element::Record { .. },
                mutable: true
            }
        )
    });
    function.proof.no_trap
        && (!function.host_io || !function.proof.terminates)
        && function.reads.iter().all(|&slot| {
            slot < function.parameters && function.locals[slot].borrow_mutability().is_some()
        })
        && function.proof.writes.iter().all(|&slot| {
            slot < function.parameters && function.locals[slot].borrow_mutability() == Some(true)
        })
        && (!mutable_record || parameters.iter().filter(|&&ty| mutable_slice(ty)).count() <= 1)
        && !function.proof.stream_io
        && function
            .proof
            .counted_callee
            .is_none_or(|count| count.sum.is_none())
        && function.borrowed_result.is_none()
}

fn initial_call_count(function: &Function) -> Option<Linear> {
    function
        .proof
        .counted_callee
        .filter(|count| count.count_calls)
        .map(|_| Linear::constant(0))
}

fn record_fields(program: &Program, ty: Ty) -> Option<&[Ty]> {
    let Ty::Aggregate { id, words } = ty else {
        return None;
    };
    let fields = program.flat_scalar_records.get(&id)?;
    (usize::from(words) == fields.len()
        && fields.iter().all(|&ty| cell_bounds(program, ty).is_some()))
    .then_some(fields)
}

fn slice_element(ty: Ty) -> Option<Ty> {
    match ty {
        Ty::Slice {
            element: Element::Unsigned(bits @ (8 | 16 | 32 | 64)),
            ..
        } => Some(Ty::Unsigned(bits)),
        Ty::Slice {
            element:
                Element::Record {
                    id,
                    words: words @ 1..=8,
                },
            ..
        } => Some(Ty::Aggregate { id, words }),
        _ => None,
    }
}

fn native_record_view(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::Slice {
            element: Element::Record { .. },
            mutable: true
        }
    )
}

fn mutable_slice(ty: Ty) -> bool {
    matches!(ty, Ty::Slice { mutable: true, .. }) && slice_element(ty).is_some()
}

fn literal_array(ty: Ty) -> Option<(Ty, usize)> {
    match ty {
        Ty::Array {
            element: Element::Unsigned(bits @ (8 | 16 | 32 | 64)),
            len,
        } => Some((Ty::Unsigned(bits), len)),
        _ => None,
    }
}

fn fixed_record_array(program: &Program, ty: Ty) -> Option<Ty> {
    let Ty::Array {
        element: element @ Element::Record { .. },
        len: 1,
    } = ty
    else {
        return None;
    };
    record_fields(program, element.ty())?
        .iter()
        .all(|&field| bounds(field).is_some())
        .then_some(element.ty())
}

fn resource_fields(program: &Program, function: &Function, ty: Ty) -> Option<Vec<Ty>> {
    let Ty::Aggregate { id, .. } = ty else {
        return None;
    };
    if function.representation_scope.is_none()
        || program.opaque_types.get(&id) != function.representation_scope.as_ref()
    {
        return None;
    }
    direct_cells(program, ty)
}

fn direct_cells(program: &Program, ty: Ty) -> Option<Vec<Ty>> {
    let Ty::Aggregate { id, words } = ty else {
        return None;
    };
    let fields = program.direct_record_fields.get(&id)?;
    let mut cells = Vec::new();
    for &(offset, field) in fields {
        if offset != cells.len() {
            return None;
        }
        if cell_bounds(program, field).is_some() {
            cells.push(field);
        } else {
            let payload = resources::payload(program, field)?;
            cells.extend([field, payload]);
        }
    }
    (cells.len() == usize::from(words)).then_some(cells)
}

fn typed_record_fields<'a>(
    program: &'a Program,
    function: &Function,
    ty: Ty,
) -> Option<Cow<'a, [Ty]>> {
    record_fields(program, ty).map(Cow::Borrowed).or_else(|| {
        if copyable_aggregate(program, ty) {
            direct_cells(program, ty).map(Cow::Owned)
        } else {
            resource_fields(program, function, ty).map(Cow::Owned)
        }
    })
}

fn private_owned_bytes(program: &Program, function: &Function, ty: Ty) -> Option<usize> {
    let Ty::Aggregate { id, words } = ty else {
        return None;
    };
    if function.representation_scope.is_none()
        || program.opaque_types.get(&id) != function.representation_scope.as_ref()
        || program.resource_types.contains(&id)
        || words >= 16
    {
        return None;
    }
    let [
        (
            0,
            Ty::Array {
                element: Element::Unsigned(8),
                len,
            },
        ),
    ] = program.direct_record_fields.get(&id)?.as_slice()
    else {
        return None;
    };
    (*len > 0 && len.div_ceil(8) == usize::from(words)).then_some(*len)
}

fn borrowed_record_fields<'a>(
    program: &'a Program,
    function: &Function,
    ty: Ty,
) -> Option<Cow<'a, [Ty]>> {
    let pointee = ty.record_pointee()?;
    if let Some(fields) = record_fields(program, pointee) {
        return Some(Cow::Borrowed(fields));
    }
    if let Some(fields) = resource_fields(program, function, pointee) {
        return Some(Cow::Owned(fields));
    }
    if let Some(fields) =
        owner_product::borrowed_wrapper_fields(program, ty, function.representation_scope)
    {
        let mut cells = vec![Ty::Unit; pointee.words()];
        for &(offset, member) in fields {
            if cell_bounds(program, member).is_some() {
                *cells.get_mut(offset)? = member;
            }
        }
        return Some(Cow::Owned(cells));
    }
    let Ty::Aggregate { id, words } = pointee else {
        return None;
    };
    if function.representation_scope.is_none()
        || program.opaque_types.get(&id) != function.representation_scope.as_ref()
    {
        return None;
    }
    let mut cells = Vec::new();
    for &(offset, field) in program.direct_record_fields.get(&id)? {
        if offset != cells.len() {
            return None;
        }
        if literal_array(field).is_some() {
            let extent = field.record_field_words()?;
            if extent == 0 {
                return None;
            }
            cells.push(field);
            cells.resize(offset + extent, Ty::Unit);
        } else if cell_bounds(program, field).is_some() {
            cells.push(field);
        } else {
            return None;
        }
    }
    (cells.len() == usize::from(words)).then_some(Cow::Owned(cells))
}

#[path = "portable_affine_model_facts.rs"]
mod model_facts;
#[path = "portable_affine_owner_call.rs"]
mod owner_call;
#[path = "portable_affine_owner_forward.rs"]
mod owner_forward;
#[path = "portable_affine_owner_product.rs"]
mod owner_product;
#[path = "portable_affine_record_append.rs"]
mod record_append;
#[path = "portable_affine_record_move.rs"]
mod record_move;
#[path = "portable_affine_record_pair.rs"]
mod record_pair;
#[path = "portable_affine_scalar_append.rs"]
mod scalar_append;
#[path = "portable_affine_scalar_prefix.rs"]
mod scalar_prefix;
#[path = "portable_affine_scalar_write.rs"]
mod scalar_write;
#[path = "portable_affine_storage.rs"]
mod storage;
#[path = "portable_affine_storage_primitives.rs"]
mod storage_primitives;

fn foreign_resource(program: &Program, function: &Function, ty: Ty) -> bool {
    foreign_resource_in(program, function.representation_scope, ty)
}

fn foreign_resource_in(program: &Program, provider: Option<usize>, ty: Ty) -> bool {
    provider.is_some()
        && matches!(ty, Ty::Aggregate { id, .. }
            if program.resource_types.contains(&id)
                && program.opaque_types.get(&id).is_some_and(|&scope|
                    scope != usize::MAX && Some(scope) != provider))
}

fn foreign_resource_borrow(program: &Program, function: &Function, ty: Ty) -> bool {
    ty.record_pointee()
        .is_some_and(|owner| foreign_resource(program, function, owner))
}

fn foreign_choice<'a>(
    program: &'a Program,
    function: &Function,
    ty: Ty,
) -> Option<&'a crate::ir::OwnedFields> {
    let Ty::Aggregate { id, .. } = ty else {
        return None;
    };
    let shape = &program.owned_aggregates.get(&id)?.fields;
    let crate::ir::OwnedFields::Tagged(variants) = shape else {
        return None;
    };
    (!variants.is_empty()
        && variants.len() <= MAX_TAGGED_VARIANTS
        && variants.iter().any(|variant| {
            variant
                .iter()
                .any(|&(_, ty)| foreign_resource(program, function, ty))
        })
        && variants.iter().all(|variant| {
            variant.len() <= 1
                && variant.iter().all(|&(_, ty)| {
                    foreign_resource(program, function, ty)
                        || bounds(ty).is_some()
                        || enum_maximum(program, ty).is_some()
                })
        }))
    .then_some(shape)
}

fn admits_value(program: &Program, function: &Function, ty: Ty) -> bool {
    ty == Ty::Unit
        || ty == Ty::ByteRegion
        || ty == storage::TYPE
        || storage::owned_layout(program, ty).is_some()
        || owner_product::layout_in(program, ty, function.representation_scope).is_some()
        || owner_product::element(program, ty).is_some()
        || bounds(ty).is_some()
        || copyable_aggregate(program, ty)
        || literal_array(ty).is_some()
        || fixed_record_array(program, ty).is_some()
        || slice_element(ty).is_some()
        || resource_fields(program, function, ty).is_some()
        || borrowed_record_fields(program, function, ty).is_some()
        || foreign_resource_borrow(program, function, ty)
        || owner_product::delegated_shared_owner(program, ty, function.representation_scope)
            .is_some()
        || foreign_resource(program, function, ty)
        || foreign_choice(program, function, ty).is_some()
        || owner_product::borrowed_layout(program, function, ty).is_some()
        || private_owned_bytes(program, function, ty).is_some()
}

fn copyable_aggregate(program: &Program, ty: Ty) -> bool {
    matches!(ty, Ty::Aggregate { id, .. }
        if !program.owned_aggregates.contains_key(&id)
            && !program.opaque_types.contains_key(&id)
            && !program.resource_types.contains(&id))
}

fn reconstruct_with_entry_ranges(
    program: &Program,
    function: &Function,
    entry_ranges: &[Option<(i128, i128)>],
) -> Check<Vec<Judgment>> {
    if entry_ranges.len() != function.parameters {
        return Err(OUTSIDE.into());
    }
    reconstruct_with_entry_fields(program, function, entry_ranges, &BTreeMap::new(), &[], None)
}

fn reconstruct_with_entry_fields(
    program: &Program,
    function: &Function,
    entry_ranges: &[Option<(i128, i128)>],
    entry_fields: &BTreeMap<usize, Vec<Option<RecordField>>>,
    projected_calls: &[generic::Call],
    nominal_layout: Option<NominalResult<'_>>,
) -> Check<Vec<Judgment>> {
    if entry_ranges.len() != function.parameters
        || entry_fields.keys().any(|&slot| slot >= function.parameters)
    {
        return Err(OUTSIDE.into());
    }
    let first = program.functions.len();
    let callees = (first..first + projected_calls.len()).collect();
    reconstruct(
        program,
        function,
        &callees,
        &BTreeMap::new(),
        entry_ranges,
        entry_fields,
        projected_calls,
        nominal_layout,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn reconstruct(
    program: &Program,
    function: &Function,
    callees: &BTreeSet<usize>,
    transfers: &BTreeMap<usize, usize>,
    entry_ranges: &[Option<(i128, i128)>],
    entry_fields: &BTreeMap<usize, Vec<Option<RecordField>>>,
    projected_calls: &[generic::Call],
    nominal_layout: Option<NominalResult<'_>>,
    published: Option<&crate::package_proof::PublishedClaims>,
) -> Check<Vec<Judgment>> {
    reconstruct_fragment(
        program,
        function,
        callees,
        transfers,
        entry_ranges,
        entry_fields,
        projected_calls,
        nominal_layout,
        published,
        None,
    )
}

pub(crate) fn ordinary_fragment(
    program: &Program,
    function: &Function,
    callees: &BTreeSet<usize>,
    transfers: &BTreeMap<usize, usize>,
    published: &crate::package_proof::PublishedClaims,
    guarantee: &Predicate,
) -> Check<Vec<Judgment>> {
    reconstruct_fragment(
        program,
        function,
        callees,
        transfers,
        &[],
        &BTreeMap::new(),
        &[],
        None,
        Some(published),
        Some(guarantee),
    )
}

#[allow(clippy::too_many_arguments)]
fn reconstruct_fragment(
    program: &Program,
    function: &Function,
    callees: &BTreeSet<usize>,
    transfers: &BTreeMap<usize, usize>,
    entry_ranges: &[Option<(i128, i128)>],
    entry_fields: &BTreeMap<usize, Vec<Option<RecordField>>>,
    projected_calls: &[generic::Call],
    nominal_layout: Option<NominalResult<'_>>,
    published: Option<&crate::package_proof::PublishedClaims>,
    ordinary_guarantee: Option<&Predicate>,
) -> Check<Vec<Judgment>> {
    let parameters = &function.locals[..function.parameters];
    let provider = function.representation_scope;
    let inventory = owner_product::inventory_in(program, parameters, provider);
    let has_scoped_owner = parameters
        .iter()
        .any(|&ty| owner_product::scoped_record(program, ty, provider).is_some());
    let effects = proof_budget::storage_effects(&function.body)?;
    let mut creates_in_call = false;
    let mut uses_owned_calls = false;
    for &target in callees.iter().filter(|id| function.calls.contains(id)) {
        let callee = if let Some(index) = target.checked_sub(program.functions.len()) {
            projected_calls
                .get(index)
                .ok_or(OUTSIDE)?
                .function(program)?
        } else {
            program.functions.get(target).ok_or(OUTSIDE)?
        };
        if target
            .checked_sub(program.functions.len())
            .and_then(|slot| projected_calls.get(slot))
            .is_some_and(generic::Call::replaces_record_pair)
        {
            record_pair::plan(program, callee)?;
            uses_owned_calls = true;
            creates_in_call = true;
        }
        // An imported nominal result does not expose the provider's allocation
        // to this function's local storage model.
        let foreign_result = published.is_some_and(|claims| claims.admits_imported_call(callee))
            && (foreign_resource(program, function, callee.result)
                || foreign_choice(program, function, callee.result).is_some());
        if !foreign_result && let Some(mode) = owner_call::classify(program, callee)? {
            uses_owned_calls = true;
            creates_in_call |= matches!(
                mode,
                owner_call::Mode::Creates | owner_call::Mode::ReplacesWord(_)
            );
        }
    }
    let entry_releases = effects.releases
        && !effects.allocates
        && !creates_in_call
        && inventory.owners == 2
        && inventory.records == 1
        && function.locals[..function.parameters].contains(&storage::TYPE);
    let scoped_result = owner_product::layout(program, function.result).is_none()
        && owner_product::layout_in(program, function.result, provider).is_some();
    let scoped_owned_call = (has_scoped_owner || scoped_result)
        && inventory.owners != 0
        && function.proof.writes.is_empty()
        && (function.result == Ty::Unit
            || owner_product::layout_in(program, function.result, provider).is_some());
    let one_word_owner = inventory.owners == 1
        && inventory.records == 0
        && function.locals[..function.parameters].iter().any(|&ty| {
            matches!(
                storage::scalar_element(ty),
                Some(Ty::Unsigned(16 | 32 | 64))
            )
        });
    let exact_record_allocation = inventory.owners == 1
        && function.locals[..function.parameters]
            .iter()
            .any(|&ty| record_writes::owner_element(program, ty).is_some())
        && owner_product::admits(program, function, &inventory)
        || owner_product::exact_owner_pair(program, function, &inventory);
    let tracks_lifetimes = scoped_owned_call
        || (effects.allocates || entry_releases || creates_in_call)
            && storage_primitives::admits(program, function)
            && (inventory.owners == 0
                || one_word_owner
                || inventory.owners > 1 && owner_product::admits(program, function, &inventory)
                || creates_in_call && exact_record_allocation && !projected_calls.is_empty());
    let product = tracks_lifetimes
        || exact_record_allocation
        || inventory.owners > 1 && owner_product::admits(program, function, &inventory);
    if !admits_signature(function)
        || !(function.result == Ty::Unit
            || function.result == Ty::ByteRegion
            || storage::scalar_element(function.result).is_some()
            || storage::owned_layout(program, function.result).is_some()
            || product
            || record_writes::owner_element(program, function.result).is_some()
            || bounds(function.result).is_some()
            || private_owned_bytes(program, function, function.result).is_some()
            || copyable_aggregate(program, function.result)
            || resource_fields(program, function, function.result).is_some()
            || foreign_resource(program, function, function.result)
            || owner_product::foreign_wrapper_result(program, function.result, provider)
            || foreign_choice(program, function, function.result).is_some())
        || inventory.owners > 1 && !product
        || !product
            && function.locals[..function.parameters].iter().any(|&ty| {
                matches!(ty, Ty::Storage { .. })
                    && storage::scalar_element(ty).is_none()
                    && record_writes::owner_element(program, ty).is_none()
            })
        || function
            .calls
            .iter()
            .any(|id| !callees.contains(id) && !transfers.contains_key(id))
        || (inventory.owners != 0 || function.host_io)
            && function.locals[..function.parameters]
                .iter()
                .enumerate()
                .any(|(slot, &ty)| native_record_view(ty) && !entry_fields.contains_key(&slot))
        || function
            .locals
            .iter()
            .any(|&ty| !admits_value(program, function, ty))
    {
        return Err(OUTSIDE.into());
    }
    if function.locals.contains(&Ty::ByteRegion)
        && function
            .locals
            .iter()
            .copied()
            .chain([function.result])
            .any(|ty| resource_fields(program, function, ty).is_some())
    {
        return Err(OUTSIDE.into());
    }
    if !product && inventory.records != 0 && (function.host_io || !function.calls.is_empty()) {
        return Err(OUTSIDE.into());
    }
    let mut initial = Path {
        values: vec![None; function.locals.len()],
        facts: Vec::new(),
        foreign_models: foreign_models::Facts::default(),
        reads: BTreeMap::new(),
        immutable_slices: Rc::new(
            function.locals[..function.parameters]
                .iter()
                .enumerate()
                .filter_map(|(slot, &ty)| {
                    (slice_element(ty).is_some() && !mutable_slice(ty)).then_some(slot)
                })
                .collect(),
        ),
        byte_exclusions_active: false,
        deferred_bytes: Vec::new(),
        deferred_clause_count: 0,
        deferred_atom_count: 0,
        byte_exclusions: Vec::new(),
        entry_reads: BTreeMap::new(),
        storage_origin: None,
        owner_product: product,
        scoped_owner: scoped_owned_call,
        entry_record_owners: BTreeMap::new(),
        uncertain_owner_allocations: BTreeSet::new(),
        allocations: tracks_lifetimes.then(|| storage_primitives::Allocations::new(entry_releases)),
        allocation_rejections: BTreeMap::new(),
        divisions: Vec::new(),
        remainders: Vec::new(),
        uniform_arrays: BTreeMap::new(),
        record_reads: BTreeMap::new(),
        fixed_record_cells: BTreeMap::new(),
        record_generation: 0,
        record_owner_epochs: BTreeMap::new(),
        projected_record_havoc: BTreeSet::new(),
        call_record_generation: None,
        paired: pairs::PairState::for_function(function)?,
        heap_edges: Vec::new(),
        chain_facts: Vec::new(),
        record_transposition: None,
        record_permutation_call: None,
        record_prefix_epochs: Vec::new(),
        adjacent: Vec::new(),
        lex_ranks: BTreeMap::new(),
        lex_bounds: Vec::new(),
        proof_binders: BTreeMap::new(),
        record_writes: Vec::new(),
        counted_calls: initial_call_count(function),
        windows: Vec::new(),
        model_facts: Vec::new(),
        row_prefix_facts: Vec::new(),
        row_changes: None,
        prefixes: Vec::new(),
        escaped_prefixes: Vec::new(),
        byte_patterns: Vec::new(),
        radix_fits: Vec::new(),
        folds: Vec::new(),
        fold_prefixes: Vec::new(),
        histories: Vec::new(),
        digests: Vec::new(),
        history_operations: BTreeMap::new(),
        capture_argument: None,
        capture_origins: 0,
        captures: BTreeMap::new(),
        computed_calls: Rc::new(callees.clone()),
        computed_profiles: BTreeMap::new(),
        literal_cells: BTreeMap::new(),
        fold_pairs: Vec::new(),
        borrowed_records: BTreeMap::new(),
        stable_file: None,
        regions: Vec::new(),
        has_written: false,
        frame_writes: Some(Vec::new()),
        source_frames: true,
        word_frame: scalar_write::origin(function)
            .or_else(|| {
                if !tracks_lifetimes {
                    return None;
                }
                let mut candidates = parameters.iter().enumerate().filter_map(|(slot, &ty)| {
                    matches!(
                        storage::scalar_element(ty),
                        Some(Ty::Unsigned(16 | 32 | 64))
                    )
                    .then_some(slot)
                });
                let slot = candidates.next()?;
                candidates.next().is_none().then_some(slot)
            })
            .or_else(|| {
                if function.host_io
                    || !function.proof.writes.is_empty()
                    || !parameters.iter().any(|&ty| {
                        matches!(
                            ty,
                            Ty::Slice {
                                element: Element::Record { .. },
                                mutable: false
                            }
                        )
                    })
                    || !parameters.iter().all(|&ty| {
                        bounds(ty).is_some()
                            || matches!(
                                ty,
                                Ty::Slice {
                                    element: Element::Unsigned(8 | 16 | 32 | 64)
                                        | Element::Record { .. },
                                    mutable: false
                                }
                            )
                    })
                {
                    return None;
                }
                parameters.iter().position(|&ty| {
                    matches!(
                        ty,
                        Ty::Slice {
                            element: Element::Unsigned(16 | 32 | 64),
                            mutable: false
                        }
                    )
                })
            }),
        call_entry_writes: None,
        call_preserved_word_allocation: None,
        call_preserved_ranges: None,
        subviews: 0,
        next_symbol: 0,
    };
    initial.row_changes = (entry_releases || uses_owned_calls).then(Vec::new);
    let mut entry = Vec::with_capacity(function.parameters);
    let mut tagged = None;
    let mut next_origin = function.parameters;
    for (slot, &ty) in function.locals[..function.parameters].iter().enumerate() {
        if enum_maximum(program, ty).is_none()
            && let Some(variants) = scalar_variant_layout(program, ty)
        {
            if tagged.replace((slot, ty, variants)).is_some()
                || entry_ranges.get(slot).is_some_and(Option::is_some)
            {
                return Err(OUTSIDE.into());
            }
            // Filled with a specific declared variant before proof execution.
            entry.push(Value::Scalar(Linear::constant(0)));
            continue;
        }
        let value = if let Some((minimum, maximum)) = entry_ranges.get(slot).copied().flatten() {
            Value::Scalar(initial.fresh_in_range(minimum, maximum)?)
        } else if !product && let Some(element) = storage::scalar_element(ty) {
            initial.storage_origin = Some(slot);
            Value::Storage(Box::new(storage::Storage::new_typed(
                &mut initial,
                slot,
                element,
                None,
            )?))
        } else if let Some(element) = owner_product::element(program, ty) {
            let fields = record_writes::owner_element(program, ty)
                .map(|record| record_writes::owner_fields(program, record))
                .transpose()?;
            let record = fields.is_some();
            let owner = storage::Storage::new_typed(&mut initial, slot, element, fields)?;
            if (exact_record_allocation || scoped_owned_call) && record {
                initial
                    .entry_record_owners
                    .insert(owner.origin, owner.length.clone());
            }
            Value::Storage(Box::new(owner))
        } else if (product || owner_product::foreign_wrapper(program, ty, provider))
            && matches!(
                owner_product::layout_in(program, ty, provider),
                Some(crate::ir::OwnedFields::Record(_))
            )
        {
            owner_product::entry(program, ty, provider, &mut initial, &mut next_origin)?
        } else if let Some(underlying) =
            owner_product::delegated_shared_owner(program, ty, provider)
        {
            Value::OwnedStorage {
                ty: ty.record_pointee().ok_or(OUTSIDE)?,
                tag: None,
                fields: vec![storage::Field {
                    offset: 0,
                    ty: underlying,
                    value: Value::ForeignLoan {
                        owner: initial.foreign_models.fresh(program, underlying)?,
                        origin: slot,
                        mutable: false,
                        local_owned: false,
                    },
                }],
            }
        } else if let Some(fields) = owner_product::borrowed_layout(program, function, ty) {
            owner_product::borrowed_entry(program, fields, &mut initial, &mut next_origin)?
        } else if ty == Ty::ByteRegion {
            let extent = initial.fresh(Ty::Unsigned(64))?;
            regions::create(&mut initial, extent)?
        } else if let Some(maximum) = enum_maximum(program, ty) {
            Value::Discriminant {
                ty,
                ordinal: initial.fresh_in_range(0, maximum)?,
            }
        } else if let Some(fields) = typed_record_fields(program, function, ty) {
            Value::Record(
                fields
                    .iter()
                    .map(|&ty| initial.fresh_cell(program, ty))
                    .collect::<Check<_>>()?,
            )
        } else if foreign_resource(program, function, ty) {
            Value::ForeignOwner(initial.foreign_models.fresh(program, ty)?)
        } else if foreign_resource_borrow(program, function, ty) {
            let referent = ty.record_pointee().ok_or(OUTSIDE)?;
            Value::ForeignLoan {
                owner: initial.foreign_models.fresh(program, referent)?,
                origin: slot,
                mutable: ty.borrow_mutability().ok_or(OUTSIDE)?,
                local_owned: false,
            }
        } else if ty.record_pointee().is_some() {
            let fields = borrowed_record_fields(program, function, ty).ok_or(OUTSIDE)?;
            let owner_fields = owner_product::borrowed_wrapper_fields(program, ty, provider);
            records::entry(program, &mut initial, slot, ty, &fields, owner_fields)?
        } else if let Some(element) = slice_element(ty) {
            let record_fields = if matches!(element, Ty::Aggregate { .. }) {
                if let Some(fields) = entry_fields.get(&slot) {
                    if fields.len() != element.words() {
                        return Err(OUTSIDE.into());
                    }
                    Some(RecordFields {
                        cells: fields.clone(),
                        whole: false,
                        native_mutable: false,
                    })
                } else {
                    let fields = record_fields(program, element).ok_or(OUTSIDE)?;
                    let cells = fields
                        .iter()
                        .map(|&ty| {
                            bounds(ty)
                                .map(|range| Some(RecordField { ty, range }))
                                .ok_or(OUTSIDE.into())
                        })
                        .collect::<Check<_>>()?;
                    Some(RecordFields {
                        cells,
                        whole: true,
                        native_mutable: mutable_slice(ty),
                    })
                }
            } else {
                None
            };
            Value::Slice(Slice {
                origin: slot,
                offset: Linear::constant(0),
                length: initial.fresh(Ty::Unsigned(64))?,
                element,
                record_fields,
                mutable: mutable_slice(ty),
            })
        } else {
            Value::Scalar(initial.fresh(ty)?)
        };
        initial.values[slot] = Some(value.clone());
        entry.push(value);
    }
    if let Some(allocations) = &mut initial.allocations {
        allocations.seed(&entry)?;
    }
    if tracks_lifetimes || exact_record_allocation {
        for value in &entry {
            storage_primitives::entry_bounds(value, &mut initial.facts)?;
        }
    }
    capture::entry(
        &mut initial,
        &function.proof.requires,
        &function.locals[..function.parameters],
        &entry,
    )?;
    if tagged.is_some()
        && matches!(
            function.proof.requires.first(),
            Some(Predicate::StableFile(_))
        )
    {
        return Err(OUTSIDE.into());
    }
    stable_file::seed(program, function, &mut initial)?;
    let variants = if let Some((slot, ty, layout)) = tagged {
        fresh_results(
            initial,
            ty,
            &ResultShape::Tagged {
                program,
                variants: layout,
            },
            &[],
        )?
        .into_iter()
        .map(|(path, value)| (path, Some((slot, value))))
        .collect()
    } else {
        vec![(initial, None)]
    };
    let mut roots = BTreeMap::new();
    let mut remaining = STEPS;
    for (mut initial, variant) in variants {
        if let Some((slot, value)) = variant {
            entry[slot] = value.clone();
            initial.values[slot] = Some(value);
        }
        let mut plan = Planner {
            program,
            callees,
            transfers,
            function,
            entry: &entry,
            projected_calls,
            nominal_layout,
            published,
            ordinary_guarantee,
            roots,
            remaining,
        };
        let paths = plan.clauses(&function.proof.requires, vec![initial], false)?;
        for (path, value) in plan.block(&function.body, paths)? {
            plan.exit(path, value)?;
        }
        roots = plan.roots;
        remaining = plan.remaining;
    }
    Ok(roots.into_values().collect())
}

#[derive(Clone)]
enum Value {
    // A checked call can return a copyable payload that this traversal never observes.
    UnobservedCopy,
    Scalar(Linear),
    Discriminant {
        ty: Ty,
        ordinal: Linear,
    },
    Record(Vec<Linear>),
    Tagged {
        tag: u64,
        fields: Vec<Option<Linear>>,
    },
    Slice(Slice),
    Storage(Box<storage::Storage>),
    OpaqueStorage {
        origin: usize,
        element: Ty,
    },
    OwnedStorage {
        ty: Ty,
        tag: Option<u64>,
        fields: Vec<storage::Field>,
    },
    BorrowedStorageProduct(Vec<BorrowedStorageField>),
    Reference(records::Reference),
    ForeignLoan {
        owner: foreign_models::Owner,
        origin: usize,
        mutable: bool,
        local_owned: bool,
    },
    ForeignOwner(foreign_models::Owner),
    OwnedInlineBytes {
        ty: Ty,
        view: Slice,
    },
    Region(regions::Region),
}

#[derive(Clone, Copy)]
struct RecordField {
    ty: Ty,
    range: (i128, i128),
}

#[derive(Clone)]
struct RecordFields {
    cells: Vec<Option<RecordField>>,
    whole: bool,
    native_mutable: bool,
}

impl RecordFields {
    fn field(&self, offset: usize) -> Option<RecordField> {
        self.cells.get(offset).copied().flatten()
    }
}

#[derive(Clone)]
struct Slice {
    origin: usize,
    offset: Linear,
    length: Linear,
    element: Ty,
    record_fields: Option<RecordFields>,
    mutable: bool,
}

#[derive(Clone)]
struct BorrowedStorageField {
    offset: usize,
    view: Slice,
    capacity: Linear,
}

impl Value {
    fn project(&self, program: &Program, ty: Ty, offset: usize) -> Check<Value> {
        if matches!(self, Self::OwnedStorage { .. }) {
            return self.storage_projection(ty, offset);
        }
        if let Some(fields) = record_fields(program, ty) {
            let cells = (0..fields.len())
                .map(|index| self.field(offset + index))
                .collect::<Check<Vec<_>>>()?;
            return Ok(Value::Record(cells));
        }
        cell_bounds(program, ty).ok_or(OUTSIDE)?;
        Ok(Self::from_cell(program, ty, self.field(offset)?))
    }

    fn scalar(self) -> Check<Linear> {
        match self {
            Self::Scalar(value) => Ok(value),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn from_cell(program: &Program, ty: Ty, cell: Linear) -> Self {
        if enum_maximum(program, ty).is_some() {
            Self::Discriminant { ty, ordinal: cell }
        } else {
            Self::Scalar(cell)
        }
    }

    fn into_cell(self, ty: Ty) -> Check<Linear> {
        match self {
            Self::Discriminant {
                ty: actual,
                ordinal,
            } if actual == ty => Ok(ordinal),
            Self::Scalar(value) if bounds(ty).is_some() => Ok(value),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn field(&self, offset: usize) -> Check<Linear> {
        match self {
            Self::OwnedStorage { .. } | Self::Storage(_) => self.storage_scalar(offset),
            Self::BorrowedStorageProduct(fields) => fields
                .iter()
                .find_map(|field| match offset.checked_sub(field.offset) {
                    Some(1) => Some(field.view.length.clone()),
                    Some(2) => Some(field.capacity.clone()),
                    _ => None,
                })
                .ok_or_else(|| OUTSIDE.into()),
            Self::Record(fields) => fields.get(offset).cloned().ok_or_else(|| OUTSIDE.into()),
            Self::Tagged { fields, .. } => fields
                .get(offset)
                .cloned()
                .flatten()
                .ok_or_else(|| OUTSIDE.into()),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn slice(self) -> Check<Slice> {
        match self {
            Self::Slice(slice) => Ok(slice),
            Self::Storage(owner) if matches!(owner.element, Ty::Aggregate { .. }) => {
                Ok(owner.view())
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn storage_view(self, offset: Option<usize>) -> Check<Slice> {
        if let Self::BorrowedStorageProduct(fields) = self {
            return fields
                .into_iter()
                .find_map(|field| (Some(field.offset) == offset).then_some(field.view))
                .ok_or_else(|| OUTSIDE.into());
        }
        Ok(self.storage_at(offset)?.view())
    }

    fn inline_array(self, offset: usize, length: usize) -> Check<Slice> {
        if let Self::OwnedInlineBytes { view, .. } = self {
            if offset == 0 && view.length == Linear::constant(length as i128) {
                return Ok(view);
            }
            return Err(OUTSIDE.into());
        }
        let Self::Reference(reference) = self else {
            return Err(OUTSIDE.into());
        };
        let field = reference.types.get(offset).copied().ok_or(OUTSIDE)?;
        let (element, extent) = literal_array(field).ok_or(OUTSIDE)?;
        if extent != length {
            return Err(OUTSIDE.into());
        }
        Ok(Slice {
            origin: reference.origin,
            offset: Linear::constant(0),
            length: Linear::constant(length as i128),
            element,
            record_fields: None,
            mutable: reference.mutable,
        })
    }

    fn inline_bytes(self, offset: usize, length: usize) -> Check<Slice> {
        let view = self.inline_array(offset, length)?;
        if view.element != Ty::Unsigned(8) {
            return Err(OUTSIDE.into());
        }
        Ok(view)
    }

    fn extent(self) -> Check<Linear> {
        match self {
            Self::Region(region) => Ok(region.extent),
            Self::Storage(owner) => Ok(owner.length),
            other => Ok(other.slice()?.length),
        }
    }
}

#[derive(Clone)]
struct Path {
    values: Vec<Option<Value>>,
    facts: Vec<Linear>,
    foreign_models: foreign_models::Facts,
    reads: BTreeMap<(usize, Linear), Linear>,
    immutable_slices: Rc<BTreeSet<usize>>,
    byte_exclusions_active: bool,
    deferred_bytes: Vec<deferred_bytes::Fact>,
    deferred_clause_count: usize,
    deferred_atom_count: usize,
    byte_exclusions: Vec<(usize, i128)>,
    entry_reads: BTreeMap<(usize, Linear), Linear>,
    storage_origin: Option<usize>,
    owner_product: bool,
    scoped_owner: bool,
    entry_record_owners: BTreeMap<usize, Linear>,
    uncertain_owner_allocations: BTreeSet<usize>,
    allocations: Option<storage_primitives::Allocations>,
    allocation_rejections: BTreeMap<Linear, Option<Linear>>,
    divisions: Vec<division::Decomposition>,
    remainders: Vec<division::Remainder>,
    uniform_arrays: BTreeMap<usize, Linear>,
    record_reads: BTreeMap<(usize, u32, Linear), Vec<Option<Linear>>>,
    fixed_record_cells: BTreeMap<usize, Vec<Linear>>,
    record_generation: u32,
    record_owner_epochs: BTreeMap<usize, u32>,
    projected_record_havoc: BTreeSet<usize>,
    call_record_generation: Option<u32>,
    paired: Option<pairs::PairState>,
    heap_edges: Vec<heap_edges::HeapEdge>,
    chain_facts: Vec<chain::Fact>,
    record_transposition: Option<usize>,
    record_permutation_call: Option<record_writes::PermutationCall>,
    record_prefix_epochs: Vec<record_writes::PrefixEpoch>,
    adjacent: Vec<adjacent::Adjacent>,
    lex_ranks: BTreeMap<lex::RankKey, Linear>,
    lex_bounds: Vec<lex::Bound>,
    proof_binders: BTreeMap<usize, Linear>,
    record_writes: Vec<record_writes::Store>,
    counted_calls: Option<Linear>,
    windows: Vec<windows::EqualWindow>,
    model_facts: Vec<model_facts::Fact>,
    row_prefix_facts: Vec<row_prefix::Fact>,
    row_changes: Option<Vec<row_prefix::Change>>,
    prefixes: Vec<prefixes::Prefix>,
    escaped_prefixes: Vec<escaped_prefix::EscapedPrefix>,
    byte_patterns: Vec<byte_pattern::Fact>,
    radix_fits: Vec<radix::Fact>,
    folds: Vec<fold::Fold>,
    fold_prefixes: Vec<fold_prefix::Fact>,
    histories: Vec<history::Fact>,
    digests: Vec<history::DigestFact>,
    history_operations: BTreeMap<usize, crate::ir::Element>,
    capture_argument: Option<usize>,
    capture_origins: usize,
    captures: BTreeMap<usize, capture::Capture>,
    computed_calls: Rc<BTreeSet<usize>>,
    computed_profiles: BTreeMap<(usize, usize), history::ComputedProfile>,
    literal_cells: BTreeMap<usize, Vec<Linear>>,
    fold_pairs: Vec<fold::FoldPair>,
    borrowed_records: BTreeMap<usize, Vec<Linear>>,
    stable_file: Option<stable_file::StableFile>,
    regions: Vec<regions::Allocation>,
    has_written: bool,
    // Writes to borrowed views since function entry. Havoc drops history
    // and keeps only independently admitted relations.
    frame_writes: Option<Vec<windows::WriteWindow>>,
    source_frames: bool,
    word_frame: Option<usize>,
    call_entry_writes: Option<Vec<windows::WriteWindow>>,
    call_preserved_word_allocation: Option<usize>,
    call_preserved_ranges: Option<Vec<windows::WriteWindow>>,
    subviews: usize,
    next_symbol: usize,
}

impl Path {
    fn value(&self, slot: usize) -> Check<Value> {
        self.values
            .get(slot)
            .and_then(Clone::clone)
            .ok_or_else(|| OUTSIDE.into())
    }

    fn fresh(&mut self, ty: Ty) -> Check<Linear> {
        let (minimum, maximum) = bounds(ty).ok_or(OUTSIDE)?;
        self.fresh_in_range(minimum, maximum)
    }

    fn fresh_cell(&mut self, program: &Program, ty: Ty) -> Check<Linear> {
        let (minimum, maximum) = record_cell_bounds(program, ty).ok_or(OUTSIDE)?;
        self.fresh_in_range(minimum, maximum)
    }

    fn fresh_in_range(&mut self, minimum: i128, maximum: i128) -> Check<Linear> {
        let value = self.fresh_symbol()?;
        self.facts
            .push(value.clone().sub(Linear::constant(minimum))?);
        self.facts
            .push(Linear::constant(maximum).sub(value.clone())?);
        Ok(value)
    }

    fn fresh_nonnegative(&mut self) -> Check<Linear> {
        let value = self.fresh_symbol()?;
        self.facts.push(value.clone());
        Ok(value)
    }

    fn fresh_symbol(&mut self) -> Check<Linear> {
        if self.next_symbol >= 128 {
            return Err(SPENT.into());
        }
        let value = Linear::symbol(self.next_symbol);
        self.next_symbol += 1;
        Ok(value)
    }

    fn read(
        &mut self,
        slice: Slice,
        index: Linear,
        ty: Ty,
        entry: bool,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<Linear> {
        if self
            .paired
            .as_ref()
            .is_some_and(|pair| pair.contains(slice.origin))
        {
            return pairs::read(self, &slice, index, entry, roots);
        }
        let snapshot = slice.origin < LITERAL_ORIGIN
            && slice.mutable
            && (ty == Ty::Unsigned(8) || scalar_write::tracked(self, slice.origin, ty));
        if ty != slice.element
            || entry
                && (slice.origin >= LITERAL_ORIGIN
                    || slice.mutable && !snapshot && self.has_written)
        {
            return Err(OUTSIDE.into());
        }
        self.check_index(&slice, &index, roots)?;
        if let Some(initializer) = self.uniform_arrays.get(&slice.origin) {
            return Ok(initializer.clone());
        }
        let key = (slice.origin, slice.offset.add(index)?);
        if !entry
            && !self.history_operations.is_empty()
            && let Some(value) = history::initialized_cell(self, key.0, &key.1)
        {
            return Ok(value.clone());
        }
        let same_entry = snapshot && windows::entry_byte_preserved(self, key.0, &key.1)?;
        if entry
            && snapshot
            && !self.source_frames
            && !windows::entry_byte_matches_call(self, key.0, &key.1)?
        {
            return Err(OUTSIDE.into());
        }
        let observation = if entry && snapshot {
            self.entry_reads
                .get(&key)
                .or_else(|| same_entry.then(|| self.reads.get(&key)).flatten())
        } else {
            self.reads
                .get(&key)
                .or_else(|| same_entry.then(|| self.entry_reads.get(&key)).flatten())
        };
        let mut observed = observation.cloned();
        // Reuse a current observation at an equal index. A mutable
        // store or call has already removed invalidated observations.
        if observed.is_none()
            && !entry
            && (slice.mutable && self.has_written || !slice.mutable && ty == Ty::Unsigned(64))
        {
            for ((origin, index), value) in &self.reads {
                if *origin == key.0 && windows::direct_equality(self, index, &key.1)? {
                    observed = Some(value.clone());
                    break;
                }
            }
        }
        if ty == Ty::Unsigned(8)
            && (!slice.mutable || (!entry && self.deferred_clause_count != 0))
            && !self.windows.is_empty()
        {
            observed = windows::read_byte(self, key.0, &key.1, observed)?;
        }
        let value = match observed {
            Some(value) => value,
            None => self.fresh(ty)?,
        };
        if !entry && self.storage_origin == Some(key.0) {
            windows::remember_storage_snapshot_point(self, key.0, &key.1, &value)?;
        }
        if entry && snapshot || same_entry {
            self.entry_reads
                .entry(key.clone())
                .or_insert_with(|| value.clone());
        }
        if !entry || !snapshot || same_entry {
            self.reads.entry(key).or_insert_with(|| value.clone());
            deferred_bytes::activate(self)?;
        }
        Ok(value)
    }

    fn record_epoch(&self, old: bool) -> Check<u32> {
        if !old {
            return Ok(self.record_generation);
        }
        if self.source_frames {
            return Ok(0);
        }
        self.call_record_generation.ok_or_else(|| OUTSIDE.into())
    }

    fn read_record(
        &mut self,
        slice: &Slice,
        index: Linear,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<Vec<Linear>> {
        let fields = slice
            .record_fields
            .as_ref()
            .filter(|fields| fields.whole)
            .ok_or(OUTSIDE)?;
        if let Some(cells) = self.fixed_record_cells.get(&slice.origin) {
            if slice.offset != Linear::constant(0) || slice.length != Linear::constant(1) {
                return Err(OUTSIDE.into());
            }
            self.check_index(slice, &index, roots)?;
            return Ok(cells.clone());
        }
        if slice.mutable && !fields.native_mutable {
            return Err(OUTSIDE.into());
        }
        self.check_index(slice, &index, roots)?;
        let index = slice.offset.clone().add(index)?;
        fields
            .cells
            .iter()
            .enumerate()
            .map(|(offset, cell)| {
                if fields.native_mutable
                    && let Some(value) = record_writes::forward(
                        self,
                        slice.origin,
                        &index,
                        offset,
                        self.record_generation,
                    )?
                {
                    return Ok(value);
                }
                self.observe_field(
                    slice.origin,
                    &index,
                    offset,
                    cell.ok_or(OUTSIDE)?,
                    fields.cells.len(),
                    fields.native_mutable.then_some(self.record_generation),
                )
            })
            .collect()
    }

    fn read_record_field(
        &mut self,
        slice: &Slice,
        index: Linear,
        offset: usize,
        ty: Ty,
        old: bool,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<Linear> {
        self.read_record_field_observation(slice, index, offset, ty, old, false, roots)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_record_field_observation(
        &mut self,
        slice: &Slice,
        index: Linear,
        offset: usize,
        ty: Ty,
        old: bool,
        runtime: bool,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<Linear> {
        if old && self.projected_record_havoc.contains(&slice.origin) {
            return Err(OUTSIDE.into());
        }
        let fields = slice.record_fields.as_ref().ok_or(OUTSIDE)?;
        let cell = fields
            .field(offset)
            .filter(|cell| cell.ty == ty)
            .ok_or(OUTSIDE)?;
        if fields.whole && !fields.native_mutable {
            return Ok(self.read_record(slice, index, roots)?[offset].clone());
        }
        self.check_index(slice, &index, roots)?;
        let index = slice.offset.clone().add(index)?;
        let generation = if fields.native_mutable {
            Some(self.record_epoch(old)?)
        } else if let Some(&version) = self.record_owner_epochs.get(&slice.origin) {
            if old && !self.source_frames {
                return Err(OUTSIDE.into());
            }
            Some(if old { 0 } else { version })
        } else {
            None
        };
        let from_store = if fields.native_mutable {
            !old || !self.source_frames
        } else {
            !old
        };
        if from_store {
            match record_writes::forward(
                self,
                slice.origin,
                &index,
                offset,
                generation.unwrap_or(0),
            ) {
                Ok(Some(value)) => return Ok(value),
                Ok(None) => {}
                Err(_)
                    if runtime
                        && slice.mutable
                        && !fields.whole
                        && !fields.native_mutable
                        && !self.owner_product
                        && self.allocations.is_none()
                        && !self.record_owner_epochs.contains_key(&slice.origin) =>
                {
                    // A possible alias invalidates the entry observation. A fresh
                    // in-range value records no equality to either candidate.
                    return self.fresh_in_range(cell.range.0, cell.range.1);
                }
                Err(error) => return Err(error),
            }
        }
        self.observe_field(
            slice.origin,
            &index,
            offset,
            cell,
            fields.cells.len(),
            generation,
        )
    }

    fn observe_field(
        &mut self,
        origin: usize,
        index: &Linear,
        offset: usize,
        cell: RecordField,
        width: usize,
        record_generation: Option<u32>,
    ) -> Check<Linear> {
        let generation = match record_generation {
            Some(epoch) => record_writes::observation_epoch(self, origin, index, epoch)?,
            None => 0,
        };
        let key = (origin, generation, index.clone());
        let exact = self
            .record_reads
            .get(&key)
            .and_then(|fields| fields.get(offset))
            .and_then(Option::as_ref)
            .cloned();
        if !self.scoped_owner
            && let Some(value) = exact
        {
            return Ok(value);
        }
        if record_generation.is_some() || self.scoped_owner {
            for ((observed_origin, observed_generation, observed_index), fields) in
                &self.record_reads
            {
                if *observed_origin == origin
                    && *observed_generation == generation
                    && observed_index != index
                    && let Some(value) = fields[offset].as_ref()
                    && windows::direct_equality(self, observed_index, index)?
                {
                    if let Some(prior) = &exact {
                        // A guard can equate two indices after both reads.
                        // Keep the earlier observations consistent with that equality.
                        let equality = prior.clone().sub(value.clone())?;
                        for fact in [equality.clone(), equality.scale(-1)?] {
                            if !known_inequality(&self.facts, &fact) {
                                self.facts.push(fact);
                            }
                        }
                    }
                    return Ok(value.clone());
                }
            }
        }
        if let Some(value) = exact {
            return Ok(value);
        }
        let value = self.fresh_in_range(cell.range.0, cell.range.1)?;
        let fields = self
            .record_reads
            .entry(key)
            .or_insert_with(|| vec![None; width]);
        fields[offset] = Some(value.clone());
        Ok(value)
    }

    fn check_index(
        &self,
        slice: &Slice,
        index: &Linear,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<()> {
        record_goal(roots, &self.facts, index.clone())?;
        let bound = slice
            .length
            .clone()
            .sub(index.clone())?
            .sub(Linear::constant(1))?;
        record_goal(roots, &self.facts, bound)
    }

    fn fact(mut self, row: Linear) -> Check<Option<Self>> {
        if row.terms.is_empty() {
            return Ok((row.constant >= 0).then_some(self));
        }
        let complement = Linear::constant(-1).sub(row.clone())?;
        if self
            .facts
            .iter()
            .any(|fact| fact.terms == complement.terms && fact.constant <= complement.constant)
            || covers_difference_chain(&self.facts, &complement)
            || (self.paired.is_some() || !self.lex_ranks.is_empty())
                && known_inequality(&self.facts, &complement)
        {
            return Ok(None);
        }
        if let Some(equality) = byte_literal_equality(&row)
            && self.byte_exclusions.contains(&equality)
            && known_inequality(&self.facts, &row.clone().scale(-1)?)
        {
            return Ok(None);
        }
        if !self.facts.contains(&row) {
            self.facts.push(row);
            deferred_bytes::activate(&mut self)?;
        }
        Ok(Some(self))
    }
}

type Values = Vec<(Path, Value)>;
type Conditions = Vec<(Path, bool)>;

pub(crate) struct ContractApplication {
    pub(crate) preconditions: Vec<Judgment>,
    pub(crate) paths: Vec<AffineReturn>,
}

pub(crate) struct AffineReturn {
    pub(crate) facts: Vec<Linear>,
    pub(crate) result: Linear,
    pub(crate) next_symbol: usize,
}

/// Apply the independently checked contract of a resolved scalar callee.
/// The caller supplies typed actuals and the first unused affine symbol.
/// It must discharge every precondition judgment before relying on any
/// returned path, and check the callee's own evidence before admission.
pub(crate) fn apply_contract(
    callee: &Function,
    actuals: &[Linear],
    facts: Vec<Linear>,
    next_symbol: usize,
    remaining: &mut usize,
) -> Check<ContractApplication> {
    if callee.locals[..callee.parameters]
        .iter()
        .any(|&ty| bounds(ty).is_none())
    {
        return Err(OUTSIDE.into());
    }
    let actuals = actuals
        .iter()
        .cloned()
        .map(Value::Scalar)
        .collect::<Vec<_>>();
    let input = Path {
        storage_origin: None,
        owner_product: false,
        scoped_owner: false,
        entry_record_owners: BTreeMap::new(),
        uncertain_owner_allocations: BTreeSet::new(),
        allocations: None,
        allocation_rejections: BTreeMap::new(),
        divisions: Vec::new(),
        remainders: Vec::new(),
        values: Vec::new(),
        facts,
        foreign_models: foreign_models::Facts::default(),
        reads: BTreeMap::new(),
        immutable_slices: Rc::default(),
        byte_exclusions_active: false,
        deferred_bytes: Vec::new(),
        deferred_clause_count: 0,
        deferred_atom_count: 0,
        byte_exclusions: Vec::new(),
        entry_reads: BTreeMap::new(),
        uniform_arrays: BTreeMap::new(),
        record_reads: BTreeMap::new(),
        fixed_record_cells: BTreeMap::new(),
        record_generation: 0,
        record_owner_epochs: BTreeMap::new(),
        projected_record_havoc: BTreeSet::new(),
        call_record_generation: None,
        paired: None,
        heap_edges: Vec::new(),
        chain_facts: Vec::new(),
        record_transposition: None,
        record_permutation_call: None,
        record_prefix_epochs: Vec::new(),
        adjacent: Vec::new(),
        lex_ranks: BTreeMap::new(),
        lex_bounds: Vec::new(),
        proof_binders: BTreeMap::new(),
        record_writes: Vec::new(),
        counted_calls: None,
        windows: Vec::new(),
        model_facts: Vec::new(),
        row_prefix_facts: Vec::new(),
        row_changes: None,
        prefixes: Vec::new(),
        escaped_prefixes: Vec::new(),
        byte_patterns: Vec::new(),
        radix_fits: Vec::new(),
        folds: Vec::new(),
        fold_prefixes: Vec::new(),
        histories: Vec::new(),
        digests: Vec::new(),
        history_operations: BTreeMap::new(),
        capture_argument: None,
        capture_origins: 0,
        captures: BTreeMap::new(),
        computed_calls: Rc::default(),
        computed_profiles: BTreeMap::new(),
        literal_cells: BTreeMap::new(),
        fold_pairs: Vec::new(),
        borrowed_records: BTreeMap::new(),
        stable_file: None,
        regions: Vec::new(),
        has_written: false,
        frame_writes: Some(Vec::new()),
        source_frames: true,
        word_frame: None,
        call_entry_writes: None,
        call_preserved_word_allocation: None,
        call_preserved_ranges: None,
        subviews: 0,
        next_symbol,
    };
    let (preconditions, paths) = apply_value_contract(
        callee,
        &ResultShape::Scalar,
        actuals,
        input,
        remaining,
        false,
        true,
    )?;
    Ok(ContractApplication {
        preconditions,
        paths: paths
            .into_iter()
            .map(|(path, result)| {
                Ok(AffineReturn {
                    facts: path.facts,
                    result: result.scalar()?,
                    next_symbol: path.next_symbol,
                })
            })
            .collect::<Check<_>>()?,
    })
}

#[derive(Clone, Copy)]
enum NominalResult<'a> {
    Record { ty: Ty, fields: &'a [Ty] },
    Tagged(&'a [Vec<(usize, Ty)>]),
}

enum ResultShape<'a> {
    OwnedCall(&'a Program, owner_call::Mode),
    RecordPair(&'a Program, record_pair::Pair),
    OwnedStorage(&'a Program),
    RecordOwner(&'a Program),
    RecordPointWrite(record_writes::call::PointWrite),
    RecordMove(&'a Program),
    RecordAppend(&'a Program),
    OpaqueOwnerProduct(&'a Program),
    PackedOwner,
    Scalar,
    Discriminant(i128),
    Record(Vec<(i128, i128)>),
    Tagged {
        program: &'a Program,
        variants: &'a [Vec<(usize, Ty)>],
    },
    ProjectedIndexOption,
    ProjectedScalar,
    ProjectedRecordOption(&'a [(i128, i128)]),
    ForeignOwner(&'a Program),
    ForeignChoice {
        program: &'a Program,
        caller: &'a Function,
        variants: &'a [Vec<(usize, Ty)>],
    },
}

fn call_result_shape<'a>(program: &'a Program, callee: &Function) -> Check<ResultShape<'a>> {
    let result = callee.result;
    if let Some(mode) = owner_call::classify(program, callee)? {
        return Ok(ResultShape::OwnedCall(program, mode));
    }
    if record_append::admitted(program, callee) {
        return Ok(ResultShape::RecordAppend(program));
    }
    if record_move::admitted(program, callee) {
        return Ok(ResultShape::RecordMove(program));
    }
    if record_writes::call::admitted(program, callee) {
        return Ok(ResultShape::RecordOwner(program));
    }
    if owner_forward::pack_shape(program, callee).is_some() {
        return Ok(ResultShape::PackedOwner);
    }
    if owner_forward::admitted(program, callee) {
        return Ok(ResultShape::OpaqueOwnerProduct(program));
    }
    if storage::scalar_element(result).is_some() || storage::owned_layout(program, result).is_some()
    {
        return Ok(ResultShape::OwnedStorage(program));
    }
    if result == Ty::Unit || bounds(result).is_some() {
        return Ok(ResultShape::Scalar);
    }
    if let Some(maximum) = enum_maximum(program, result) {
        return Ok(ResultShape::Discriminant(maximum));
    }
    if let Some(fields) = typed_record_fields(program, callee, result) {
        return Ok(ResultShape::Record(
            fields
                .iter()
                .map(|&ty| record_cell_bounds(program, ty).ok_or(OUTSIDE.into()))
                .collect::<Check<_>>()?,
        ));
    }
    Ok(ResultShape::Tagged {
        program,
        variants: scalar_variant_layout(program, result).ok_or(OUTSIDE)?,
    })
}

fn scalar_variant_layout(program: &Program, ty: Ty) -> Option<&[Vec<(usize, Ty)>]> {
    let Ty::Aggregate { id, .. } = ty else {
        return None;
    };
    let variants = program.flat_scalar_variants.get(&id)?;
    (!variants.is_empty() && variants.len() <= MAX_TAGGED_VARIANTS).then_some(variants)
}

fn fresh_results(
    mut path: Path,
    result: Ty,
    shape: &ResultShape<'_>,
    actuals: &[Value],
) -> Check<Values> {
    match shape {
        ResultShape::OwnedCall(program, mode) => {
            owner_call::results(program, path, result, actuals, *mode)
        }
        ResultShape::RecordPair(program, pair) => {
            record_pair::results(program, path, result, actuals, pair)
        }
        ResultShape::RecordOwner(_)
        | ResultShape::RecordMove(_)
        | ResultShape::RecordAppend(_)
        | ResultShape::OpaqueOwnerProduct(_)
        | ResultShape::PackedOwner
        | ResultShape::RecordPointWrite(_) => Err(OUTSIDE.into()),
        ResultShape::OwnedStorage(program) => {
            let mut owners = actuals.iter().filter_map(|value| match value {
                Value::Storage(owner) => Some(owner.as_ref()),
                _ => None,
            });
            let owner = owners.next().ok_or(OUTSIDE)?;
            if owners.next().is_some() {
                return Err(OUTSIDE.into());
            }
            if path
                .allocations
                .as_ref()
                .is_some_and(storage_primitives::Allocations::entry_only)
            {
                return storage::fresh_result(program, result, path, owner, owner.allocation);
            }
            let replacement = owner.allocation.checked_add(1).ok_or(OUTSIDE)?;
            let mut returned =
                storage::fresh_result(program, result, path.clone(), owner, owner.allocation)?;
            returned.extend(storage::fresh_result(
                program,
                result,
                path,
                owner,
                replacement,
            )?);
            limit(returned)
        }
        ResultShape::ForeignOwner(program) => {
            let owner = path.foreign_models.fresh(program, result)?;
            Ok(vec![(path, Value::ForeignOwner(owner))])
        }
        ResultShape::ForeignChoice {
            program,
            caller,
            variants,
        } => variants
            .iter()
            .enumerate()
            .map(|(tag, layout)| {
                let mut variant = path.clone();
                let fields = layout
                    .iter()
                    .map(|&(offset, ty)| {
                        let value = if foreign_resource(program, caller, ty) {
                            Value::ForeignOwner(variant.foreign_models.fresh(program, ty)?)
                        } else {
                            let cell = variant.fresh_cell(program, ty)?;
                            Value::from_cell(program, ty, cell)
                        };
                        Ok(storage::Field { offset, ty, value })
                    })
                    .collect::<Check<_>>()?;
                Ok((
                    variant,
                    Value::OwnedStorage {
                        ty: result,
                        tag: Some(tag as u64),
                        fields,
                    },
                ))
            })
            .collect(),
        ResultShape::Scalar | ResultShape::ProjectedScalar => {
            let value = if result == Ty::Unit {
                Linear::constant(0)
            } else {
                path.fresh(result)?
            };
            Ok(vec![(path, Value::Scalar(value))])
        }
        ResultShape::Discriminant(maximum) => {
            let ordinal = path.fresh_in_range(0, *maximum)?;
            Ok(vec![(
                path,
                Value::Discriminant {
                    ty: result,
                    ordinal,
                },
            )])
        }
        ResultShape::Record(fields) => {
            let value = fields
                .iter()
                .map(|&(minimum, maximum)| path.fresh_in_range(minimum, maximum))
                .collect::<Check<_>>()?;
            Ok(vec![(path, Value::Record(value))])
        }
        ResultShape::ProjectedIndexOption | ResultShape::ProjectedRecordOption(_) => {
            let ranges: &[(i128, i128)] = match shape {
                ResultShape::ProjectedRecordOption(fields) => fields,
                _ => &[(0, i128::from(u64::MAX))],
            };
            let absent = Value::Tagged {
                tag: 0,
                fields: vec![None; 1 + ranges.len()],
            };
            let unchanged = path.clone();
            let mut fields = vec![None];
            for &(minimum, maximum) in ranges {
                fields.push(Some(path.fresh_in_range(minimum, maximum)?));
            }
            Ok(vec![
                (unchanged, absent),
                (path, Value::Tagged { tag: 1, fields }),
            ])
        }
        ResultShape::Tagged { program, variants } => variants
            .iter()
            .enumerate()
            .map(|(tag, layout)| {
                let mut variant = path.clone();
                let mut fields = vec![None; result.words()];
                for &(offset, ty) in layout {
                    if offset == 0
                        || fields
                            .get_mut(offset)
                            .ok_or(OUTSIDE)?
                            .replace(variant.fresh_cell(program, ty)?)
                            .is_some()
                    {
                        return Err(OUTSIDE.into());
                    }
                }
                Ok((
                    variant,
                    Value::Tagged {
                        tag: tag as u64,
                        fields,
                    },
                ))
            })
            .collect(),
    }
}

fn readonly_result(callee: &Function, shape: &ResultShape<'_>) -> bool {
    !callee.host_io
        && callee.proof.writes.is_empty()
        && matches!(
            shape,
            ResultShape::Scalar
                | ResultShape::Discriminant(_)
                | ResultShape::Record(_)
                | ResultShape::Tagged { .. }
        )
}

fn readonly_scalar_call(program: &Program, callee: &Function, shape: &ResultShape<'_>) -> bool {
    readonly_result(callee, shape)
        && callee.locals[..callee.parameters].iter().all(|&ty| {
            bounds(ty).is_some()
                || enum_maximum(program, ty).is_some()
                || ty.borrow_mutability() == Some(false)
        })
}

fn readonly_rows_call(callee: &Function, shape: &ResultShape<'_>) -> bool {
    readonly_result(callee, shape)
        && callee.locals[..callee.parameters].iter().any(|&ty| {
            matches!(
                ty,
                Ty::Slice {
                    element: Element::Record { .. },
                    mutable: false,
                }
            )
        })
}

// The complete callee theorem is independently replayed. Retain only
// consequences this interpreter can consume, under the exact returning tag.
fn retain_readonly_rows_post(
    predicate: &Predicate,
    path: Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    tick(remaining)?;
    match predicate {
        Predicate::And(left, right) => {
            let mut outcomes = Vec::new();
            for path in retain_readonly_rows_post(left, path, entry, remaining, roots)? {
                outcomes.extend(retain_readonly_rows_post(
                    right, path, entry, remaining, roots,
                )?);
            }
            limit(outcomes)
        }
        Predicate::ResultMatch {
            local,
            offset: 0,
            arms,
            ..
        } => {
            let Value::Tagged { tag, .. } = path.value(*local)? else {
                return Err(OUTSIDE.into());
            };
            let (_, arm) = arms
                .iter()
                .find(|(ordinal, _)| *ordinal == tag)
                .ok_or(OUTSIDE)?;
            retain_readonly_rows_post(arm, path, entry, remaining, roots)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } if matches!(condition.as_ref(), Predicate::Compare(..)) => {
            let mut outcomes = Vec::new();
            for (path, holds) in
                evaluate_predicate(condition, path, entry, false, remaining, roots)?
            {
                let selected = if holds {
                    then_predicate
                } else {
                    else_predicate
                };
                outcomes.extend(retain_readonly_rows_post(
                    selected, path, entry, remaining, roots,
                )?);
            }
            limit(outcomes)
        }
        Predicate::SameBytes { .. } => windows::assume(predicate, path, entry, remaining, roots),
        Predicate::Truth(_) | Predicate::Compare(..) => {
            retain_true(predicate, path, entry, false, false, remaining, roots)
        }
        Predicate::Quantified(claim)
            if matches!(claim.action, crate::proof::QuantifiedAction::Claim) =>
        {
            let mut path = path;
            model_facts::holds(&mut path, entry, claim, false, false, remaining, roots)?;
            Ok(vec![path])
        }
        Predicate::SequencePrefix(spec)
            if prefixes::is_entry_owner_view(spec, &path, entry, false)?
                || prefixes::immutable_call_record_view(spec, &path, entry)? =>
        {
            retain_true(predicate, path, entry, false, false, remaining, roots)
        }
        _ => Ok(vec![path]),
    }
}

fn apply_value_contract(
    callee: &Function,
    result_shape: &ResultShape<'_>,
    mut actuals: Vec<Value>,
    mut entry_path: Path,
    remaining: &mut usize,
    erased_output: bool,
    use_guarantee: bool,
) -> Check<(Vec<Judgment>, Values)> {
    check_call_signature(callee, result_shape, actuals.len())?;
    if let Some(write) = native_record_call_write(callee, result_shape) {
        let changed = actuals.get(write).ok_or(OUTSIDE)?.clone().slice()?;
        for (slot, argument) in actuals.iter().enumerate() {
            if matches!(
                callee.locals[slot],
                Ty::Slice {
                    element: Element::Record { .. },
                    mutable: false
                }
            ) && argument.clone().slice()?.origin == changed.origin
            {
                return Err(OUTSIDE.into());
            }
        }
    }
    let row_byte_write = row_byte_write_slot(callee, result_shape);
    if let Some(slot) = row_byte_write {
        let output = actuals.get(slot).ok_or(OUTSIDE)?.clone().slice()?;
        if !output.mutable
            || output.element != Ty::Unsigned(8)
            || actuals.iter().enumerate().any(|(index, argument)| {
                index != slot
                    && matches!(argument, Value::Slice(view) if view.origin == output.origin)
            })
        {
            return Err(OUTSIDE.into());
        }
    }
    // The callee has its own slots and observes old parameters at call entry.
    let mut values = vec![None; callee.locals.len()];
    let readonly_rows = readonly_rows_call(callee, result_shape) || row_byte_write.is_some();
    let readonly_views = readonly_rows || matches!(result_shape, ResultShape::OwnedCall(..));
    for (slot, value) in actuals.iter_mut().enumerate() {
        if readonly_views
            && let Value::Slice(slice) = value
            && let Some(fields) = &mut slice.record_fields
        {
            if slice.mutable {
                return Err(OUTSIDE.into());
            }
            if !entry_path.fixed_record_cells.contains_key(&slice.origin) {
                fields.whole = false;
            }
        }
        records::capture(&entry_path, value)?;
        values[slot] = Some(value.clone());
    }
    entry_path.values = values;
    entry_path.source_frames = false;
    entry_path.call_record_generation = Some(entry_path.record_generation);
    entry_path.call_entry_writes = entry_path.frame_writes.clone();
    entry_path.call_preserved_word_allocation = None;
    entry_path.counted_calls = initial_call_count(callee);
    let mut paths = vec![entry_path];
    let mut preconditions = BTreeMap::new();
    for requirement in &callee.proof.requires {
        let mut accepted = Vec::new();
        for path in paths {
            accepted.extend(retain_true(
                requirement,
                path,
                &actuals,
                false,
                true,
                remaining,
                &mut preconditions,
            )?);
        }
        paths = limit(accepted)?;
    }

    let mut outcomes = Vec::new();
    let scalar_append = if matches!(result_shape, ResultShape::OwnedStorage(_))
        && paths.iter().any(|path| path.allocations.is_some())
    {
        scalar_append::summary(callee)
    } else {
        None
    };
    for mut path in paths {
        if matches!(result_shape, ResultShape::PackedOwner) {
            let body = callee.body.tail.as_deref().ok_or(OUTSIDE)?;
            outcomes.push((path, owner_forward::pack_value(body, &actuals)?));
            continue;
        }
        if path.allocations.is_some()
            && let Some(appended) = &scalar_append
        {
            outcomes.push(appended.run(path, &actuals, &mut preconditions)?);
            continue;
        }
        if let ResultShape::OpaqueOwnerProduct(program) = result_shape {
            outcomes.extend(owner_forward::apply(program, callee, path, &actuals)?);
            continue;
        }
        if let ResultShape::RecordAppend(program) = result_shape {
            outcomes.extend(record_append::apply(
                program,
                callee,
                path,
                &actuals,
                remaining,
                &mut preconditions,
            )?);
            continue;
        }
        if let ResultShape::RecordMove(program) = result_shape {
            outcomes.extend(record_move::apply(
                program,
                callee,
                path,
                &actuals,
                remaining,
                &mut preconditions,
            )?);
            continue;
        }
        if let ResultShape::RecordPointWrite(plan) = result_shape {
            outcomes.extend(record_writes::call::apply_point(
                plan,
                &actuals,
                path,
                &mut preconditions,
            )?);
            continue;
        }
        if let ResultShape::RecordOwner(program) = result_shape {
            outcomes.extend(record_writes::call::apply(
                program,
                callee,
                path,
                &actuals,
                remaining,
                &mut preconditions,
            )?);
            continue;
        }
        let row_checkpoint = path.row_changes.as_ref().map(Vec::len);
        path.call_preserved_ranges = Some(Vec::new());
        let writes_slice = callee
            .proof
            .writes
            .iter()
            .any(|&slot| match actuals.get(slot) {
                Some(Value::Slice(_)) => true,
                Some(Value::Reference(reference)) => reference.whole_bytes().is_some(),
                _ => false,
            });
        let owned_input = matches!(result_shape, ResultShape::OwnedStorage(_));
        let byte_frame = if writes_slice || owned_input {
            windows::CallFacts::capture(&path)
        } else {
            None
        };
        for (slot, value) in actuals.iter().enumerate() {
            if owned_input && let Value::Storage(owner) = value {
                let mut whole = owner.view();
                whole.length = owner.capacity.clone();
                windows::forget_view(&mut path, whole)?;
            }
            path.foreign_models
                .invalidate(value, callee.proof.writes.contains(&slot));
            if callee.proof.writes.contains(&slot) {
                match value {
                    Value::Reference(reference) => records::forget(&mut path, reference)?,
                    Value::ForeignLoan { mutable: true, .. } => {}
                    Value::Slice(slice) if record_writes::native_view(slice) => {
                        let prefix = path
                            .record_permutation_call
                            .as_ref()
                            .is_some_and(|call| call.prefix);
                        record_writes::invalidate(
                            &mut path,
                            slice,
                            prefix.then_some(&slice.length),
                        )?;
                    }
                    Value::Slice(slice)
                        if path.scoped_owner && record_writes::projected_view(slice) =>
                    {
                        record_writes::invalidate_owner_view(&mut path, slice)?;
                    }
                    Value::Slice(slice) if record_writes::projected_view(slice) => {
                        record_writes::invalidate_projected(&mut path, slice)
                    }
                    Value::Slice(slice) => windows::forget_view(&mut path, slice.clone())?,
                    _ => return Err(OUTSIDE.into()),
                }
            }
        }
        for (mut path, result) in fresh_results(path, callee.result, result_shape, &actuals)? {
            if let Some((slot, postcondition)) = &callee.proof.ensures
                && use_guarantee
            {
                if matches!(
                    result_shape,
                    ResultShape::OwnedCall(
                        _,
                        owner_call::Mode::Creates | owner_call::Mode::ReplacesWord(_)
                    )
                ) {
                    scalar_write::observe_owned_result(&mut path, &result);
                }
                path.values[*slot] = Some(result.clone());
                if erased_output {
                    capture::fresh_call_result(&mut path, callee)?;
                }
                if path.counted_calls.is_some() {
                    path.counted_calls = Some(path.fresh_nonnegative()?);
                }
                let defer = !erased_output
                    && callee.proof.writes.is_empty()
                    && !owned_input
                    && ranked_loop::indexed_byte_disequalities(postcondition) >= 2;
                let lexical = crate::proof::exact_lex_bool(*slot, postcondition).is_some();
                let paths = if matches!(result_shape, ResultShape::RecordPair(..)) {
                    record_pair::retain(
                        postcondition,
                        path,
                        &actuals,
                        remaining,
                        &mut preconditions,
                    )?
                } else if !erased_output && readonly_rows && !lexical {
                    retain_readonly_rows_post(
                        postcondition,
                        path,
                        &actuals,
                        remaining,
                        &mut preconditions,
                    )?
                } else if defer {
                    path.byte_exclusions_active = true;
                    deferred_bytes::retain(
                        postcondition,
                        path,
                        &actuals,
                        remaining,
                        &mut preconditions,
                    )?
                } else {
                    retain_true(
                        postcondition,
                        path,
                        &actuals,
                        false,
                        false,
                        remaining,
                        &mut preconditions,
                    )?
                };
                for mut path in paths {
                    if let Some(snapshot) = &byte_frame {
                        snapshot.restore(&mut path)?;
                    }
                    row_prefix::restore_call(&mut path, row_checkpoint)?;
                    outcomes.push((path, result.clone()));
                }
            } else {
                outcomes.push((path, result));
            }
        }
    }
    Ok((preconditions.into_values().collect(), limit(outcomes)?))
}

fn native_record_call_write(callee: &Function, shape: &ResultShape<'_>) -> Option<usize> {
    let [slot] = callee.proof.writes.as_slice() else {
        return None;
    };
    (!callee.host_io
        && matches!(shape, ResultShape::Scalar | ResultShape::Record(_))
        && callee
            .locals
            .get(*slot)
            .is_some_and(|&ty| native_record_view(ty)))
    .then_some(*slot)
}

// A scalar helper can serialize immutable rows into one byte view. Call
// admission also checks that the actual byte backing is disjoint from every
// other slice before importing the independently checked helper's guarantee.
fn row_byte_write_slot(callee: &Function, shape: &ResultShape<'_>) -> Option<usize> {
    let [slot] = callee.proof.writes.as_slice() else {
        return None;
    };
    if callee.host_io
        || callee.proof.stream_io
        || *slot >= callee.parameters
        || !matches!(shape, ResultShape::Scalar)
        || bounds(callee.result).is_none()
        || !matches!(
            callee.locals[*slot],
            Ty::Slice {
                element: Element::Unsigned(8),
                mutable: true,
            }
        )
    {
        return None;
    }
    let mut rows = false;
    for (index, &ty) in callee.locals[..callee.parameters].iter().enumerate() {
        if index == *slot {
            continue;
        }
        match ty {
            Ty::Slice {
                element: Element::Record { words: 1..=8, .. },
                mutable: false,
            } => rows = true,
            Ty::Slice {
                element: Element::Unsigned(8),
                mutable: false,
            } => {}
            ty if bounds(ty).is_some() => {}
            _ => return None,
        }
    }
    (rows
        && proof_budget::storage_effects(&callee.body)
            .is_ok_and(|effects| !effects.allocates && !effects.releases))
    .then_some(*slot)
}

fn check_call_signature(callee: &Function, shape: &ResultShape<'_>, actuals: usize) -> Check<()> {
    if !admits_signature(callee)
        || matches!(shape, ResultShape::Scalar | ResultShape::ProjectedScalar)
            && callee.result != Ty::Unit
            && bounds(callee.result).is_none()
        || actuals != callee.parameters
        || callee.locals[..callee.parameters].iter().any(|&ty| {
            ty == Ty::ByteRegion
                || matches!(ty, Ty::Slice { element: Element::Record { .. }, mutable, .. }
                    if !(if mutable { matches!(shape, ResultShape::Scalar | ResultShape::RecordPointWrite(_))
                                      || callee.result == Ty::Unit && matches!(shape, ResultShape::ProjectedScalar)
                                      || matches!(shape, ResultShape::Record(_)) && native_record_view(ty)
                                          && callee.proof.writes.len() == 1 && !callee.host_io }
                          else { matches!(shape, ResultShape::ProjectedIndexOption | ResultShape::ProjectedScalar | ResultShape::ProjectedRecordOption(_) | ResultShape::OwnedCall(..))
                              || readonly_rows_call(callee, shape) || row_byte_write_slot(callee, shape).is_some()
                              || native_record_call_write(callee, shape).is_some()
                              || matches!(shape, ResultShape::Scalar | ResultShape::Tagged { .. })
                                  && scalar_write::origin(callee).is_some() }))
        })
    {
        return Err(OUTSIDE.into());
    }
    Ok(())
}

fn tick(remaining: &mut usize) -> Check<()> {
    *remaining = remaining.checked_sub(1).ok_or(SPENT)?;
    Ok(())
}

fn record_root(roots: &mut BTreeMap<Key, Judgment>, judgment: Judgment) -> Check<()> {
    roots.entry(judgment.key).or_insert(judgment);
    if roots.len() > MAX_PLANNED_ROOTS {
        Err("portable affine declaration exceeds the distinct obligation limit".into())
    } else {
        Ok(())
    }
}

fn difference_endpoints(row: &Linear) -> Option<(Option<usize>, Option<usize>)> {
    let mut positive = None;
    let mut negative = None;
    for (&symbol, &coefficient) in &row.terms {
        match coefficient {
            1 if positive.is_none() => positive = Some(symbol),
            -1 if negative.is_none() => negative = Some(symbol),
            _ => return None,
        }
    }
    (!row.terms.is_empty()).then_some((positive, negative))
}

pub(crate) fn covers_difference_chain(premises: &[Linear], goal: &Linear) -> bool {
    let Some((last, first)) = difference_endpoints(goal) else {
        return false;
    };
    let edges: Vec<_> = premises
        .iter()
        .filter_map(|row| {
            difference_endpoints(row)
                .map(|(destination, source)| (source, destination, row.constant))
        })
        .collect();
    let mut cost = BTreeMap::from([(first, 0_i128)]);
    // A simple chain never needs more steps than there are edges.
    for _ in 0..edges.len() {
        let mut changed = false;
        for &(source, destination, length) in &edges {
            if let Some(sum) = cost
                .get(&source)
                .and_then(|bound| bound.checked_add(length))
                && cost.get(&destination).is_none_or(|old| sum < *old)
            {
                if destination == last && sum <= goal.constant {
                    return true;
                }
                cost.insert(destination, sum);
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
    false
}

fn record_goal(
    roots: &mut BTreeMap<Key, Judgment>,
    premises: &[Linear],
    goal: Linear,
) -> Check<()> {
    if known_inequality(premises, &goal) {
        return Ok(());
    }
    record_root(roots, Judgment::from_affine(premises, &goal)?)
}

fn known_inequality(premises: &[Linear], goal: &Linear) -> bool {
    let canonical = goal.clone().normalized();
    // Compare the same integer inequalities the certificate checker uses.
    canonical.terms.is_empty() && canonical.constant >= 0
        || premises.iter().any(|fact| {
            if fact.terms.len() != canonical.terms.len() {
                return false;
            }
            let fact = fact.clone().normalized();
            fact.terms == canonical.terms && fact.constant <= canonical.constant
        })
        || covers_difference_chain(premises, &canonical)
}

fn limit<T>(paths: Vec<T>) -> Check<Vec<T>> {
    if paths.len() > PATHS {
        Err("portable affine control flow exceeds the path limit".into())
    } else {
        Ok(paths)
    }
}

fn boolean(path: Path, value: Linear) -> Check<Conditions> {
    let negative = path.clone().fact(value.clone().scale(-1)?)?;
    let positive = path.fact(value.sub(Linear::constant(1))?)?;
    Ok(negative
        .into_iter()
        .map(|path| (path, false))
        .chain(positive.map(|path| (path, true)))
        .collect())
}

fn byte_literal_equality(row: &Linear) -> Option<(usize, i128)> {
    if row.terms.len() != 1 {
        return None;
    }
    let (&symbol, &sign) = row.terms.iter().next()?;
    let literal = match sign {
        1 => row.constant.checked_neg()?,
        -1 => row.constant,
        _ => return None,
    };
    (0..=255).contains(&literal).then_some((symbol, literal))
}

fn compare_byte(
    mut path: Path,
    difference: &Linear,
    reverse: &Linear,
    equal: bool,
) -> Check<Result<Conditions, Path>> {
    let Some(atom) = byte_literal_equality(difference) else {
        return Ok(Err(path));
    };
    if path.byte_exclusions.contains(&atom) {
        return Ok(Ok(vec![(path, !equal)]));
    }
    if !path.byte_exclusions_active
        || path.byte_exclusions.len() >= 32
        || !path.reads.values().any(|read| {
            read.constant == 0 && read.terms.len() == 1 && read.terms.get(&atom.0) == Some(&1)
        })
    {
        return Ok(Err(path));
    }
    // Avoid manufacturing a disjunctive affine premise for an observed byte.
    // The exclusion lives in the path and is consumed by exact comparison.
    let positive = known_inequality(&path.facts, difference);
    let negative = known_inequality(&path.facts, reverse);
    if positive && negative {
        return Ok(Ok(vec![(path, equal)]));
    }
    if positive || negative {
        // With just one feasible sign, preserve its concrete inequalities.
        return Ok(Err(path));
    }
    let same = path
        .clone()
        .fact(difference.clone())?
        .and_then(|path| path.fact(reverse.clone()).transpose())
        .transpose()?;
    path.byte_exclusions.push(atom);
    let outcomes = same
        .into_iter()
        .map(|same| (same, equal))
        .chain(std::iter::once((path, !equal)))
        .collect();
    Ok(Ok(outcomes))
}

fn compare(path: Path, left: Linear, right: Linear, operation: Comparison) -> Check<Conditions> {
    let observed_equal = matches!(operation, Comparison::Equal | Comparison::NotEqual)
        && (windows::observations_equal(&path, &left, &right)?
            || fold::same_results(&path, &left, &right)?
            || division::same_bounded_residues(&path, &left, &right)?);
    let difference = left.sub(right)?;
    let reverse = difference.clone().scale(-1)?;
    if observed_equal {
        let mut equal = Vec::new();
        if let Some(path) = path.fact(difference)?
            && let Some(path) = path.fact(reverse)?
        {
            equal.push((path, operation == Comparison::Equal));
        }
        return Ok(equal);
    }
    let strict = |row: Linear| row.sub(Linear::constant(1));
    let mut paths = Vec::new();
    let mut add = |candidate: Option<Path>, truth| {
        paths.extend(candidate.map(|path| (path, truth)));
    };
    match operation {
        Comparison::Equal | Comparison::NotEqual => {
            let equal = operation == Comparison::Equal;
            let path = match compare_byte(path, &difference, &reverse, equal)? {
                Ok(outcomes) => return Ok(outcomes),
                Err(path) => path,
            };
            if let Some(nonnegative) = path.clone().fact(difference.clone())? {
                add(nonnegative.fact(reverse.clone())?, equal);
            }
            add(path.clone().fact(strict(difference)?)?, !equal);
            add(path.fact(strict(reverse)?)?, !equal);
        }
        _ => {
            let selected = match operation {
                Comparison::Less => strict(reverse)?,
                Comparison::LessEqual => reverse,
                Comparison::Greater => strict(difference)?,
                Comparison::GreaterEqual => difference,
                _ => unreachable!(),
            };
            add(
                path.clone()
                    .fact(Linear::constant(-1).sub(selected.clone())?)?,
                false,
            );
            add(path.fact(selected)?, true);
        }
    }
    Ok(paths)
}

struct Planner<'a> {
    program: &'a Program,
    callees: &'a BTreeSet<usize>,
    transfers: &'a BTreeMap<usize, usize>,
    function: &'a Function,
    entry: &'a [Value],
    projected_calls: &'a [generic::Call],
    nominal_layout: Option<NominalResult<'a>>,
    published: Option<&'a crate::package_proof::PublishedClaims>,
    ordinary_guarantee: Option<&'a Predicate>,
    roots: BTreeMap<Key, Judgment>,
    remaining: usize,
}

impl<'a> Planner<'a> {
    fn omits_ranked(&self, predicate: &Predicate) -> bool {
        self.ordinary_guarantee.is_some() && predicate.contains_ranked_call()
    }

    fn nominal_result_fields(&self, ty: Ty) -> Option<&'a [Ty]> {
        match self.nominal_layout {
            Some(NominalResult::Record { ty: record, fields }) if ty == record => Some(fields),
            _ => None,
        }
    }

    fn goal(&mut self, path: &Path, goal: Linear) -> Check<()> {
        record_goal(&mut self.roots, &path.facts, goal)
    }

    fn clauses<'p>(
        &mut self,
        predicates: impl IntoIterator<Item = &'p Predicate>,
        mut paths: Vec<Path>,
        require: bool,
    ) -> Check<Vec<Path>> {
        for predicate in predicates {
            let mut next = Vec::new();
            for mut path in paths {
                history::prepare(self.program, self.function, predicate, &mut path)?;
                next.extend(retain_true(
                    predicate,
                    path,
                    self.entry,
                    false,
                    require,
                    &mut self.remaining,
                    &mut self.roots,
                )?);
            }
            paths = limit(next)?;
        }
        Ok(paths)
    }

    fn exit(&mut self, mut path: Path, value: Value) -> Check<()> {
        let valid = match &value {
            Value::OwnedInlineBytes { ty, view } => {
                *ty == self.function.result
                    && private_owned_bytes(self.program, self.function, *ty)
                        .is_some_and(|extent| view.length == Linear::constant(extent as i128))
            }
            Value::Scalar(_) => {
                self.function.result == Ty::Unit || bounds(self.function.result).is_some()
            }
            Value::Discriminant { ty, .. } => *ty == self.function.result,
            Value::Record(values) => {
                typed_record_fields(self.program, self.function, self.function.result)
                    .or_else(|| {
                        self.nominal_result_fields(self.function.result)
                            .map(Cow::Borrowed)
                    })
                    .is_some_and(|fields| fields.len() == values.len())
            }
            Value::Tagged { .. } => copyable_aggregate(self.program, self.function.result),
            Value::Region(_) => self.function.result == Ty::ByteRegion,
            Value::Storage(owner) => matches!(self.function.result, Ty::Storage { element }
                if element.ty() == owner.element),
            Value::OpaqueStorage { .. } => false,
            Value::ForeignOwner(owner) => owner.ty == self.function.result,
            Value::OwnedStorage { ty, .. } => *ty == self.function.result,
            Value::Slice(_)
            | Value::Reference(_)
            | Value::ForeignLoan { .. }
            | Value::BorrowedStorageProduct(_)
            | Value::UnobservedCopy => false,
        };
        let returned = if let Value::Region(region) = &value {
            Some(region)
        } else {
            None
        };
        let owners_valid = match &path.allocations {
            Some(allocations) => allocations.returned(&value),
            None => !path.owner_product || owner_product::return_all(self.entry, &value),
        };
        if !valid || !regions::exit(&path, returned) || !owners_valid {
            return Err(OUTSIDE.into());
        }
        if let Some((result, ensures)) = &self.function.proof.ensures {
            let ensures = self.ordinary_guarantee.unwrap_or(ensures);
            path.values[*result] = Some(value);
            history::prepare(self.program, self.function, ensures, &mut path)?;
            retain_true(
                ensures,
                path,
                self.entry,
                false,
                true,
                &mut self.remaining,
                &mut self.roots,
            )?;
        }
        Ok(())
    }

    fn block(&mut self, block: &Block, mut paths: Vec<Path>) -> Check<Values> {
        for statement in &block.statements {
            let mut next = Vec::new();
            for path in paths {
                tick(&mut self.remaining)?;
                match statement {
                    Stmt::Set(slot, expression) => {
                        for (mut path, value) in self.expression(expression, path)? {
                            path.values[*slot] = Some(value);
                            next.push(path);
                        }
                    }
                    Stmt::Eval(expression) => next.extend(
                        self.expression(expression, path)?
                            .into_iter()
                            .map(|(path, _)| path),
                    ),
                    Stmt::Return(expression) => {
                        for (path, value) in self.expression(expression, path)? {
                            self.exit(path, value)?;
                        }
                    }
                    Stmt::Assert(predicate) if self.omits_ranked(predicate) => next.push(path),
                    Stmt::Assert(predicate) => {
                        let mut path = path;
                        if capture::assertion(
                            &mut path,
                            predicate,
                            self.entry,
                            &mut self.remaining,
                            &mut self.roots,
                        )? {
                            next.push(path);
                        } else {
                            next.extend(self.clauses(
                                std::slice::from_ref(predicate),
                                vec![path],
                                true,
                            )?);
                        }
                    }
                    Stmt::ApplyLemma {
                        requirements,
                        guarantee,
                        theorem,
                        recursive_rank: None,
                    } => {
                        let model = (path.owner_product
                            || path.word_frame.is_some()
                            || model_facts::readonly_lemma(&path, self.entry, guarantee))
                            && model_facts::has_quantifier(guarantee);
                        let checked = (model
                            || lex::bound_claim(guarantee)
                            || adjacent::lexical_claim(guarantee))
                            && self
                                .published
                                .is_some_and(|claims| claims.admits_lemma_reference(theorem));
                        let admitted = self.clauses(requirements, vec![path], true)?;
                        next.extend(self.clauses(
                            std::slice::from_ref(guarantee),
                            admitted,
                            !checked,
                        )?);
                    }
                    Stmt::While {
                        condition,
                        body,
                        proof,
                    } => {
                        let parameters = &self.function.locals[..self.function.parameters];
                        let record_owners = parameters
                            .iter()
                            .filter(|&&ty| record_writes::owner_element(self.program, ty).is_some())
                            .count();
                        if record_owners != 0
                            && (record_owners != 1
                                || self.function.host_io
                                    && !path
                                        .allocations
                                        .as_ref()
                                        .is_some_and(storage_primitives::Allocations::entry_only)
                                || self.function.calls.iter().any(|&id| {
                                    self.program
                                        .functions
                                        .get(id)
                                        .is_none_or(|callee| callee.host_io)
                                })
                                || parameters.iter().filter(|&&ty| ty == storage::TYPE).count() > 1
                                || parameters.iter().any(|&ty| {
                                    matches!(ty, Ty::Storage { .. })
                                        && ty != storage::TYPE
                                        && record_writes::owner_element(self.program, ty).is_none()
                                }))
                            || self.function.locals.contains(&Ty::ByteRegion)
                            || parameters.iter().any(|&ty| {
                                resource_fields(self.program, self.function, ty).is_some()
                            })
                        {
                            return Err(OUTSIDE.into());
                        }
                        next.extend(self.ranked_loop(condition, body, proof, path)?);
                    }
                    Stmt::SetField {
                        local,
                        offset,
                        value,
                    } => {
                        let layout = record_fields(self.program, self.function.locals[*local])
                            .ok_or(OUTSIDE)?;
                        if !self.function.mutable_locals.contains(local)
                            || layout.get(*offset) != Some(&value.ty)
                        {
                            return Err(OUTSIDE.into());
                        }
                        for (mut path, written) in self.expression(value, path)? {
                            let Some(Value::Record(cells)) = path.values[*local].as_mut() else {
                                return Err(OUTSIDE.into());
                            };
                            *cells.get_mut(*offset).ok_or(OUTSIDE)? =
                                written.into_cell(value.ty)?;
                            next.push(path);
                        }
                    }
                    Stmt::SetBorrowedField {
                        local,
                        offset,
                        value,
                    } => {
                        let Value::Reference(reference) = path.value(*local)? else {
                            return Err(OUTSIDE.into());
                        };
                        if !reference.mutable
                            || reference.types.get(*offset) != Some(&value.ty)
                            || !self.function.proof.writes.contains(&reference.origin)
                        {
                            return Err(OUTSIDE.into());
                        }
                        for (mut path, written) in self.expression(value, path)? {
                            let fields = path
                                .borrowed_records
                                .get_mut(&reference.origin)
                                .ok_or(OUTSIDE)?;
                            fields[*offset] = written.into_cell(value.ty)?;
                            next.push(path);
                        }
                    }
                    Stmt::Store { base, index, value } => {
                        for (path, slice) in self.expression(base, path)? {
                            let slice = slice.slice()?;
                            let byte_owner = !path.owner_product
                                && path.storage_origin == Some(slice.origin)
                                && slice.mutable;
                            if slice.element != value.ty {
                                return Err(OUTSIDE.into());
                            }
                            let local_record =
                                fixed_record_array(self.program, base.ty) == Some(slice.element);
                            let direct_array = (literal_array(base.ty).is_some() || local_record)
                                && slice.origin >= LITERAL_ORIGIN;
                            let owned = matches!(&base.kind, ExprKind::Borrow(owner)
                                if record_writes::owner_element(self.program, owner.ty) == Some(slice.element));
                            if !byte_owner && !direct_array && !owned {
                                self.check_write(&Value::Slice(slice.clone()))?;
                            }
                            for (path, index) in self.expression(index, path)? {
                                let index = index.scalar()?;
                                path.check_index(&slice, &index, &mut self.roots)?;
                                let absolute = slice.offset.clone().add(index)?;
                                for (mut path, written) in self.expression(value, path)? {
                                    if local_record {
                                        let Value::Record(cells) = written else {
                                            return Err(OUTSIDE.into());
                                        };
                                        let recorded = path
                                            .fixed_record_cells
                                            .get_mut(&slice.origin)
                                            .ok_or(OUTSIDE)?;
                                        if !slice.mutable
                                            || slice.offset != Linear::constant(0)
                                            || slice.length != Linear::constant(1)
                                            || cells.len() != recorded.len()
                                        {
                                            return Err(OUTSIDE.into());
                                        }
                                        *recorded = cells;
                                    } else if slice.record_fields.is_some() {
                                        record_writes::store(
                                            &mut path,
                                            &slice,
                                            absolute.clone(),
                                            written,
                                        )?;
                                    } else if let Some(pair) = path
                                        .paired
                                        .as_mut()
                                        .filter(|pair| pair.contains(slice.origin))
                                    {
                                        if path.record_generation != 0 {
                                            return Err(OUTSIDE.into());
                                        }
                                        pair.reset();
                                        record_writes::store_projected_pair(
                                            &mut path,
                                            slice.origin,
                                            absolute.clone(),
                                            written.scalar()?,
                                        )?;
                                    } else {
                                        windows::store(
                                            &mut path,
                                            slice.origin,
                                            &absolute,
                                            &written.scalar()?,
                                        )?;
                                    }
                                    next.push(path);
                                }
                            }
                        }
                    }
                    Stmt::ScopeCheck(ScopeCheck::EndLoans) => next.push(path),
                    _ => return Err(OUTSIDE.into()),
                }
            }
            paths = limit(next)?;
        }
        let Some(tail) = &block.tail else {
            return Ok(paths
                .into_iter()
                .map(|path| (path, Value::Scalar(Linear::constant(0))))
                .collect());
        };
        let mut outcomes = Vec::new();
        for path in paths {
            outcomes.extend(self.expression(tail, path)?);
        }
        limit(outcomes)
    }

    fn expression(&mut self, expression: &Expr, path: Path) -> Check<Values> {
        tick(&mut self.remaining)?;
        match &expression.kind {
            ExprKind::Unit => Ok(vec![(path, Value::Scalar(Linear::constant(0)))]),
            ExprKind::Number(value) => {
                let value = if expression.ty == Ty::Bool && *value <= 1 {
                    i128::from(*value)
                } else {
                    expression.ty.decode_integer(*value).ok_or(OUTSIDE)?
                };
                Ok(vec![(path, Value::Scalar(Linear::constant(value)))])
            }
            ExprKind::Local(slot) => {
                let value = path.value(*slot)?;
                Ok(vec![(path, value)])
            }
            ExprKind::RecordArray { local, offset, len } => {
                let mut view = path.value(*local)?.inline_array(*offset, *len)?;
                let writable = mutable_slice(expression.ty);
                let external = view.origin < LITERAL_ORIGIN;
                if slice_element(expression.ty) != Some(view.element)
                    || writable
                        && (!view.mutable
                            || external && !self.function.proof.writes.contains(&view.origin)
                            || !external && !self.function.mutable_locals.contains(local))
                    || !writable && external && !self.function.reads.contains(&view.origin)
                {
                    return Err(OUTSIDE.into());
                }
                view.mutable = writable;
                Ok(vec![(path, Value::Slice(view))])
            }
            ExprKind::BorrowRecord { local, offset: 0 }
                if self.function.locals[*local].record_pointee()
                    == expression.ty.record_pointee()
                    && expression.ty.record_pointee().is_some() =>
            {
                let mutable = expression.ty.borrow_mutability().ok_or(OUTSIDE)?;
                let value = match path.value(*local)? {
                    Value::Reference(mut reference) if !mutable || reference.mutable => {
                        reference.mutable = mutable;
                        Value::Reference(reference)
                    }
                    Value::ForeignLoan {
                        owner,
                        origin,
                        mutable: source,
                        local_owned,
                    } if !mutable || source => Value::ForeignLoan {
                        owner,
                        origin,
                        mutable,
                        local_owned,
                    },
                    _ => return Err(OUTSIDE.into()),
                };
                Ok(vec![(path, value)])
            }
            ExprKind::BorrowRecord { local, offset: 0 }
                if expression.ty.borrow_mutability().is_some()
                    && expression.ty.record_pointee()
                        == self.function.locals.get(*local).copied() =>
            {
                let ty = self.function.locals[*local];
                let mutable = expression.ty.borrow_mutability().ok_or(OUTSIDE)?;
                if mutable && !self.function.mutable_locals.contains(local) {
                    return Err(OUTSIDE.into());
                }
                if foreign_resource(self.program, self.function, ty) {
                    let Value::ForeignOwner(owner) = path.value(*local)? else {
                        return Err(OUTSIDE.into());
                    };
                    if owner.ty != ty {
                        return Err(OUTSIDE.into());
                    }
                    return Ok(vec![(
                        path,
                        Value::ForeignLoan {
                            owner,
                            origin: *local,
                            mutable,
                            local_owned: true,
                        },
                    )]);
                }
                let fields = record_fields(self.program, ty).ok_or(OUTSIDE)?;
                let mut path = path;
                let value =
                    records::borrow_local(self.program, &mut path, *local, fields, mutable)?;
                Ok(vec![(path, value)])
            }
            ExprKind::BorrowRecord { local, offset: 0 }
                if expression.ty.borrow_mutability() == Some(false)
                    && let Some(ty) = expression.ty.record_pointee()
                    && owner_product::delegated_shared_owner(
                        self.program,
                        self.function.locals[*local],
                        self.function.representation_scope,
                    ) == Some(ty) =>
            {
                let loan = path.value(*local)?.storage_projection(ty, 0)?;
                if !matches!(
                    loan,
                    Value::ForeignLoan {
                        mutable: false,
                        local_owned: false,
                        ..
                    }
                ) {
                    return Err(OUTSIDE.into());
                }
                Ok(vec![(path, loan)])
            }
            ExprKind::BorrowRecord { local, offset }
                if let Some(ty) = expression.ty.record_pointee()
                    && foreign_resource(self.program, self.function, ty)
                    && self.function.locals[*local].record_pointee().is_some() =>
            {
                let Value::Reference(reference) = path.value(*local)? else {
                    return Err(OUTSIDE.into());
                };
                let mutable = expression.ty.borrow_mutability().ok_or(OUTSIDE)?;
                if mutable && !reference.mutable {
                    return Err(OUTSIDE.into());
                }
                let owner = *reference.foreign.get(offset).ok_or(OUTSIDE)?;
                if owner.ty != ty {
                    return Err(OUTSIDE.into());
                }
                Ok(vec![(
                    path,
                    Value::ForeignLoan {
                        owner,
                        origin: reference.origin,
                        mutable,
                        local_owned: reference.local,
                    },
                )])
            }
            ExprKind::BorrowRecord { local, offset }
                if let Some(ty) = expression.ty.record_pointee()
                    && foreign_resource(self.program, self.function, ty)
                    && self.function.locals[*local].record_pointee().is_none() =>
            {
                let Value::ForeignOwner(owner) =
                    path.value(*local)?.storage_projection(ty, *offset)?
                else {
                    return Err(OUTSIDE.into());
                };
                let mutable = expression.ty.borrow_mutability().ok_or(OUTSIDE)?;
                if owner.ty != ty || mutable && !self.function.mutable_locals.contains(local) {
                    return Err(OUTSIDE.into());
                }
                Ok(vec![(
                    path,
                    Value::ForeignLoan {
                        owner,
                        origin: *local,
                        mutable,
                        local_owned: true,
                    },
                )])
            }
            ExprKind::MoveLocal(slot)
                if private_owned_bytes(self.program, self.function, expression.ty).is_some()
                    || expression.ty == Ty::ByteRegion
                    || expression.ty == storage::TYPE
                    || storage::owned_layout(self.program, expression.ty).is_some()
                    || owner_product::layout_in(
                        self.program,
                        expression.ty,
                        self.function.representation_scope,
                    )
                    .is_some()
                    || owner_product::element(self.program, expression.ty).is_some()
                    || foreign_resource(self.program, self.function, expression.ty)
                    || foreign_choice(self.program, self.function, expression.ty).is_some()
                    || resource_fields(self.program, self.function, expression.ty).is_some() =>
            {
                let mut path = path;
                let value = path
                    .values
                    .get_mut(*slot)
                    .and_then(Option::take)
                    .ok_or(OUTSIDE)?;
                Ok(vec![(path, value)])
            }
            ExprKind::Consume(slot)
                if resource_fields(self.program, self.function, self.function.locals[*slot])
                    .is_some() =>
            {
                let mut path = path;
                path.values[*slot].take().ok_or(OUTSIDE)?;
                Ok(vec![(path, Value::Scalar(Linear::constant(0)))])
            }
            ExprKind::AllocateStorage {
                element,
                error,
                capacity,
            } if path.allocations.is_some() => {
                let mut outcomes = Vec::new();
                for (path, requested) in self.expression(capacity, path)? {
                    outcomes.extend(storage_primitives::allocate(
                        self.program,
                        path,
                        expression.ty,
                        *element,
                        *error,
                        requested.scalar()?,
                    )?);
                }
                limit(outcomes)
            }
            ExprKind::ReleaseStorage {
                owner,
                return_on_nonempty: false,
            } if path.allocations.is_some() => {
                let mut outcomes = Vec::new();
                for (mut path, value) in self.expression(owner, path)? {
                    let owner = value.storage()?;
                    path.allocations.as_mut().ok_or(OUTSIDE)?.release(&owner)?;
                    outcomes.push((path, Value::Scalar(Linear::constant(0))));
                }
                limit(outcomes)
            }
            ExprKind::StorageExtent { local, capacity } => {
                let owner = path.value(*local)?.storage()?;
                let value = if *capacity {
                    owner.capacity
                } else {
                    owner.length
                };
                Ok(vec![(path, Value::Scalar(value))])
            }
            ExprKind::InitializeStorage {
                local,
                element: element @ Element::Unsigned(_),
                value,
                return_on_full: false,
            } if self
                .function
                .locals
                .get(*local)
                .copied()
                .and_then(storage::scalar_element)
                == Some(element.ty())
                && value.ty == element.ty()
                && self.function.mutable_locals.contains(local) =>
            {
                let mut outcomes = Vec::new();
                for (mut path, value) in self.expression(value, path)? {
                    let mut owner = path.value(*local)?.storage()?;
                    if owner.element != element.ty()
                        || path.owner_product
                            && (owner.element != Ty::Unsigned(8)
                                || path.record_owner_epochs.is_empty())
                    {
                        return Err(OUTSIDE.into());
                    }
                    storage::initialize_cell(
                        &mut path,
                        &mut owner,
                        &value.scalar()?,
                        &mut self.roots,
                    )?;
                    path.values[*local] = Some(Value::Storage(owner));
                    outcomes.push((path, Value::Scalar(Linear::constant(1))));
                }
                limit(outcomes)
            }
            ExprKind::InitializeStorage {
                local,
                element: Element::Record { .. },
                value,
                return_on_full: false,
            } if self
                .function
                .locals
                .get(*local)
                .and_then(|&ty| record_writes::owner_element(self.program, ty))
                == Some(value.ty)
                && self.function.mutable_locals.contains(local) =>
            {
                let mut outcomes = Vec::new();
                for (path, value) in self.expression(value, path)? {
                    let owner = path.value(*local)?.storage()?;
                    for (mut branch, available) in compare(
                        path,
                        owner.length.clone(),
                        owner.capacity.clone(),
                        Comparison::Less,
                    )? {
                        if available {
                            let mut updated = owner.clone();
                            let last = updated.length.clone();
                            record_writes::store(
                                &mut branch,
                                &owner.view(),
                                last.clone(),
                                value.clone(),
                            )?;
                            updated.length = last.add(Linear::constant(1))?;
                            self.goal(
                                &branch,
                                Linear::constant(i128::from(u64::MAX))
                                    .sub(updated.length.clone())?,
                            )?;
                            branch.values[*local] = Some(Value::Storage(updated));
                        }
                        outcomes.push((
                            branch,
                            Value::Scalar(Linear::constant(i128::from(available))),
                        ));
                    }
                }
                limit(outcomes)
            }
            ExprKind::PopStorage { local, element }
                if self.function.locals.get(*local).copied().and_then(|ty| {
                    storage::scalar_element(ty)
                        .or_else(|| record_writes::owner_element(self.program, ty))
                }) == Some(element.ty()) =>
            {
                let mut path = path;
                let mut owner = path.value(*local)?.storage()?;
                let record_fields = record_fields(self.program, element.ty());
                if path.owner_product
                    && (record_fields.is_none()
                        || !path.entry_record_owners.contains_key(&owner.origin))
                {
                    return Err(OUTSIDE.into());
                }
                let index = owner.length.clone().sub(Linear::constant(1))?;
                self.goal(&path, index.clone())?;
                let view = owner.view();
                let mut values = Vec::new();
                let scalar = [element.ty()];
                let shape = if let Some(record_fields) = record_fields {
                    for (field, &ty) in record_fields.iter().enumerate() {
                        values.push(path.read_record_field(
                            &view,
                            index.clone(),
                            field,
                            ty,
                            false,
                            &mut self.roots,
                        )?);
                    }
                    record_fields
                } else {
                    values.push(path.read(
                        view,
                        index.clone(),
                        element.ty(),
                        false,
                        &mut self.roots,
                    )?);
                    &scalar
                };
                owner.length = index;
                path.values[*local] = Some(Value::Storage(owner));
                let variants = scalar_variant_layout(self.program, expression.ty).ok_or(OUTSIDE)?;
                let (tag, layout) = variants
                    .iter()
                    .enumerate()
                    .find(|(_, cells)| cells.iter().map(|(_, ty)| ty).eq(shape.iter()))
                    .ok_or(OUTSIDE)?;
                let mut fields = vec![None; expression.ty.words()];
                for ((offset, _), value) in layout.iter().zip(values) {
                    *fields.get_mut(*offset).ok_or(OUTSIDE)? = Some(value);
                }
                Ok(vec![(
                    path,
                    Value::Tagged {
                        tag: tag as u64,
                        fields,
                    },
                )])
            }
            ExprKind::Array(items) if fixed_record_array(self.program, expression.ty).is_some() => {
                let [item] = items.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                self.fixed_record_array(expression.ty, item, path)
            }
            ExprKind::RepeatArray(item)
                if fixed_record_array(self.program, expression.ty).is_some() =>
            {
                self.fixed_record_array(expression.ty, item, path)
            }
            ExprKind::Array(items) => self.array_literal(expression.ty, items, false, path),
            ExprKind::RepeatArray(item) => self.array_literal(
                expression.ty,
                std::slice::from_ref(item.as_ref()),
                true,
                path,
            ),
            ExprKind::Borrow(base)
                if base.ty == storage::TYPE
                    && slice_element(expression.ty) == Some(Ty::Unsigned(8)) =>
            {
                self.expression(base, path)?
                    .into_iter()
                    .map(|(path, owner)| {
                        let mut view = owner.storage()?.view();
                        view.mutable = mutable_slice(expression.ty);
                        Ok((path, Value::Slice(view)))
                    })
                    .collect()
            }
            ExprKind::Borrow(base)
                if let Some(element @ Ty::Unsigned(16 | 32 | 64)) =
                    storage::scalar_element(base.ty)
                    && slice_element(expression.ty) == Some(element)
                    && let ExprKind::Local(slot) = base.kind =>
            {
                let mut view = path.value(slot)?.storage()?.view();
                view.mutable = mutable_slice(expression.ty);
                if view.mutable && !self.function.mutable_locals.contains(&slot) {
                    return Err(OUTSIDE.into());
                }
                Ok(vec![(path, Value::Slice(view))])
            }
            ExprKind::Borrow(base)
                if base.ty == Ty::ByteRegion
                    && slice_element(expression.ty) == Some(Ty::Unsigned(8)) =>
            {
                self.expression(base, path)?
                    .into_iter()
                    .map(|(path, value)| {
                        let Value::Region(region) = value else {
                            return Err(OUTSIDE.into());
                        };
                        let view =
                            regions::view(&path, &region, mutable_slice(expression.ty), false)?;
                        Ok((path, Value::Slice(view)))
                    })
                    .collect()
            }
            ExprKind::Borrow(base)
                if let Some(element) = record_writes::owner_element(self.program, base.ty)
                    && slice_element(expression.ty) == Some(element)
                    && let ExprKind::Local(slot) = base.kind =>
            {
                let mut view = path.value(slot)?.storage()?.view();
                view.mutable = mutable_slice(expression.ty);
                if view.mutable && !self.function.mutable_locals.contains(&slot) {
                    return Err(OUTSIDE.into());
                }
                Ok(vec![(path, Value::Slice(view))])
            }
            ExprKind::Borrow(base)
                if slice_element(expression.ty).is_some()
                    && (!mutable_slice(expression.ty)
                        || mutable_slice(base.ty)
                        || literal_array(base.ty).is_some()
                        || fixed_record_array(self.program, base.ty).is_some())
                    && slice_element(base.ty)
                        .or_else(|| literal_array(base.ty).map(|(element, _)| element))
                        .or_else(|| fixed_record_array(self.program, base.ty))
                        == slice_element(expression.ty) =>
            {
                self.expression(base, path)?
                    .into_iter()
                    .map(|(path, value)| {
                        let mut slice = value.slice()?;
                        if !mutable_slice(expression.ty)
                            && path
                                .paired
                                .as_ref()
                                .is_some_and(|pair| pair.keys() == slice.origin)
                        {
                            slice.mutable = false;
                        }
                        if literal_array(base.ty).is_some()
                            || fixed_record_array(self.program, base.ty).is_some()
                        {
                            // The ordinary typed borrow checker establishes
                            // the named local's mutability and exclusive loan.
                            slice.mutable = mutable_slice(expression.ty);
                        }
                        if slice
                            .record_fields
                            .as_ref()
                            .is_some_and(|fields| !fields.whole || fields.native_mutable)
                        {
                            slice.mutable = mutable_slice(expression.ty);
                        }
                        Ok((path, Value::Slice(slice)))
                    })
                    .collect()
            }
            ExprKind::MatchTag { value, arms } => {
                let mut outcomes = Vec::new();
                for (path, result) in self.expression(value, path)? {
                    if let Value::Discriminant { ordinal, .. } = &result {
                        let mut unmatched = vec![path];
                        for arm in arms {
                            if !arm.bindings.is_empty() {
                                return Err(OUTSIDE.into());
                            }
                            let mut remaining = Vec::new();
                            for path in unmatched {
                                for (path, matches) in compare(
                                    path,
                                    ordinal.clone(),
                                    Linear::constant(i128::from(arm.tag)),
                                    Comparison::Equal,
                                )? {
                                    if matches {
                                        outcomes.extend(self.block(&arm.body, vec![path])?);
                                    } else {
                                        remaining.push(path);
                                    }
                                }
                            }
                            unmatched = limit(remaining)?;
                        }
                        if !unmatched.is_empty() {
                            return Err(OUTSIDE.into());
                        }
                        continue;
                    }
                    let tag = match &result {
                        Value::Tagged { tag, .. } | Value::OwnedStorage { tag: Some(tag), .. } => {
                            tag
                        }
                        _ => return Err(OUTSIDE.into()),
                    };
                    let arm = arms.iter().find(|arm| arm.tag == *tag).ok_or(OUTSIDE)?;
                    let mut matched = vec![path];
                    for &(local, offset) in &arm.bindings {
                        let ty = self.function.locals[local];
                        if matches!(&result, Value::Tagged { .. })
                            && resources::payload(self.program, ty).is_some()
                        {
                            let tag = result.field(offset)?;
                            let cell = result.field(offset + 1)?;
                            let mut bound = Vec::new();
                            for path in matched {
                                for (mut path, value) in resources::project(
                                    self.program,
                                    ty,
                                    path,
                                    tag.clone(),
                                    cell.clone(),
                                )? {
                                    path.values[local] = Some(value);
                                    bound.push(path);
                                }
                            }
                            matched = limit(bound)?;
                        } else {
                            let value = result.project(self.program, ty, offset)?;
                            for path in &mut matched {
                                path.values[local] = Some(value.clone());
                            }
                        }
                    }
                    outcomes.extend(self.block(&arm.body, matched)?);
                }
                limit(outcomes)
            }
            ExprKind::Project { base, offset } => {
                if bounds(expression.ty).is_some()
                    && let ExprKind::Index {
                        base: sequence,
                        index,
                        ..
                    } = &base.kind
                {
                    let mut outcomes = Vec::new();
                    for (path, slice) in self.expression(sequence, path)? {
                        let slice = slice.slice()?;
                        if slice.element != base.ty {
                            return Err(OUTSIDE.into());
                        }
                        for (mut path, index) in self.expression(index, path)? {
                            let field = path.read_record_field_observation(
                                &slice,
                                index.scalar()?,
                                *offset,
                                expression.ty,
                                false,
                                true,
                                &mut self.roots,
                            )?;
                            outcomes.push((path, Value::Scalar(field)));
                        }
                    }
                    return limit(outcomes);
                }
                if cell_bounds(self.program, expression.ty).is_some()
                    && owner_product::foreign_wrapper(
                        self.program,
                        base.ty,
                        self.function.representation_scope,
                    )
                {
                    return self
                        .expression(base, path)?
                        .into_iter()
                        .map(|(path, value)| {
                            Ok((path, value.storage_projection(expression.ty, *offset)?))
                        })
                        .collect();
                }
                let fields = typed_record_fields(self.program, self.function, base.ty)
                    .or_else(|| self.nominal_result_fields(base.ty).map(Cow::Borrowed))
                    .ok_or(OUTSIDE)?;
                let matches = match record_fields(self.program, expression.ty) {
                    Some(selected) => {
                        fields.get(*offset..*offset + selected.len()) == Some(selected)
                    }
                    None => fields.get(*offset) == Some(&expression.ty),
                };
                if !matches {
                    return Err(OUTSIDE.into());
                }
                let projection = self.expression(base, path)?;
                if resources::payload(self.program, expression.ty).is_some() {
                    let mut outcomes = Vec::new();
                    for (path, value) in projection {
                        outcomes.extend(resources::project(
                            self.program,
                            expression.ty,
                            path,
                            value.field(*offset)?,
                            value.field(*offset + 1)?,
                        )?);
                    }
                    return limit(outcomes);
                }
                projection
                    .into_iter()
                    .map(|(path, value)| {
                        Ok((path, value.project(self.program, expression.ty, *offset)?))
                    })
                    .collect()
            }
            ExprKind::MoveField { local, offset }
                if storage::owned_layout(self.program, self.function.locals[*local]).is_some()
                    || owner_product::foreign_wrapper(
                        self.program,
                        self.function.locals[*local],
                        self.function.representation_scope,
                    )
                    || path.owner_product
                        && owner_product::layout_in(
                            self.program,
                            self.function.locals[*local],
                            self.function.representation_scope,
                        )
                        .is_some() =>
            {
                let mut path = path;
                let value = path
                    .values
                    .get_mut(*local)
                    .and_then(Option::as_mut)
                    .ok_or(OUTSIDE)?;
                let field = value.take_storage_projection(expression.ty, *offset)?;
                Ok(vec![(path, field)])
            }
            ExprKind::ReadBorrowedField { local, offset } => {
                let value = path.value(*local)?;
                if let Value::BorrowedStorageProduct(_) = value {
                    let view = value.storage_view(Some(*offset))?;
                    if mutable_slice(expression.ty)
                        || slice_element(expression.ty) != Some(view.element)
                    {
                        return Err(OUTSIDE.into());
                    }
                    return Ok(vec![(path, Value::Slice(view))]);
                }
                if matches!(value, Value::OwnedStorage { .. }) {
                    if cell_bounds(self.program, expression.ty).is_none() {
                        return Err(OUTSIDE.into());
                    }
                    let field = value.storage_projection(expression.ty, *offset)?;
                    return Ok(vec![(path, field)]);
                }
                let fields = match &value {
                    Value::Reference(reference) => Cow::Borrowed(reference.types.as_slice()),
                    Value::Record(_) => Cow::Owned(
                        resource_fields(self.program, self.function, self.function.locals[*local])
                            .ok_or(OUTSIDE)?,
                    ),
                    _ => return Err(OUTSIDE.into()),
                };
                if fields.get(*offset) != Some(&expression.ty) {
                    return Err(OUTSIDE.into());
                }
                let first = records::field(&value, *offset, &path, false)?;
                if resources::payload(self.program, expression.ty).is_some() {
                    let second = records::field(&value, *offset + 1, &path, false)?;
                    return resources::project(self.program, expression.ty, path, first, second);
                }
                Ok(vec![(
                    path,
                    Value::from_cell(self.program, expression.ty, first),
                )])
            }
            ExprKind::Pack { tag, fields } => self.pack(expression.ty, *tag, fields, path),
            ExprKind::Cast { value, .. } => self.cast(expression.ty, value, path),
            ExprKind::Reinterpret(value) => self.reinterpret(expression.ty, value, path),
            ExprKind::Len(base) => self
                .expression(base, path)?
                .into_iter()
                .map(|(path, value)| Ok((path, Value::Scalar(value.extent()?))))
                .collect(),
            ExprKind::Subslice { base, start, end } => {
                let mut outcomes = Vec::new();
                for (path, value) in self.expression(base, path)? {
                    let slice = value.slice()?;
                    if base.ty != expression.ty
                        || slice.record_fields.is_some() && !record_writes::native_view(&slice)
                    {
                        return Err(OUTSIDE.into());
                    }
                    for (path, start) in self.expression(start, path)? {
                        let start = start.scalar()?;
                        let offset = slice.offset.clone().add(start.clone())?;
                        for (mut path, end) in self.expression(end, path)? {
                            if path.subviews == VIEW_LIMIT {
                                return Err(SPENT.into());
                            }
                            path.subviews += 1;
                            let end = end.scalar()?;
                            let length = end.clone().sub(start.clone())?;
                            self.goal(&path, length.clone())?;
                            self.goal(&path, slice.length.clone().sub(end)?)?;
                            outcomes.push((
                                path,
                                Value::Slice(Slice {
                                    offset: offset.clone(),
                                    length,
                                    ..slice.clone()
                                }),
                            ));
                        }
                    }
                }
                limit(outcomes)
            }
            ExprKind::Index { base, index, .. } => {
                let mut outcomes = Vec::new();
                for (path, slice) in self.expression(base, path)? {
                    let slice = if base.ty == storage::TYPE {
                        slice.storage()?.view()
                    } else {
                        slice.slice()?
                    };
                    for (mut path, index) in self.expression(index, path)? {
                        let index = index.scalar()?;
                        let value = if expression.ty == slice.element
                            && let Some(shape) = &slice.record_fields
                        {
                            if shape.native_mutable && !self.function.reads.contains(&slice.origin)
                            {
                                return Err(OUTSIDE.into());
                            }
                            let from_owner = matches!(&base.kind, ExprKind::Borrow(owner)
                                    if record_writes::owner_element(self.program, owner.ty) == Some(slice.element));
                            let fields = if from_owner {
                                shape
                                    .cells
                                    .iter()
                                    .enumerate()
                                    .map(|(offset, cell)| {
                                        let cell = cell.ok_or(OUTSIDE)?;
                                        path.read_record_field(
                                            &slice,
                                            index.clone(),
                                            offset,
                                            cell.ty,
                                            false,
                                            &mut self.roots,
                                        )
                                    })
                                    .collect::<Check<_>>()?
                            } else {
                                path.read_record(&slice, index, &mut self.roots)?
                            };
                            Value::Record(fields)
                        } else {
                            Value::Scalar(path.read(
                                slice.clone(),
                                index,
                                expression.ty,
                                false,
                                &mut self.roots,
                            )?)
                        };
                        outcomes.push((path, value));
                    }
                }
                limit(outcomes)
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let mut outcomes = Vec::new();
                for (path, value) in self.expression(condition, path)? {
                    for (path, truth) in boolean(path, value.scalar()?)? {
                        if truth {
                            outcomes.extend(self.block(then_body, vec![path])?);
                        } else if let Some(else_body) = else_body {
                            outcomes.extend(self.block(else_body, vec![path])?);
                        } else {
                            outcomes.push((path, Value::Scalar(Linear::constant(0))));
                        }
                    }
                }
                limit(outcomes)
            }
            ExprKind::Binary {
                op, left, right, ..
            } => self.binary(*op, left, right, expression.ty, path),
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } if self.callees.contains(id) || self.transfers.contains_key(id) => {
                self.call(*id, args, expression.erased_call, path)
            }
            ExprKind::Call {
                callee: Callee::External(import),
                args,
            } => self.host_call(*import, args, path),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn fixed_record_array(&mut self, ty: Ty, item: &Expr, path: Path) -> Check<Values> {
        let element = fixed_record_array(self.program, ty).ok_or(OUTSIDE)?;
        if item.ty != element {
            return Err(OUTSIDE.into());
        }
        let fields = record_fields(self.program, element).ok_or(OUTSIDE)?;
        let shape = fields
            .iter()
            .map(|&ty| {
                Ok(Some(RecordField {
                    ty,
                    range: bounds(ty).ok_or(OUTSIDE)?,
                }))
            })
            .collect::<Check<Vec<_>>>()?;
        let mut initialized = Vec::new();
        for (mut path, value) in self.expression(item, path)? {
            let Value::Record(cells) = value else {
                return Err(OUTSIDE.into());
            };
            if cells.len() != shape.len() {
                return Err(OUTSIDE.into());
            }
            if path.subviews == VIEW_LIMIT {
                return Err(SPENT.into());
            }
            let origin = LITERAL_ORIGIN + path.subviews;
            path.subviews += 1;
            path.fixed_record_cells.insert(origin, cells);
            initialized.push((
                path,
                Value::Slice(Slice {
                    origin,
                    offset: Linear::constant(0),
                    length: Linear::constant(1),
                    element,
                    mutable: true,
                    record_fields: Some(RecordFields {
                        cells: shape.clone(),
                        whole: true,
                        native_mutable: false,
                    }),
                }),
            ));
        }
        limit(initialized)
    }

    fn array_literal(&mut self, ty: Ty, items: &[Expr], repeat: bool, path: Path) -> Check<Values> {
        let (element, len) = literal_array(ty).ok_or(OUTSIDE)?;
        if !repeat && len > ARRAY_LITERAL_ELEMENTS
            || items.len() != if repeat { 1 } else { len }
            || items.iter().any(|item| item.ty != element)
        {
            return Err(OUTSIDE.into());
        }
        self.arguments(items, path)?
            .into_iter()
            .map(|(mut path, evaluated)| {
                if path.subviews == VIEW_LIMIT {
                    return Err(SPENT.into());
                }
                let origin = LITERAL_ORIGIN + path.subviews;
                path.subviews += 1;
                if repeat {
                    let initializer = evaluated.into_iter().next().ok_or(OUTSIDE)?.scalar()?;
                    path.uniform_arrays.insert(origin, initializer);
                } else if len <= history::LITERAL_LIMIT {
                    let init = evaluated
                        .into_iter()
                        .map(Value::scalar)
                        .collect::<Check<Vec<_>>>()?;
                    path.literal_cells.insert(origin, init);
                }
                let view = Slice {
                    origin,
                    offset: Linear::constant(0),
                    length: Linear::constant(len as i128),
                    element,
                    record_fields: None,
                    mutable: false,
                };
                Ok((path, Value::Slice(view)))
            })
            .collect()
    }

    fn terminal_projection(&self, target: usize) -> bool {
        if self.function.proof.ensures.is_some() || bounds(self.function.result).is_none() {
            return false;
        }
        let body = &self.function.body;
        let selected = match (body.statements.as_slice(), body.tail.as_deref()) {
            ([], Some(value)) | ([Stmt::Return(value)], None) => value,
            _ => return false,
        };
        let ExprKind::Project { base, .. } = &selected.kind else {
            return false;
        };
        matches!(&base.kind, ExprKind::Call { callee: crate::ir::Callee::Function(id), .. } if *id == target)
    }

    // This call can allocate or release only inside the published provider.
    // The caller observes the nominal owner and result tag, with no projection
    // into the owner's private storage or model predicates.
    fn isolated_foreign_call(&self, callee: &Function, shape: &ResultShape<'_>) -> bool {
        let Some(binding) = callee.representation_scope else {
            return false;
        };
        let readonly_bytes = |ty| {
            matches!(
                ty,
                Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable: false
                }
            )
        };
        let copied_scalar = |ty| {
            cell_bounds(self.program, ty).is_some()
                || scalar_variant_layout(self.program, ty).is_some()
        };
        let caller = self.function;
        let scoped = caller.representation_scope;
        let caller_shared = caller.locals.first().copied().filter(|&ty| {
            !caller.host_io
                && caller.parameters > 0
                && caller.reads.as_slice() == [0]
                && owner_product::delegated_shared_owner(self.program, ty, scoped).is_some()
                && caller.locals[1..caller.parameters].iter().all(|&other| {
                    bounds(other).is_some() || enum_maximum(self.program, other).is_some()
                })
        });
        let wrappers = caller.locals[..caller.parameters]
            .iter()
            .copied()
            .filter(|&ty| owner_product::foreign_wrapper(self.program, ty, scoped))
            .count();
        if scoped.is_none()
            || scoped == Some(binding)
            || !caller.host_io && (callee.host_io || caller_shared.is_none())
            || wrappers > 1
            || caller.result != Ty::Unit
                && bounds(caller.result).is_none()
                && !owner_product::foreign_wrapper_result(self.program, caller.result, scoped)
                && !(!caller.host_io && copyable_aggregate(self.program, caller.result))
            || self.function.borrowed_result.is_some()
            || !self.function.proof.writes.is_empty()
            || !self.function.locals[..self.function.parameters]
                .iter()
                .copied()
                .all(|ty| {
                    copied_scalar(ty)
                        || readonly_bytes(ty)
                        || owner_product::foreign_wrapper(self.program, ty, scoped)
                        || caller_shared == Some(ty)
                })
            || !self
                .published
                .is_some_and(|claims| claims.admits_imported_call(callee))
            || !callee.proof.no_trap
            || !callee.proof.writes.is_empty()
            || callee.borrowed_result.is_some()
        {
            return false;
        }
        let Some((&input, extra)) = callee.locals[..callee.parameters].split_first() else {
            return false;
        };
        let declared_owner = |ty| {
            matches!(ty, Ty::Aggregate { id, .. }
                if self.program.resource_types.contains(&id)
                    && self.program.opaque_types.get(&id) == Some(&binding))
        };
        let Ok(storage) = proof_budget::storage_effects(&callee.body) else {
            return false;
        };
        if !callee.host_io {
            if !(1..=2).contains(&extra.len())
                || !extra
                    .iter()
                    .all(|&ty| bounds(ty).is_some() || enum_maximum(self.program, ty).is_some())
            {
                return false;
            }
            let Some(referent) = input.record_pointee() else {
                return false;
            };
            let [Predicate::OpaqueModel(model)] = callee.proof.requires.as_slice() else {
                return false;
            };
            return input.borrow_mutability() == Some(false)
                && declared_owner(referent)
                && callee.reads.as_slice() == [0]
                && !storage.allocates
                && !storage.releases
                && callee.proof.ensures.is_none()
                && (bounds(callee.result).is_some()
                    || copyable_aggregate(self.program, callee.result))
                && model.binding == binding
                && foreign_models::unary_owner(model) == Some((0, 0, referent.words()));
        }
        if !callee.proof.requires.is_empty() {
            return false;
        }
        if callee.result == Ty::Unit {
            return extra.is_empty()
                && storage.releases
                && callee.proof.ensures.is_none()
                && declared_owner(input);
        }
        let ResultShape::ForeignChoice { variants, .. } = shape else {
            return false;
        };
        if declared_owner(input) {
            return extra.len() <= 3
                && extra
                    .iter()
                    .copied()
                    .filter(|&ty| readonly_bytes(ty))
                    .count()
                    <= 1
                && extra
                    .iter()
                    .copied()
                    .all(|ty| copied_scalar(ty) || readonly_bytes(ty))
                && variants
                    .iter()
                    .all(|variant| matches!(variant.as_slice(), [(_, ty)] if *ty == input));
        }
        if !extra.is_empty() {
            return false;
        }
        let [success, failure] = *variants else {
            return false;
        };
        let constructs_storage = storage.allocates
            || callee.calls.iter().any(|&id| {
                self.program.functions.get(id).is_some_and(|helper| {
                    helper.representation_scope == Some(binding)
                        && matches!(
                            owner_call::classify(self.program, helper),
                            Ok(Some(owner_call::Mode::Creates))
                        )
                })
            });
        matches!((success.as_slice(), failure.as_slice()), ([(_, owner)], [(_, error)])
            if constructs_storage && readonly_bytes(input) && declared_owner(*owner)
                && (bounds(*error).is_some() || enum_maximum(self.program, *error).is_some()))
    }

    fn call(
        &mut self,
        id: usize,
        args: &[Expr],
        bindings: Option<crate::ir::ErasedCallBindings>,
        path: Path,
    ) -> Check<Values> {
        if let Some(call) = id
            .checked_sub(self.program.functions.len())
            .and_then(|index| self.projected_calls.get(index))
            .filter(|call| call.is_reserve())
        {
            if !self.function.host_io || self.function.proof.terminates || bindings.is_some() {
                return Err(OUTSIDE.into());
            }
            let result = call.function(self.program)?.result;
            let mut outcomes = Vec::new();
            for (path, actuals) in self.arguments(args, path)? {
                let motion = call.storage_motion().ok_or(OUTSIDE)?;
                outcomes.extend(reserve_call::apply(
                    self.program,
                    path,
                    &actuals,
                    result,
                    id,
                    motion,
                )?);
            }
            return limit(outcomes);
        }
        if let Some(&destination) = self.transfers.get(&id) {
            if path.allocations.is_none() || bindings.is_some() {
                return Err(OUTSIDE.into());
            }
            let mut outcomes = Vec::new();
            for (path, mut actuals) in self.arguments(args, path)? {
                if actuals.len() != 2 || destination >= actuals.len() {
                    return Err(OUTSIDE.into());
                }
                let scratch = actuals.remove(destination).storage()?;
                let source = actuals.remove(0).storage()?;
                self.goal(&path, scratch.length.clone().scale(-1)?)?;
                self.goal(&path, scratch.capacity.clone().sub(source.length.clone())?)?;
                outcomes.push(storage_primitives::transfer(path, source, scratch)?);
            }
            return limit(outcomes);
        }
        if path.paired.is_some() {
            if bindings.is_some() {
                return Err(OUTSIDE.into());
            }
            let index = id
                .checked_sub(self.program.functions.len())
                .ok_or(OUTSIDE)?;
            let projected = self.projected_calls.get(index).ok_or(OUTSIDE)?;
            let helper = projected.function(self.program)?;
            let mut outcomes = Vec::new();
            for (path, actuals) in self.arguments(args, path)? {
                for &slot in &helper.proof.writes {
                    self.check_write(actuals.get(slot).ok_or(OUTSIDE)?)?;
                }
                outcomes.extend(pairs::apply_call(
                    helper,
                    projected.result_fields.as_deref(),
                    &actuals,
                    path,
                    &mut self.remaining,
                    &mut self.roots,
                )?);
            }
            return limit(outcomes);
        }
        let (helper, mut result_shape) = if let Some(index) =
            id.checked_sub(self.program.functions.len())
        {
            let projected = self.projected_calls.get(index).ok_or(OUTSIDE)?;
            let helper = projected.function(self.program)?;
            (
                helper,
                if projected.replaces_record_pair() {
                    ResultShape::RecordPair(self.program, record_pair::plan(self.program, helper)?)
                } else if projected.nominal() {
                    call_result_shape(self.program, helper)?
                } else if helper.result == Ty::Unit || bounds(helper.result).is_some() {
                    ResultShape::ProjectedScalar
                } else if let Some(fields) = projected.option_payload.as_deref() {
                    ResultShape::ProjectedRecordOption(fields)
                } else {
                    ResultShape::ProjectedIndexOption
                },
            )
        } else {
            let concrete = &self.program.functions[id];
            let shape = if foreign_resource(self.program, self.function, concrete.result) {
                ResultShape::ForeignOwner(self.program)
            } else if let Some(crate::ir::OwnedFields::Tagged(variants)) =
                foreign_choice(self.program, self.function, concrete.result)
            {
                ResultShape::ForeignChoice {
                    program: self.program,
                    caller: self.function,
                    variants,
                }
            } else if path.scoped_owner
                && let Ok(pair) = record_pair::scoped_plan(
                    self.program,
                    concrete,
                    self.function.representation_scope,
                )
            {
                ResultShape::RecordPair(self.program, pair)
            } else {
                call_result_shape(self.program, concrete)?
            };
            (concrete, shape)
        };
        if !path.entry_record_owners.is_empty()
            && bindings.is_none()
            && let Some(plan) = record_writes::call::point_write(self.program, helper)
        {
            result_shape = ResultShape::RecordPointWrite(plan);
        }
        if path.owner_product && bindings.is_some() {
            return Err(OUTSIDE.into());
        }
        check_call_signature(helper, &result_shape, args.len())?;
        let readonly = readonly_scalar_call(self.program, helper, &result_shape);
        if readonly_rows_call(helper, &result_shape) && (!readonly || bindings.is_some())
            || bindings.is_some() && row_byte_write_slot(helper, &result_shape).is_some()
        {
            return Err(OUTSIDE.into());
        }
        let moved_type = if storage::scalar_element(helper.result).is_some() {
            helper.result
        } else {
            storage::TYPE
        };
        let host_word_write = if path.scoped_owner
            && id < self.program.functions.len()
            && matches!(result_shape, ResultShape::Scalar)
            && helper.host_io
            && proof_budget::storage_effects(&self.function.body)
                .is_ok_and(|effects| !effects.allocates && !effects.releases)
        {
            scalar_write::scoped_host_origin(helper, self.function.representation_scope)
        } else {
            None
        };
        let word_view_write = if path.owner_product && matches!(result_shape, ResultShape::Scalar) {
            host_word_write.or_else(|| scalar_write::origin(helper))
        } else {
            None
        };
        let byte_view_write = path.owner_product
            && !helper.host_io
            && matches!(
                result_shape,
                ResultShape::Scalar
                    | ResultShape::Discriminant(_)
                    | ResultShape::Record(_)
                    | ResultShape::Tagged { .. }
            )
            && helper.proof.writes.len() == 1
            && helper.locals[..helper.parameters]
                .iter()
                .enumerate()
                .all(|(slot, &ty)| {
                    if helper.proof.writes.contains(&slot) {
                        mutable_slice(ty) && slice_element(ty) == Some(Ty::Unsigned(8))
                    } else {
                        bounds(ty).is_some()
                            || slice_element(ty) == Some(Ty::Unsigned(8)) && !mutable_slice(ty)
                    }
                });
        let mixed_moving_storage = matches!(result_shape, ResultShape::OwnedStorage(_))
            && helper.proof.writes.is_empty()
            && helper.locals[..helper.parameters]
                .iter()
                .filter(|&&ty| ty == moved_type)
                .count()
                == 1;
        let preserves_owners = path.allocations.is_some()
            && matches!(result_shape, ResultShape::Scalar)
            && !helper.host_io
            && helper.proof.writes.is_empty()
            && helper.locals[..helper.parameters]
                .iter()
                .all(|&ty| bounds(ty).is_some());
        let owned_result = matches!(
            result_shape,
            ResultShape::OwnedCall(..) | ResultShape::RecordPair(..)
        ) && path.allocations.is_some();
        let record_point_write = matches!(result_shape, ResultShape::RecordPointWrite(_));
        let scoped_record_move =
            path.scoped_owner && matches!(result_shape, ResultShape::RecordMove(_));
        // The independently checked helper receives no owner or writable
        // view. Its host effects and private temporary buffers cannot change
        // the caller's allocation inventory or owned memory observations.
        let scoped_host_read = path.owner_product
            && (path.scoped_owner
                || path.allocations.is_some()
                    && owner_product::layout(self.program, self.function.result).is_none()
                    && owner_product::layout_in(
                        self.program,
                        self.function.result,
                        self.function.representation_scope,
                    )
                    .is_some())
            && self.function.representation_scope.is_some()
            && helper.representation_scope == self.function.representation_scope
            && helper.host_io
            && helper.proof.no_trap
            && helper.proof.writes.is_empty()
            && helper.borrowed_result.is_none()
            && proof_budget::storage_effects(&helper.body)
                .is_ok_and(|effects| !effects.allocates && !effects.releases)
            && (helper.result == Ty::Unit
                || bounds(helper.result).is_some()
                || record_fields(self.program, helper.result)
                    .is_some_and(|fields| fields.iter().all(|&ty| bounds(ty).is_some())))
            && helper.locals[..helper.parameters].iter().all(|&ty| {
                bounds(ty).is_some()
                    || matches!(
                        ty,
                        Ty::Slice {
                            element: Element::Unsigned(8),
                            mutable: false,
                        }
                    )
            });
        let record_view_write = id
            .checked_sub(self.program.functions.len())
            .and_then(|index| self.projected_calls.get(index))
            .is_some_and(generic::Call::writes_borrowed_owner)
            || path.scoped_owner && native_record_call_write(helper, &result_shape).is_some();
        let direct_pack = matches!(result_shape, ResultShape::PackedOwner);
        let framed_append = matches!(result_shape, ResultShape::RecordAppend(_))
            && record_append::carries_word_owner(self.program, helper);
        // A checked protocol helper may write one whole local byte array
        // alongside one imported owner loan. It cannot borrow owned storage
        // as that scratch argument or carry it out through the result.
        let foreign_scratch = if path.scoped_owner
            && helper.host_io
            && helper.representation_scope == self.function.representation_scope
            && helper.proof.writes.len() == 2
            && helper.proof.writes.iter().any(|&slot| {
                foreign_resource_borrow(self.program, self.function, helper.locals[slot])
                    && helper.locals[slot].borrow_mutability() == Some(true)
            }) {
            helper.proof.writes.iter().copied().find(|&slot| {
                matches!(
                    helper.locals[slot],
                    Ty::Slice {
                        element: Element::Unsigned(8),
                        mutable: true,
                    }
                )
            })
        } else {
            None
        };
        let disjoint_foreign_call = path.owner_product
            && (matches!(
                result_shape,
                ResultShape::ForeignOwner(_) | ResultShape::ForeignChoice { .. }
            ) || helper.locals[..helper.parameters]
                .iter()
                .copied()
                .any(|ty| {
                    foreign_resource(self.program, self.function, ty)
                        || foreign_resource_borrow(self.program, self.function, ty)
                }))
            && helper.proof.no_trap
            && helper.borrowed_result.is_none()
            && matches!(
                result_shape,
                ResultShape::ForeignOwner(_)
                    | ResultShape::ForeignChoice { .. }
                    | ResultShape::Scalar
                    | ResultShape::Discriminant(_)
                    | ResultShape::Record(_)
                    | ResultShape::Tagged { .. }
            )
            && helper.locals[..helper.parameters]
                .iter()
                .copied()
                .enumerate()
                .all(|(slot, ty)| {
                    let loan = foreign_resource_borrow(self.program, self.function, ty);
                    loan || foreign_scratch == Some(slot)
                        || !helper.proof.writes.contains(&slot)
                            && (foreign_resource(self.program, self.function, ty)
                                || bounds(ty).is_some()
                                || enum_maximum(self.program, ty).is_some()
                                || matches!(
                                    ty,
                                    Ty::Slice {
                                        element: Element::Unsigned(8),
                                        mutable: false
                                    }
                                )
                                || ty.borrow_mutability() == Some(false)
                                    && ty.record_pointee().is_some_and(|ty| {
                                        record_fields(self.program, ty).is_some()
                                    }))
                })
            && proof_budget::storage_effects(&helper.body)
                .is_ok_and(|effects| !effects.allocates && !effects.releases);
        let preserves_lifetimes = preserves_owners
            || disjoint_foreign_call
            || owned_result
            || readonly
            || record_point_write
            || record_view_write
            || direct_pack
            || framed_append
            || scoped_record_move
            || scoped_host_read
            || word_view_write.is_some()
            || mixed_moving_storage
                && path.allocations.is_some()
                && scalar_append::summary(helper).is_some()
            || path
                .allocations
                .as_ref()
                .is_some_and(storage_primitives::Allocations::entry_only)
                && (readonly || byte_view_write || mixed_moving_storage && !helper.host_io);
        if path.allocations.is_some() && !preserves_lifetimes
            || path.owner_product
                && !(mixed_moving_storage
                    || disjoint_foreign_call
                    || preserves_owners
                    || readonly
                    || byte_view_write
                    || owned_result
                    || record_point_write
                    || record_view_write
                    || scoped_host_read
                    || word_view_write.is_some()
                    || direct_pack
                    || matches!(
                        result_shape,
                        ResultShape::RecordOwner(_)
                            | ResultShape::RecordMove(_)
                            | ResultShape::RecordAppend(_)
                            | ResultShape::OpaqueOwnerProduct(_)
                    ))
            || helper.host_io && !self.function.host_io
            || self.function.proof.terminates && !helper.proof.terminates
        {
            return Err(OUTSIDE.into());
        }
        let isolated_lifecycle = !path.owner_product
            && bindings.is_none()
            && self.isolated_foreign_call(helper, &result_shape);
        let imports_model_facts = isolated_lifecycle
            && proof_budget::storage_effects(&self.function.body)
                .is_ok_and(|effects| !effects.loops);
        let arguments = self.arguments(args, path)?;
        let mut outcomes = Vec::new();
        for (mut path, actuals) in arguments {
            if let Some(slot) = foreign_scratch
                && disjoint_foreign_call
            {
                let Some(Value::Slice(scratch)) = actuals.get(slot) else {
                    return Err(OUTSIDE.into());
                };
                let whole_local = scratch.mutable
                    && scratch.origin >= LITERAL_ORIGIN
                    && scratch.offset == Linear::constant(0)
                    && path.values.iter().enumerate().any(|(index, place)| {
                        self.function.mutable_locals.contains(&index)
                            && matches!(self.function.locals[index],
                                Ty::Array { element: Element::Unsigned(8), len } if len <= 4096)
                            && matches!(place, Some(Value::Slice(view)) if view.origin == scratch.origin
                                && view.offset == scratch.offset && view.length == scratch.length)
                    });
                if !whole_local || actuals.iter().enumerate().any(|(index, argument)| {
                    index != slot
                        && matches!(argument, Value::Slice(view) if view.origin == scratch.origin)
                }) {
                    return Err(OUTSIDE.into());
                }
            }
            let erased_frame = capture::call_entry(&mut path, helper, bindings)?;
            if !isolated_lifecycle {
                for requirement in &helper.proof.requires {
                    history::prepare(self.program, helper, requirement, &mut path)?;
                }
            }
            // A terminal scalar projection needs the callee's entry checks,
            // effects and typed result cells. It has no subsequent claim
            // that can consume a postcondition premise.
            let use_guarantee = !isolated_lifecycle
                && (bindings.is_some()
                    || !matches!(result_shape, ResultShape::Record(_))
                    || !self.terminal_projection(id));
            if let Some((_, ensures)) = &helper.proof.ensures
                && use_guarantee
            {
                history::prepare(self.program, helper, ensures, &mut path)?;
            }
            let following_history = history::advance(&path, id, &actuals)?;
            let mut changed_locals = Vec::new();
            for &slot in &helper.proof.writes {
                let value = actuals.get(slot).ok_or(OUTSIDE)?;
                if let Value::Reference(reference) = value {
                    if !reference.mutable
                        || !reference.local
                            && !self.function.proof.writes.contains(&reference.origin)
                    {
                        return Err(OUTSIDE.into());
                    }
                    if reference.local {
                        changed_locals.push(reference.origin);
                    }
                } else if let Value::ForeignLoan {
                    origin,
                    mutable,
                    local_owned,
                    ..
                } = value
                {
                    if !mutable || !(*local_owned || self.function.proof.writes.contains(origin)) {
                        return Err(OUTSIDE.into());
                    }
                } else {
                    // A checked write through an owned byte view is internal to the caller.
                    let owned = (byte_view_write || record_point_write || record_view_write)
                        && matches!(value, Value::Slice(view) if view.mutable
                        && (record_point_write || record_view_write || view.element == Ty::Unsigned(8)) && path.values.iter().any(|place| {
                            matches!(place, Some(Value::Storage(owner)) if owner.origin == view.origin && owner.element == view.element)
                        }));
                    if word_view_write == Some(slot) {
                        scalar_write::open_owned_loan(
                            &mut path,
                            &actuals,
                            slot,
                            helper.locals[slot],
                            host_word_write == Some(slot),
                        )?;
                    } else if !owned {
                        self.check_write(value)?;
                    }
                }
            }
            if let [slot] = helper.proof.writes.as_slice()
                && let Some(Value::Slice(actual)) = actuals.get(*slot)
                && record_writes::native_view(actual)
                && let Some(Value::Slice(original)) =
                    path.values.get(actual.origin).and_then(Option::as_ref)
                && record_writes::native_view(original)
                && actual.offset == Linear::constant(0)
                && actual.offset == original.offset
                && (actual.length == original.length
                    || native_record_call_write(helper, &result_shape) == Some(*slot))
            {
                path.record_permutation_call = Some(record_writes::PermutationCall::capture(
                    &path, original, actual,
                ));
            }
            let caller_values = std::mem::take(&mut path.values);
            let source_frames = path.source_frames;
            let mut counted_calls = path.counted_calls.take();
            if let Some(count) = &mut counted_calls
                && self
                    .function
                    .proof
                    .counted_callee
                    .is_some_and(|target| target.target == id)
            {
                *count = count.clone().add(Linear::constant(1))?;
            }
            let (requirements, returns) = apply_value_contract(
                helper,
                &result_shape,
                actuals,
                path,
                &mut self.remaining,
                erased_frame.is_some(),
                use_guarantee,
            )?;
            for obligation in requirements {
                record_root(&mut self.roots, obligation)?;
            }
            for (mut path, result) in returns {
                if imports_model_facts && let Some((slot, postcondition)) = &helper.proof.ensures {
                    path.foreign_models
                        .import_result(*slot, postcondition, &result)?;
                }
                history::retain_advanced(&mut path, &following_history)?;
                path.values = caller_values.clone();
                for &origin in &changed_locals {
                    records::restore_local(&mut path, origin)?;
                }
                if let Some(frame) = &erased_frame {
                    frame.restore(&mut path)?;
                }
                path.source_frames = source_frames;
                path.call_record_generation = None;
                path.record_permutation_call = None;
                path.call_entry_writes = None;
                path.call_preserved_word_allocation = None;
                path.call_preserved_ranges = None;
                path.counted_calls = counted_calls.clone();
                outcomes.push((path, result));
            }
        }
        limit(outcomes)
    }

    fn arguments(&mut self, args: &[Expr], path: Path) -> Check<Vec<(Path, Vec<Value>)>> {
        let mut arguments = vec![(path, Vec::with_capacity(args.len()))];
        for arg in args {
            let mut next = Vec::new();
            for (path, values) in arguments {
                for (path, value) in self.expression(arg, path)? {
                    let mut values = values.clone();
                    values.push(value);
                    next.push((path, values));
                }
            }
            arguments = limit(next)?;
        }
        Ok(arguments)
    }

    fn check_write(&self, argument: &Value) -> Check<usize> {
        let slice = argument.clone().slice()?;
        if !slice.mutable
            || slice.origin >= LITERAL_ORIGIN && slice.record_fields.is_some()
            || slice.origin < LITERAL_ORIGIN && !self.function.proof.writes.contains(&slice.origin)
        {
            return Err(OUTSIDE.into());
        }
        Ok(slice.origin)
    }

    fn host_call(&mut self, import: Import, args: &[Expr], path: Path) -> Check<Values> {
        if path.owner_product {
            let effects = proof_budget::storage_effects(&self.function.body)?;
            // These SQLite adapters use scalar handles and immutable byte
            // views. Their results supply no facts about the Truss owner.
            let admitted = if !path.scoped_owner {
                matches!(
                    import,
                    Import::SqliteOpenMemory | Import::SqliteOpenFile | Import::SqliteClose
                ) && self.function.representation_scope.is_some()
                    && owner_product::layout(self.program, self.function.result).is_none()
                    && owner_product::layout_in(
                        self.program,
                        self.function.result,
                        self.function.representation_scope,
                    )
                    .is_some()
                    && self.function.locals[..self.function.parameters]
                        .iter()
                        .all(|&ty| {
                            bounds(ty).is_some()
                                || matches!(
                                    ty,
                                    Ty::Slice {
                                        mutable: false,
                                        element: Element::Unsigned(8),
                                    }
                                )
                        })
            } else if self.function.result == Ty::Unit && effects.releases {
                matches!(import, Import::SqliteFinalize | Import::SqliteClose)
            } else {
                self.function.result != Ty::Unit
                    && !effects.releases
                    && matches!(
                        import,
                        Import::SqliteOpenMemory
                            | Import::SqlitePrepareOne
                            | Import::SqliteFinalize
                            | Import::SqliteClose
                            | Import::SqliteStep
                            | Import::SqliteParameterCount
                            | Import::SqliteBindNull
                            | Import::SqliteBindInteger
                            | Import::SqliteBindText
                            | Import::SqliteBindBlob
                            | Import::SqliteAutocommit
                    )
            };
            if !admitted || path.scoped_owner && effects.allocates || effects.loops {
                return Err(OUTSIDE.into());
            }
        }
        let abi = import.external_abi().ok_or(OUTSIDE)?;
        let checked_path = import.checked_path().is_some();
        let projected_slice =
            matches!(import, Import::Getattrlistbulk | Import::SocketPendingError)
                || import.socket_address_extent().is_some();
        if !self.function.host_io
            || !abi.projections.is_empty() && !checked_path && !projected_slice
            || !abi.params.iter().copied().eq(args.iter().map(|arg| arg.ty))
        {
            return Err(OUTSIDE.into());
        }
        let mut outcomes = Vec::new();
        for (mut path, actuals) in self.arguments(args, path)? {
            if path.stable_file.is_some() {
                match import {
                    Import::RegularFileLength => {
                        let [descriptor] = args else {
                            return Err(OUTSIDE.into());
                        };
                        outcomes.extend(stable_file::length(path, descriptor)?);
                        continue;
                    }
                    Import::FileReadAt | Import::LinuxStableReadAt => {
                        let [descriptor, destination, at] = args else {
                            return Err(OUTSIDE.into());
                        };
                        let [_, output, offset] = actuals.as_slice() else {
                            return Err(OUTSIDE.into());
                        };
                        if !matches!(destination.kind, ExprKind::Local(slot) if slot < self.function.parameters)
                            || !matches!(at.kind, ExprKind::Local(_))
                        {
                            return Err(OUTSIDE.into());
                        }
                        self.check_write(output)?;
                        let view = output.clone().slice()?;
                        let offset = offset.clone().scalar()?;
                        let extent = stable_file::from_descriptor(&path, descriptor)?;
                        for goal in stable_file::read_guards(&view, &offset, &extent)? {
                            self.goal(&path, goal)?;
                        }
                        outcomes.extend(stable_file::read(path, view, offset, extent)?);
                        continue;
                    }
                    Import::ErrnoValue => {}
                    _ => return Err(OUTSIDE.into()),
                }
            }
            if matches!(import, Import::MemoryMap | Import::MemoryUnmap) {
                outcomes.extend(regions::host(import, path, &actuals)?);
                continue;
            }
            if let Some(family) = import.dns_family() {
                let name = actuals[0].clone().slice()?;
                let address = actuals[1].clone().slice()?;
                self.goal(&path, name.length.clone().sub(Linear::constant(2))?)?;
                self.goal(&path, Linear::constant(254).sub(name.length.clone())?)?;
                let last = name.length.clone().sub(Linear::constant(1))?;
                let terminal = path.read(name, last, Ty::Unsigned(8), false, &mut self.roots)?;
                self.goal(&path, terminal.scale(-1)?)?;
                let expected = Linear::constant(if family == 2 { 4 } else { 20 });
                self.goal(&path, address.length.clone().sub(expected.clone())?)?;
                self.goal(&path, expected.sub(address.length)?)?;
            }
            if projected_slice {
                for &(slot, projection) in abi.projections {
                    let count = match projection {
                        Projection::FixedSlice(count) | Projection::ExactSliceExtent(count) => {
                            count
                        }
                        _ => return Err(OUTSIDE.into()),
                    };
                    let slice = actuals[slot].clone().slice()?;
                    let expected = Linear::constant(count as i128);
                    self.goal(&path, slice.length.clone().sub(expected.clone())?)?;
                    self.goal(&path, expected.sub(slice.length)?)?;
                }
            }
            for &slot in abi.writes {
                let origin = self.check_write(&actuals[slot])?;
                windows::forget(&mut path, origin);
            }
            // A returning host adapter supplies a value at the declared ABI
            // width and can modify only its declared exclusive arguments.
            let result = if abi.result == Ty::Unit {
                Linear::constant(0)
            } else {
                path.fresh(abi.result)?
            };
            outcomes.push((path, Value::Scalar(result)));
        }
        limit(outcomes)
    }

    fn cast(&mut self, ty: Ty, value: &Expr, path: Path) -> Check<Values> {
        let (minimum, maximum) = ty.integer_range().ok_or(OUTSIDE)?;
        let source_signed = matches!(value.ty, Ty::Signed(_));
        if value.ty.integer_range().is_none() {
            return Err(OUTSIDE.into());
        }
        let results = self.expression(value, path)?;
        for (path, value) in &results {
            let value = value.clone().scalar()?;
            if minimum < 0 || source_signed {
                self.goal(path, value.clone().sub(Linear::constant(minimum))?)?;
            }
            if ty != Ty::Unsigned(64) || source_signed {
                self.goal(path, Linear::constant(maximum).sub(value)?)?;
            }
        }
        Ok(results)
    }

    fn reinterpret(&mut self, ty: Ty, value: &Expr, path: Path) -> Check<Values> {
        let bits = ty.integer_bits().ok_or(OUTSIDE)?;
        if value.ty.integer_bits() != Some(bits) {
            return Err(OUTSIDE.into());
        }
        let values = self.expression(value, path)?;
        if value.ty == ty {
            return Ok(values);
        }
        let from_signed = matches!(value.ty, Ty::Signed(_));
        let modulus = 1_i128 << bits;
        let (op, threshold, adjustment) = if from_signed {
            (Comparison::Less, 0, modulus)
        } else {
            (Comparison::GreaterEqual, modulus / 2, -modulus)
        };
        let mut outcomes = Vec::new();
        for (path, value) in values {
            let value = value.scalar()?;
            for (path, adjust) in compare(path, value.clone(), Linear::constant(threshold), op)? {
                let value = if adjust {
                    value.clone().add(Linear::constant(adjustment))?
                } else {
                    value.clone()
                };
                outcomes.push((path, Value::Scalar(value)));
            }
        }
        limit(outcomes)
    }

    fn binary(
        &mut self,
        op: Binary,
        left: &Expr,
        right: &Expr,
        ty: Ty,
        path: Path,
    ) -> Check<Values> {
        let nominal = if enum_maximum(self.program, left.ty).is_some() {
            if left.ty != right.ty || !matches!(op, Binary::Equal | Binary::NotEqual) {
                return Err(OUTSIDE.into());
            }
            Some(left.ty)
        } else {
            None
        };
        let operand = |value: Value| match nominal {
            Some(ty) => value.into_cell(ty),
            None => value.scalar(),
        };
        let mut outcomes = Vec::new();
        for (path, left) in self.expression(left, path)? {
            let left = operand(left)?;
            if matches!(op, Binary::And | Binary::Or) {
                for (path, truth) in boolean(path, left)? {
                    if truth == (op == Binary::And) {
                        outcomes.extend(self.expression(right, path)?);
                    } else {
                        outcomes.push((path, Value::Scalar(Linear::constant(i128::from(truth)))));
                    }
                }
                continue;
            }
            for (path, right) in self.expression(right, path)? {
                let right = operand(right)?;
                match op {
                    Binary::Add | Binary::Subtract | Binary::Multiply => {
                        let (minimum, maximum) = ty.integer_range().ok_or(OUTSIDE)?;
                        let value = match op {
                            Binary::Add => left.clone().add(right)?,
                            Binary::Subtract => left.clone().sub(right)?,
                            _ => product(left.clone(), right)?,
                        };
                        if op == Binary::Subtract || minimum < 0 {
                            self.goal(&path, value.clone().sub(Linear::constant(minimum))?)?;
                        }
                        if op != Binary::Subtract || minimum < 0 {
                            self.goal(&path, Linear::constant(maximum).sub(value.clone())?)?;
                        }
                        outcomes.push((path, Value::Scalar(value)));
                    }
                    Binary::Divide | Binary::Modulo => {
                        let Some((0, maximum)) = ty.integer_range() else {
                            return Err(OUTSIDE.into());
                        };
                        let mut path = path;
                        let value = division::unsigned(
                            &mut path,
                            left.clone(),
                            right,
                            maximum,
                            op == Binary::Modulo,
                            &mut self.roots,
                        )?;
                        outcomes.push((path, Value::Scalar(value)));
                    }
                    operation if operation.bitwise() => {
                        let Ty::Unsigned(width) = ty else {
                            return Err(OUTSIDE.into());
                        };
                        if operation.shifts() {
                            self.goal(
                                &path,
                                Linear::constant(i128::from(width) - 1).sub(right.clone())?,
                            )?;
                        }
                        let constant = if left.terms.is_empty() && right.terms.is_empty() {
                            operation.bits(
                                u64::try_from(left.constant).map_err(|_| OUTSIDE)?,
                                u64::try_from(right.constant).map_err(|_| OUTSIDE)?,
                                width,
                            )
                        } else {
                            None
                        };
                        let mut path = path;
                        let value = match constant {
                            Some(value) => Linear::constant(i128::from(value)),
                            None => path.fresh(ty)?,
                        };
                        outcomes.push((path, Value::Scalar(value)));
                    }
                    _ => {
                        let operation = comparison(op).ok_or(OUTSIDE)?;
                        outcomes.extend(
                            compare(path, left.clone(), right, operation)?
                                .into_iter()
                                .map(|(path, truth)| {
                                    (path, Value::Scalar(Linear::constant(i128::from(truth))))
                                }),
                        );
                    }
                }
            }
        }
        limit(outcomes)
    }

    fn pack(
        &mut self,
        ty: Ty,
        tag: Option<u64>,
        fields: &[(usize, Expr)],
        path: Path,
    ) -> Check<Values> {
        if let Some(extent) = private_owned_bytes(self.program, self.function, ty) {
            let [(0, value)] = fields else {
                return Err(OUTSIDE.into());
            };
            if tag.is_some()
                || literal_array(value.ty) != Some((Ty::Unsigned(8), extent))
                || !matches!(value.kind, ExprKind::Array(_) | ExprKind::RepeatArray(_))
            {
                return Err(OUTSIDE.into());
            }
            return self
                .expression(value, path)?
                .into_iter()
                .map(|(path, value)| {
                    let mut view = value.slice()?;
                    view.mutable = true;
                    Ok((path, Value::OwnedInlineBytes { ty, view }))
                })
                .collect();
        }
        if let Some(layout) = storage::owned_layout(self.program, ty)
            .or_else(|| foreign_choice(self.program, self.function, ty))
            .or_else(|| {
                (path.owner_product
                    || owner_product::foreign_wrapper_result(
                        self.program,
                        ty,
                        self.function.representation_scope,
                    ))
                .then(|| {
                    owner_product::layout_in(self.program, ty, self.function.representation_scope)
                })
                .flatten()
            })
        {
            use crate::ir::OwnedFields;
            let expected = match (tag, layout) {
                (Some(ordinal), OwnedFields::Tagged(variants)) => {
                    variants.get(ordinal as usize).ok_or(OUTSIDE)?
                }
                (None, OwnedFields::Record(fields)) => fields,
                _ => return Err(OUTSIDE.into()),
            };
            if fields.len() != expected.len() {
                return Err(OUTSIDE.into());
            }
            let mut paths = vec![(path, Vec::with_capacity(fields.len()))];
            for (offset, value) in fields {
                if !expected.contains(&(*offset, value.ty)) {
                    return Err(OUTSIDE.into());
                }
                let mut next = Vec::new();
                for (path, fields) in paths {
                    for (path, cell) in self.expression(value, path)? {
                        let mut owned = fields.clone();
                        if owned
                            .iter()
                            .any(|field: &storage::Field| field.offset == *offset)
                        {
                            return Err(OUTSIDE.into());
                        }
                        owned.push(storage::Field {
                            offset: *offset,
                            ty: value.ty,
                            value: cell,
                        });
                        next.push((path, owned));
                    }
                }
                paths = limit(next)?;
            }
            return Ok(paths
                .into_iter()
                .map(|(path, fields)| (path, Value::OwnedStorage { ty, tag, fields }))
                .collect());
        }
        if let Some(maximum) = enum_maximum(self.program, ty) {
            let ordinal = i128::from(tag.ok_or(OUTSIDE)?);
            if !fields.is_empty() || ordinal > maximum {
                return Err(OUTSIDE.into());
            }
            return Ok(vec![(
                path,
                Value::Discriminant {
                    ty,
                    ordinal: Linear::constant(ordinal),
                },
            )]);
        }
        let shape = typed_record_fields(self.program, self.function, ty)
            .or_else(|| self.nominal_result_fields(ty).map(Cow::Borrowed))
            .or_else(|| record_writes::nominal_shape(self.entry, ty).map(Cow::Owned));
        let variant = if let Some(tag) = tag {
            let Ty::Aggregate { id, .. } = ty else {
                return Err(OUTSIDE.into());
            };
            if !copyable_aggregate(self.program, ty) {
                return Err(OUTSIDE.into());
            }
            let nominal = match self.nominal_layout {
                Some(NominalResult::Tagged(tags)) if ty == self.function.result => Some(tags),
                _ => None,
            };
            Some(
                nominal
                    .or_else(|| {
                        self.program
                            .flat_scalar_variants
                            .get(&id)
                            .map(Vec::as_slice)
                    })
                    .and_then(|tags| tags.get(tag as usize))
                    .ok_or(OUTSIDE)?,
            )
        } else {
            if shape.is_none() {
                return Err(OUTSIDE.into());
            }
            None
        };
        let mut paths = vec![(path, vec![None; ty.words()])];
        for (offset, expression) in fields {
            let tagged_cells = resources::payload(self.program, expression.ty)
                .map(|payload| [expression.ty, payload]);
            let cells = tagged_cells
                .as_ref()
                .map(|fields| &fields[..])
                .or_else(|| record_fields(self.program, expression.ty))
                .unwrap_or_else(|| std::slice::from_ref(&expression.ty));
            let valid = if let Some(shape) = &shape {
                tag.is_none() && shape.get(*offset..*offset + cells.len()) == Some(cells)
            } else {
                variant.is_some_and(|variant| {
                    cells
                        .iter()
                        .enumerate()
                        .all(|(relative, &ty)| variant.contains(&(*offset + relative, ty)))
                })
            };
            if !valid {
                return Err(OUTSIDE.into());
            }
            let mut next = Vec::new();
            for (path, assigned) in paths {
                for (path, value) in self.expression(expression, path)? {
                    let mut values = assigned.clone();
                    let cells = match value {
                        Value::Record(cells) => cells,
                        Value::Tagged { .. } if tagged_cells.is_some() => {
                            resources::cells(self.program, expression.ty, value)?
                        }
                        other => vec![other.into_cell(expression.ty)?],
                    };
                    for (relative, cell) in cells.into_iter().enumerate() {
                        if values
                            .get_mut(*offset + relative)
                            .ok_or(OUTSIDE)?
                            .replace(cell)
                            .is_some()
                        {
                            return Err(OUTSIDE.into());
                        }
                    }
                    next.push((path, values));
                }
            }
            paths = limit(next)?;
        }
        paths
            .into_iter()
            .map(|(path, values)| {
                if let Some(tag) = tag {
                    if variant
                        .ok_or(OUTSIDE)?
                        .iter()
                        .any(|(offset, _)| values[*offset].is_none())
                    {
                        return Err(OUTSIDE.into());
                    }
                    return Ok((
                        path,
                        Value::Tagged {
                            tag,
                            fields: values,
                        },
                    ));
                }
                let values = values
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or(OUTSIDE)?;
                Ok((path, Value::Record(values)))
            })
            .collect()
    }
}

// Clauses advance only the paths on which they hold. Formula evaluation
// still checks the bounds of each term evaluated on a short-circuit path.
fn retain_true(
    predicate: &Predicate,
    path: Path,
    entry: &[Value],
    old: bool,
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    let mut accepted = Vec::new();
    match predicate {
        Predicate::And(left, right) => {
            tick(remaining)?;
            for path in retain_true(left, path, entry, old, require, remaining, roots)? {
                accepted.extend(retain_true(
                    right, path, entry, old, require, remaining, roots,
                )?);
            }
        }
        Predicate::Or(left, right) => {
            tick(remaining)?;
            for (path, holds) in evaluate_predicate(left, path, entry, old, remaining, roots)? {
                if holds {
                    accepted.push(path);
                } else {
                    accepted.extend(retain_true(
                        right, path, entry, old, require, remaining, roots,
                    )?);
                }
            }
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            tick(remaining)?;
            for (path, holds) in evaluate_predicate(condition, path, entry, old, remaining, roots)?
            {
                let branch = if holds {
                    then_predicate
                } else {
                    else_predicate
                };
                accepted.extend(retain_true(
                    branch, path, entry, old, require, remaining, roots,
                )?);
            }
        }
        Predicate::Old(inner) => {
            tick(remaining)?;
            return retain_true(inner, path, entry, true, require, remaining, roots);
        }
        Predicate::OpaqueModel(spec)
            if !require
                && !old
                && let Some(Predicate::OpaqueModel(delegate)) = spec.concrete.as_deref()
                && spec.binding != delegate.binding =>
        {
            let mut path = path;
            if !foreign_models::assume_delegated(delegate, &mut path, entry)? {
                return Err(OUTSIDE.into());
            }
            accepted.push(path);
        }
        Predicate::OpaqueModel(spec)
            if !require
                && (path.scoped_owner
                    || entry
                        .iter()
                        .any(|value| matches!(value, Value::BorrowedStorageProduct(_)))) =>
        {
            tick(remaining)?;
            return retain_true(
                spec.concrete.as_deref().ok_or(OUTSIDE)?,
                path,
                entry,
                old,
                require,
                remaining,
                roots,
            );
        }
        Predicate::ResultMatch {
            local,
            offset: 0,
            arms,
            ..
        } if path.row_changes.is_some()
            && let Value::OwnedStorage { tag: Some(tag), .. } =
                slot_value(*local, &path, entry, old)? =>
        {
            let (_, selected) = arms
                .iter()
                .find(|(value, _)| *value == tag)
                .ok_or(OUTSIDE)?;
            return retain_true(selected, path, entry, old, require, remaining, roots);
        }
        Predicate::ChainIndex(spec) if !old => {
            let mut path = path;
            chain::retain(spec, &mut path, entry, require, remaining, roots)?;
            accepted.push(path);
        }
        Predicate::ResultMatch {
            local,
            offset: 0,
            arms,
            ..
        } if path.word_frame.is_some()
            && let Value::Tagged { tag, .. } = slot_value(*local, &path, entry, old)? =>
        {
            let (_, selected) = arms
                .iter()
                .find(|(value, _)| *value == tag)
                .ok_or(OUTSIDE)?;
            return retain_true(selected, path, entry, old, require, remaining, roots);
        }
        Predicate::RowPrefix(spec) if !old => {
            let mut path = path;
            tick(remaining)?;
            row_prefix::retain(spec, &mut path, entry, require, remaining, roots)?;
            accepted.push(path);
        }
        Predicate::Pairs(spec)
            if !old
                && !require
                && spec.keys.is_none()
                && spec.swap.is_none()
                && !path.source_frames
                && path.call_record_generation.is_some() =>
        {
            let mut path = path;
            record_writes::retain_call_permutation(spec, &mut path, entry)?;
            accepted.push(path);
        }
        Predicate::Pairs(spec)
            if !old
                && !require
                && spec.keys.is_none()
                && path.source_frames
                && path.record_generation != 0 =>
        {
            let Some(Value::Slice(view)) = entry.get(spec.values) else {
                return Err(OUTSIDE.into());
            };
            if path.record_transposition != Some(view.origin)
                || spec.swap.is_some()
                || spec.value_element.ty() != view.element
            {
                return Err(OUTSIDE.into());
            }
            accepted.push(path);
        }
        Predicate::SequencePrefix(spec)
            if !old && matches!(spec.rhs, crate::proof::PrefixRhs::HeapChild(_)) =>
        {
            tick(remaining)?;
            return heap_edges::retain(spec, path, entry, require, remaining, roots);
        }
        Predicate::BytePatternAbsent(spec) => {
            tick(remaining)?;
            accepted.push(byte_pattern::retain(
                spec, path, entry, old, require, remaining, roots,
            )?);
        }
        Predicate::Quantified(claim)
            if matches!(claim.action, crate::proof::QuantifiedAction::Claim) =>
        {
            let mut path = path;
            if model_facts::holds(&mut path, entry, claim, old, require, remaining, roots)? {
                accepted.push(path);
            } else {
                for (path, holds) in
                    evaluate_predicate(predicate, path, entry, old, remaining, roots)?
                {
                    if holds {
                        accepted.push(path);
                    } else if require {
                        record_goal(roots, &path.facts, Linear::constant(-1))?;
                    }
                }
            }
        }
        _ => {
            for (path, holds) in evaluate_predicate(predicate, path, entry, old, remaining, roots)?
            {
                if holds {
                    accepted.push(path);
                } else if require {
                    record_goal(roots, &path.facts, Linear::constant(-1))?;
                }
            }
        }
    }
    limit(accepted)
}

fn evaluate_predicate(
    predicate: &Predicate,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    tick(remaining)?;
    match predicate {
        Predicate::Truth(value) => Ok(vec![(path, *value)]),
        Predicate::RowPrefix(spec) if !old => {
            row_prefix::retain(spec, &mut path, entry, true, remaining, roots)?;
            Ok(vec![(path, true)])
        }
        Predicate::StableFile(slot) => {
            stable_file::extent(&path, *slot)?;
            Ok(vec![(path, true)])
        }
        Predicate::Boolean(slot) => {
            let value = slot_value(*slot, &path, entry, old)?.scalar()?;
            boolean(path, value)
        }
        Predicate::BooleanField { local, offset } => {
            let value =
                records::field(&slot_value(*local, &path, entry, old)?, *offset, &path, old)?;
            boolean(path, value)
        }
        Predicate::Unchanged(slot) => {
            let value = slot_value(*slot, &path, entry, old)?;
            if matches!(value, Value::Reference(_)) {
                return records::unchanged(path, entry, *slot, old);
            }
            let slice = value.slice()?;
            windows::unchanged(path, &slice)
        }
        Predicate::Pairs(spec) if spec.keys.is_none() => {
            record_writes::transposition(spec, path, entry, old, remaining, roots)
        }
        Predicate::Pairs(spec) => pairs::evaluate(spec, path, entry, old, remaining, roots),
        Predicate::LexWitness(spec) => lex::witness(spec, path, entry, old, remaining, roots),
        Predicate::SameElementsExcept {
            local,
            index,
            second,
            element: Element::Unsigned(64),
        } if path.paired.is_some() && !old => pairs::scalar_frame(
            path,
            entry,
            *local,
            index,
            second.as_ref(),
            remaining,
            roots,
        ),
        Predicate::SameElementsExcept {
            local,
            index,
            second: Some(second),
            element: Element::Record { .. },
        } if !old => {
            record_writes::two_point_frame(path, entry, *local, index, second, remaining, roots)
        }
        Predicate::SameElementsExcept {
            local,
            index,
            second: None,
            element,
        } => record_writes::frame(
            &mut path, entry, old, remaining, roots, *local, index, *element,
        ),
        Predicate::AllocationRejected {
            local,
            offset,
            bytes,
        } => {
            let value = slot_value(*local, &path, entry, old)?;
            let extent = bytes
                .as_ref()
                .map(|term| evaluate_term(term, &mut path, entry, old, remaining, roots))
                .transpose()?;
            storage::allocation_rejected(path, &value, *offset, extent)
        }
        Predicate::SameAllocation {
            destination,
            source,
            element,
        } if path.allocations.is_some()
            || !path.entry_record_owners.is_empty()
            || *element == Element::Unsigned(8) =>
        {
            let destination = slot_value(destination.local, &path, entry, old || destination.old)?
                .storage_at(destination.offset)?;
            let source = slot_value(source.local, &path, entry, old || source.old)?
                .storage_at(source.offset)?;
            if destination.element != element.ty() || source.element != element.ty() {
                return Err(OUTSIDE.into());
            }
            if destination.allocation != source.allocation
                && [destination.allocation, source.allocation]
                    .iter()
                    .any(|owner| path.uncertain_owner_allocations.contains(owner))
            {
                return Err(OUTSIDE.into());
            }
            Ok(vec![(path, destination.allocation == source.allocation)])
        }
        Predicate::SameElements {
            destination,
            source,
            element,
        } if path.owner_product && *element != Element::Unsigned(8) => {
            owner_product::same_elements(path, entry, old, *destination, *source, *element)
        }
        Predicate::SameElements {
            destination,
            source,
            element: Element::Unsigned(8),
        } => {
            let extent = |item: &crate::proof::ProofStorage| {
                let length = match item.offset {
                    Some(offset) => Term::Field {
                        local: item.local,
                        offset: offset + 1,
                        ty: Ty::Unsigned(64),
                    },
                    None => Term::Length(item.local),
                };
                if item.old {
                    Term::Old(Box::new(length))
                } else {
                    length
                }
            };
            let equality =
                Predicate::Compare(Comparison::Equal, extent(destination), extent(source));
            let content = Predicate::SameElementsRange {
                destination: *destination,
                source: *source,
                start: Term::Constant(0),
                count: extent(source),
                element: Element::Unsigned(8),
            };
            evaluate_predicate(
                &Predicate::And(Box::new(equality), Box::new(content)),
                path,
                entry,
                old,
                remaining,
                roots,
            )
        }
        Predicate::Quantified(claim)
            if !old
                && (path.scoped_owner || path.owner_product && path.allocations.is_none())
                && !scalar_prefix::has_scalar_coordinates(&path, entry, claim)
                && matches!(claim.action, crate::proof::QuantifiedAction::Claim)
                && matches!(claim.formula, crate::proof::QuantifiedBody::Compare(..)) =>
        {
            model_facts::scoped_comparison(path, entry, claim, remaining, roots)
        }
        Predicate::Quantified(claim)
            if matches!(claim.action, crate::proof::QuantifiedAction::Claim)
                && model_facts::holds(&mut path, entry, claim, old, true, remaining, roots)? =>
        {
            Ok(vec![(path, true)])
        }
        Predicate::Quantified(claim)
            if !old
                && matches!(claim.action, crate::proof::QuantifiedAction::Claim)
                && model_facts::readonly_byte_scope(&path, entry)
                && !model_facts::source_bounded(&claim.formula) =>
        {
            model_facts::readonly_byte_statement(path, entry, claim, remaining, roots)
        }
        Predicate::Quantified(claim)
            if !old
                && record_writes::quantified::readonly_witness(
                    &mut path, entry, claim, remaining, roots,
                )? =>
        {
            let claim = crate::proof::QuantifiedClaim {
                formula: claim.formula.clone(),
                action: crate::proof::QuantifiedAction::Claim,
            };
            if !model_facts::holds(&mut path, entry, &claim, old, false, remaining, roots)? {
                return Err(OUTSIDE.into());
            }
            Ok(vec![(path, true)])
        }
        Predicate::Quantified(claim)
            if !old
                && let Some(paths) =
                    scalar_prefix::evaluate(claim, &path, entry, remaining, roots)? =>
        {
            Ok(paths)
        }
        Predicate::Quantified(claim)
            if !old
                && (path.scoped_owner
                    || matches!(claim.action, crate::proof::QuantifiedAction::Instantiate(_))
                        && model_facts::readonly_byte_scope(&path, entry))
                && matches!(
                    claim.action,
                    crate::proof::QuantifiedAction::Generalize { .. }
                        | crate::proof::QuantifiedAction::Instantiate(_)
                        | crate::proof::QuantifiedAction::Witness(_)
                ) =>
        {
            model_facts::scoped_action(path, entry, claim, remaining, roots)
        }
        Predicate::Quantified(claim)
            if let Some(value) =
                record_writes::quantified::empty_domain(&path, entry, claim, old)? =>
        {
            Ok(vec![(path, value)])
        }
        Predicate::Quantified(claim) if !old && !path.record_writes.is_empty() => {
            record_writes::quantified::check(&path, entry, claim, remaining, roots)?;
            Ok(vec![(path, true)])
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element: element @ Element::Record { .. },
        } => {
            let frame = record_writes::storage_range(
                &mut path,
                entry,
                old,
                (*destination, *source),
                (start, count),
                *element,
                remaining,
                roots,
            )?;
            Ok(vec![(path, frame)])
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element: element @ Element::Unsigned(16 | 32 | 64),
        } if path.word_frame.is_some() => scalar_write::range(
            path,
            entry,
            old,
            (*destination, *source),
            (start, count),
            element.ty(),
            remaining,
            roots,
        ),
        Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element: element @ Element::Unsigned(8 | 16 | 32 | 64),
        } => {
            for place in [destination, source] {
                let owner = slot_value(place.local, &path, entry, old || place.old)?
                    .storage_at(place.offset)?;
                if owner.element != element.ty() {
                    return Err(OUTSIDE.into());
                }
            }
            let storage_sequence =
                |item: &crate::proof::ProofStorage| crate::proof::ProofSequence {
                    capture: None,
                    file_image: false,
                    local: item.local,
                    region_offset: item.offset,
                    inline_bytes: None,
                    storage: true,
                    old: item.old,
                };
            let range = Predicate::SameBytes {
                destination: storage_sequence(destination),
                at: start.clone(),
                source: storage_sequence(source),
                offset: start.clone(),
                count: count.clone(),
            };
            windows::evaluate(&range, path, entry, old, remaining, roots)
        }
        Predicate::SameBytes { .. } => {
            windows::evaluate(predicate, path, entry, old, remaining, roots)
        }
        Predicate::ChainIndex(spec) if !old => {
            chain::retain(spec, &mut path, entry, true, remaining, roots)?;
            Ok(vec![(path, true)])
        }
        Predicate::OpaqueModel(spec) => {
            if let Some(holds) = foreign_models::evaluate(spec, &path, entry, old)? {
                return if holds {
                    Ok(vec![(path, true)])
                } else {
                    Ok(vec![(path.clone(), true), (path, false)])
                };
            }
            evaluate_predicate(
                spec.concrete.as_deref().ok_or(OUTSIDE)?,
                path,
                entry,
                old,
                remaining,
                roots,
            )
        }
        Predicate::RadixFold(spec) => fold::evaluate(spec, path, entry, old, remaining, roots),
        Predicate::FoldPrefix(spec) => {
            fold_prefix::evaluate(spec, path, entry, old, remaining, roots)
        }
        Predicate::CaptureExtent { slot, length } if !old => {
            capture::extent(path, *slot, Some(length), entry, remaining, roots)
        }
        Predicate::CaptureArgument { slot, length, .. } if !old => {
            capture::argument(path, *slot, length.as_ref(), entry, remaining, roots)
        }
        Predicate::CaptureResult {
            slot,
            length,
            divisor,
        } if !old => capture::result(
            path,
            *slot,
            length.as_ref(),
            *divisor,
            entry,
            remaining,
            roots,
        ),
        Predicate::ComputedBytes(spec) => {
            history::evaluate_computed(spec, path, entry, old, remaining, roots)
        }
        Predicate::BlockHistory(spec) => {
            history::evaluate(spec, path, entry, old, remaining, roots)
        }
        Predicate::BlockDigest(spec) => {
            history::evaluate_digest(spec, path, entry, old, remaining, roots)
        }
        Predicate::RadixFoldPair(spec) => {
            fold::evaluate_pair(spec, path, entry, old, remaining, roots)
        }
        Predicate::RadixFits(spec) => radix::evaluate(spec, path, entry, old, remaining, roots),
        Predicate::EscapedPrefix(spec) => {
            escaped_prefix::evaluate(spec, path, entry, old, remaining, roots)
        }
        Predicate::SequencePrefix(prefix)
            if matches!(prefix.rhs, crate::proof::PrefixRhs::Adjacent)
                && (path.paired.is_some()
                    || matches!(
                        prefix.projection,
                        crate::proof::PrefixProjection::LexRank { .. }
                    )) =>
        {
            adjacent::evaluate(prefix, path, entry, old, remaining, roots)
        }
        Predicate::SequencePrefix(prefix)
            if matches!(
                prefix.projection,
                crate::proof::PrefixProjection::LexRank { .. }
            ) =>
        {
            lex::bounded(prefix, path, entry, old, remaining, roots)
        }
        Predicate::SequencePrefix(prefix) => {
            prefixes::evaluate(prefix, path, entry, old, remaining, roots)
        }
        Predicate::ResultMatch {
            local,
            offset,
            arms,
            ..
        } => {
            let ordinal = match slot_value(*local, &path, entry, old)? {
                Value::Tagged { tag, .. } if *offset == 0 => Linear::constant(i128::from(tag)),
                value @ Value::OwnedStorage { .. } => value.storage_scalar(*offset)?,
                Value::Discriminant { ordinal, .. } if *offset == 0 => ordinal,
                Value::Record(fields) => fields.get(*offset).cloned().ok_or(OUTSIDE)?,
                _ => return Err(OUTSIDE.into()),
            };
            if ordinal.terms.is_empty() {
                let tag = u64::try_from(ordinal.constant).map_err(|_| OUTSIDE)?;
                let (_, arm) = arms
                    .iter()
                    .find(|(expected, _)| *expected == tag)
                    .ok_or(OUTSIDE)?;
                return evaluate_predicate(arm, path, entry, old, remaining, roots);
            }
            let mut outcomes = Vec::new();
            for (tag, arm) in arms {
                let difference = ordinal.clone().sub(Linear::constant(i128::from(*tag)))?;
                if let Some(next) = path.clone().fact(difference.clone())?
                    && let Some(next) = next.fact(difference.scale(-1)?)?
                {
                    outcomes.extend(evaluate_predicate(arm, next, entry, old, remaining, roots)?);
                }
            }
            limit(outcomes)
        }
        Predicate::Compare(op, left, right) => {
            let left = evaluate_term(left, &mut path, entry, old, remaining, roots)?;
            let right = evaluate_term(right, &mut path, entry, old, remaining, roots)?;
            compare(path, left, right, *op)
        }
        Predicate::Old(inner) => evaluate_predicate(inner, path, entry, true, remaining, roots),
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            let evaluate_right = matches!(predicate, Predicate::And(..));
            let mut outcomes = Vec::new();
            for (path, truth) in evaluate_predicate(left, path, entry, old, remaining, roots)? {
                if truth == evaluate_right {
                    outcomes.extend(evaluate_predicate(
                        right, path, entry, old, remaining, roots,
                    )?);
                } else {
                    outcomes.push((path, truth));
                }
            }
            limit(outcomes)
        }
        Predicate::EqualBool(left, right, equal) => {
            let mut outcomes = Vec::new();
            for (path, left) in evaluate_predicate(left, path, entry, old, remaining, roots)? {
                outcomes.extend(
                    evaluate_predicate(right, path, entry, old, remaining, roots)?
                        .into_iter()
                        .map(|(path, right)| (path, (left == right) == *equal)),
                );
            }
            limit(outcomes)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            let mut outcomes = Vec::new();
            for (path, truth) in evaluate_predicate(condition, path, entry, old, remaining, roots)?
            {
                let branch = if truth {
                    then_predicate
                } else {
                    else_predicate
                };
                outcomes.extend(evaluate_predicate(
                    branch, path, entry, old, remaining, roots,
                )?);
            }
            limit(outcomes)
        }
        _ => Err(OUTSIDE.into()),
    }
}

fn slot_value(slot: usize, path: &Path, entry: &[Value], old: bool) -> Check<Value> {
    if old {
        entry.get(slot).cloned().ok_or_else(|| OUTSIDE.into())
    } else if let Some(value) = path.proof_binders.get(&slot) {
        Ok(Value::Scalar(value.clone()))
    } else {
        path.value(slot)
    }
}

fn evaluate_term(
    term: &Term,
    path: &mut Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    tick(remaining)?;
    match term {
        Term::CaptureLength(slot) if !old => {
            Ok(path.captures.get(slot).ok_or(OUTSIDE)?.length.clone())
        }
        Term::CaptureQuotient { slot, divisor } if !old => {
            let (width, quotient) = path
                .captures
                .get(slot)
                .and_then(|cap| cap.quotient.as_ref())
                .ok_or(OUTSIDE)?;
            if width != divisor {
                return Err(OUTSIDE.into());
            }
            Ok(quotient.clone())
        }
        Term::FileExtent(slot) => stable_file::extent(path, *slot),
        Term::Constant(value) => Ok(Linear::constant(*value)),
        Term::CallCount => path
            .counted_calls
            .as_ref()
            .map(|count| {
                if old {
                    Linear::constant(0)
                } else {
                    count.clone()
                }
            })
            .ok_or_else(|| OUTSIDE.into()),
        Term::Local(slot) => slot_value(*slot, path, entry, old)?.scalar(),
        Term::Field { local, offset, ty } if bounds(*ty).is_some() => {
            records::field(&slot_value(*local, path, entry, old)?, *offset, path, old)
        }
        Term::Length(slot) => slot_value(*slot, path, entry, old)?.extent(),
        Term::LexRank { view, index } => {
            lex::observe(*view, index, path, entry, old, remaining, roots)
        }
        Term::StorageCapacity(slot) => Ok(slot_value(*slot, path, entry, old)?.storage()?.capacity),
        Term::Index { local, index, ty } => {
            let value = slot_value(*local, path, entry, old)?;
            let slice = match value {
                Value::Storage(owner) if matches!(owner.element, Ty::Unsigned(16 | 32 | 64)) => {
                    owner.view()
                }
                other => other.slice()?,
            };
            let index = evaluate_term(index, path, entry, old, remaining, roots)?;
            path.read(slice, index, *ty, old, roots)
        }
        Term::EntryIndex {
            local,
            index,
            storage: None,
            projection: crate::proof::PrefixProjection::Integer(ty),
        } if path.word_frame.is_some() => {
            let slice = slot_value(*local, path, entry, true)?.slice()?;
            let index = evaluate_term(index, path, entry, false, remaining, roots)?;
            path.read(slice, index, *ty, true, roots)
        }
        Term::EntryIndex {
            local,
            storage: None,
            index,
            projection: crate::proof::PrefixProjection::Record { record, offset, ty },
        } => {
            let slice = slot_value(*local, path, entry, true)?.slice()?;
            if slice.element != *record {
                return Err(OUTSIDE.into());
            }
            let index = evaluate_term(index, path, entry, false, remaining, roots)?;
            path.read_record_field(
                &slice,
                index,
                *offset,
                *ty,
                path.source_frames || record_writes::native_view(&slice),
                roots,
            )
        }
        Term::RecordIndex {
            local,
            storage_offset,
            index,
            record,
            offset,
            ty,
        } => {
            let value = slot_value(*local, path, entry, old)?;
            let slice = if storage_offset.is_some() {
                value.storage_view(*storage_offset)?
            } else {
                if *local >= entry.len() && !matches!(value, Value::Storage(_)) {
                    return Err(OUTSIDE.into());
                }
                value.slice()?
            };
            if slice.element != *record {
                return Err(OUTSIDE.into());
            }
            let index = evaluate_term(index, path, entry, old, remaining, roots)?;
            path.read_record_field(
                &slice,
                index,
                *offset,
                *ty,
                old && (path.source_frames || record_writes::native_view(&slice)),
                roots,
            )
        }
        Term::Old(term) => evaluate_term(term, path, entry, true, remaining, roots),
        Term::Add(left, right) => evaluate_term(left, path, entry, old, remaining, roots)?
            .add(evaluate_term(right, path, entry, old, remaining, roots)?),
        Term::Subtract(left, right) => evaluate_term(left, path, entry, old, remaining, roots)?
            .sub(evaluate_term(right, path, entry, old, remaining, roots)?),
        Term::Multiply(left, right) => {
            let left = evaluate_term(left, path, entry, old, remaining, roots)?;
            let right = evaluate_term(right, path, entry, old, remaining, roots)?;
            product(left, right)
        }
        _ => Err(OUTSIDE.into()),
    }
}

fn comparison(op: Binary) -> Option<Comparison> {
    Some(match op {
        Binary::Equal => Comparison::Equal,
        Binary::NotEqual => Comparison::NotEqual,
        Binary::Less => Comparison::Less,
        Binary::LessEqual => Comparison::LessEqual,
        Binary::Greater => Comparison::Greater,
        Binary::GreaterEqual => Comparison::GreaterEqual,
        _ => return None,
    })
}

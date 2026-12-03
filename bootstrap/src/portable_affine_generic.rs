// Copyright Bret Taylor

//! Project bounded scalar source into the affine planner before specialization.

use std::collections::{BTreeMap, BTreeSet};

use truss::digest::{Digest, sha256};

use super::{
    Check, Judgment, Key, NominalResult, RecordField, bounds, compact_if_needed,
    reconstruct_with_entry_fields, reconstruct_with_entry_ranges, subject_for_judgments,
};
use crate::{
    elaborate::{builtin, integer_type, is_integer_literal},
    ir::{self, Binary, Element, ExprKind, Stmt, Ty},
    proof::{
        Comparison, FunctionProof, LoopProof, Predicate, PrefixProjection, PrefixRhs, PrefixSpec,
        Term,
    },
    proof_budget,
    syntax::{self, Expr, GenericDomain, Op, Statement, Type},
};

#[path = "portable_affine_generic_calls.rs"]
mod calls;
pub(super) use calls::Call;
pub(crate) use calls::reject_cycles;

#[path = "portable_affine_generic_heap.rs"]
mod heap;
#[path = "portable_affine_generic_shapes.rs"]
mod shapes;

const OUTSIDE: &str = "operation is outside the portable bounded scalar fragment";
const WIDE: ProjectionType = ProjectionType::Concrete(Ty::Unsigned(64));
const BOOL: ProjectionType = ProjectionType::Concrete(Ty::Bool);
const UNIT: ProjectionType = ProjectionType::Concrete(Ty::Unit);

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProjectionType {
    Formal(u8, GenericDomain),
    Concrete(Ty),
    RecordView { slot: u8, width: u8, mutable: bool },
    PlainView { payload: Option<u8>, mutable: bool },
    IndexOption,
    OpaqueCopy(u8),
    OpaqueOption(u8),
    RecordOption(u8),
    RecordResult(u8),
}

impl ProjectionType {
    fn equatable(self) -> bool {
        matches!(self, Self::Formal(_, GenericDomain::Equatable))
    }

    fn opaque(self) -> bool {
        matches!(self, Self::OpaqueCopy(_))
    }

    fn view(self) -> bool {
        matches!(self, Self::RecordView { .. } | Self::PlainView { .. })
    }

    fn mutable_view(self) -> bool {
        matches!(
            self,
            Self::RecordView { mutable: true, .. } | Self::PlainView { mutable: true, .. }
        )
    }

    fn opaque_binder(self) -> Option<u8> {
        match self {
            Self::OpaqueCopy(ordinal) | Self::OpaqueOption(ordinal) => Some(ordinal),
            _ => None,
        }
    }

    fn option(self) -> bool {
        matches!(
            self,
            Self::IndexOption | Self::OpaqueOption(_) | Self::RecordOption(_)
        )
    }
    // These types carry mathematical values through the affine planner. The
    // formal entry intervals are independent of these carrier widths.
    fn carrier(self) -> Ty {
        match self {
            Self::Formal(_, GenericDomain::Integer | GenericDomain::Equatable) => Ty::Signed(64),
            Self::Formal(_, GenericDomain::UnsignedInteger) => Ty::Unsigned(64),
            Self::Concrete(ty) => ty,
            Self::RecordView {
                slot,
                width,
                mutable,
            } => Ty::Slice {
                element: Element::Record {
                    id: usize::MAX - usize::from(slot) - 1,
                    words: width,
                },
                mutable,
            },
            // An opaque payload view exposes length and supports checked
            // copy calls. Cell reads require the concrete word role.
            Self::PlainView { mutable, .. } => Ty::Slice {
                element: Element::Unsigned(64),
                mutable,
            },
            Self::RecordResult(width) => Ty::Aggregate {
                id: usize::MAX,
                words: width,
            },
            Self::RecordOption(width) => Ty::Aggregate {
                id: usize::MAX,
                words: width + 1,
            },
            Self::OpaqueCopy(_) => Ty::Unsigned(64),
            Self::IndexOption | Self::OpaqueOption(_) => Ty::Aggregate {
                id: usize::MAX,
                words: 2,
            },
        }
    }

    fn entry_range(self) -> Option<(i128, i128)> {
        match self {
            Self::Formal(_, GenericDomain::Integer | GenericDomain::Equatable) => {
                Some((i128::from(i64::MIN), i128::from(u64::MAX)))
            }
            Self::Formal(_, GenericDomain::UnsignedInteger) => Some((0, i128::from(u64::MAX))),
            // Each input or independently observed copy has an arbitrary
            // token. These tokens support only the checked copy relation.
            Self::OpaqueCopy(_) => Some((0, i128::from(u64::MAX))),
            _ => None,
        }
    }

    fn literal(self, value: i128) -> Check<ir::Expr> {
        let common_max = match self {
            Self::Formal(_, GenericDomain::Integer) => Some(i128::from(i8::MAX)),
            Self::Formal(_, GenericDomain::UnsignedInteger) => Some(i128::from(u8::MAX)),
            Self::Formal(_, GenericDomain::Equatable) => return Err(OUTSIDE.into()),
            Self::Concrete(_) => None,
            _ => return Err(OUTSIDE.into()),
        };
        if common_max.is_some_and(|maximum| !(0..=maximum).contains(&value)) {
            return Err("literal is outside the common range of its integer domain".into());
        }
        let ty = self.carrier();
        let raw = ty.encode_integer(value).ok_or(OUTSIDE)?;
        Ok(ir::Expr::new(ty, ExprKind::Number(raw)))
    }

    fn descriptor(self) -> [u8; 2] {
        match self {
            Self::Concrete(Ty::Bool) => [0, 0],
            Self::Concrete(Ty::Unsigned(bits)) => [1, bits],
            Self::Concrete(Ty::Signed(bits)) => [2, bits],
            Self::Formal(ordinal, _) => [3, ordinal],
            Self::Concrete(Ty::Unit) => [4, 0],
            Self::RecordView { slot, mutable, .. } => [if mutable { 9 } else { 5 }, slot],
            Self::IndexOption => [6, 0],
            Self::PlainView { payload, mutable } => {
                [if mutable { 14 } else { 13 }, payload.map_or(0, |n| n + 1)]
            }
            Self::OpaqueCopy(ordinal) => [11, ordinal],
            Self::OpaqueOption(ordinal) => [12, ordinal],
            Self::RecordOption(width) => [8, width],
            Self::RecordResult(width) => [10, width],
            Self::Concrete(_) => unreachable!("only supported types enter the projection"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeArgument {
    Observed(ProjectionType),
    Phantom(u8),
}

type Binders<'a> = BTreeMap<&'a str, TypeArgument>;
type Scope<'a> = BTreeMap<&'a str, (usize, ProjectionType)>;

fn scalar(ty: &Type, binders: &Binders<'_>) -> Check<ProjectionType> {
    Ok(match ty {
        Type::Unit => UNIT,
        Type::Bool => BOOL,
        Type::UInt8 => ProjectionType::Concrete(Ty::Unsigned(8)),
        Type::UInt16 => ProjectionType::Concrete(Ty::Unsigned(16)),
        Type::UnsignedWord => WIDE,
        Type::Named(name) => match binders.get(name.as_str()) {
            Some(TypeArgument::Observed(ty)) => *ty,
            Some(TypeArgument::Phantom(ordinal)) => ProjectionType::OpaqueCopy(*ordinal),
            None => integer_type(name)
                .map(ProjectionType::Concrete)
                .ok_or(OUTSIDE)?,
        },
        _ => return Err(OUTSIDE.into()),
    })
}

fn binders(function: &syntax::Function, permit_phantom: bool) -> Check<Binders<'_>> {
    if !(1..=8).contains(&function.type_parameters.len())
        || function.type_parameters.len() != function.type_parameter_domains.len()
    {
        return Err(OUTSIDE.into());
    }
    let mut binders = BTreeMap::new();
    for (ordinal, (name, domain)) in function
        .type_parameters
        .iter()
        .zip(&function.type_parameter_domains)
        .enumerate()
    {
        if domain.is_none() && !permit_phantom {
            return Err(OUTSIDE.into());
        }
        let formal = domain.map_or(TypeArgument::Phantom(ordinal as u8), |domain| {
            TypeArgument::Observed(ProjectionType::Formal(ordinal as u8, domain))
        });
        if builtin(name)
            || matches!(
                name.as_str(),
                "Bool" | "Natural" | "Slice" | "Option" | "Result" | "spawn" | "join"
            )
            || binders.insert(name.as_str(), formal).is_some()
        {
            return Err(OUTSIDE.into());
        }
    }
    Ok(binders)
}

fn scope<'a>(params: &'a [syntax::Parameter], types: &[ProjectionType]) -> Check<Scope<'a>> {
    let mut scope = Scope::new();
    for (slot, (parameter, &ty)) in params.iter().zip(types).enumerate() {
        if scope.insert(parameter.name.as_str(), (slot, ty)).is_some() {
            return Err(OUTSIDE.into());
        }
    }
    Ok(scope)
}

pub(crate) fn provider_subject<'a>(
    definition: Digest,
    program: &ir::Program,
    interface: &'a syntax::Function,
    provider: &'a syntax::Function,
    records: &'a [syntax::Record],
    interface_functions: &'a [syntax::Function],
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    project_subject(
        definition,
        program,
        interface,
        provider,
        records,
        interface_functions,
        &[],
        &[],
        &BTreeMap::new(),
        false,
    )
}

pub(crate) fn has_nominal_slice(function: &syntax::Function) -> bool {
    function.params.iter().any(|param| {
        let (Type::Ref(outer) | Type::MutableRef(outer)) = &param.ty else {
            return false;
        };
        let Type::Slice(element) = outer.as_ref() else {
            return false;
        };
        matches!(element.as_ref(), Type::Named(name) if function.type_parameters.contains(name))
    })
}

pub(crate) fn readonly_word_slice(function: &syntax::Function) -> bool {
    let mut slices = function.params.iter().filter(|param| {
        matches!(&param.ty, Type::Ref(outer)
            if matches!(outer.as_ref(), Type::Slice(element)
                if scalar(element, &Binders::new()) == Ok(WIDE)))
    });
    let Some(view) = slices.next() else {
        return false;
    };
    slices.next().is_none()
        && function.type_parameters.is_empty()
        && function
            .params
            .iter()
            .all(|param| param.name == view.name || scalar(&param.ty, &Binders::new()) == Ok(WIDE))
        && matches!(scalar(&function.result, &Binders::new()), Ok(WIDE | UNIT))
        && function.effects.as_slice() == [syntax::Effect::Read(view.name.clone())]
        && function.terminates
        && function.ensures.is_some()
        && function.borrowed_result.is_none()
        && function.imports.is_empty()
        && !function.deterministic_bytes
}

// A concrete checked summary may operate on a generic caller's exact nominal
// outline without introducing a layout dependency into that caller.
pub(crate) fn writable_record_prefix_summary(
    function: &syntax::Function,
    records: &[syntax::Record],
) -> bool {
    let mut views = function.params.iter().filter(|param| {
        matches!(shapes::parameter(&param.ty, &Binders::new(), records, 0),
            Ok((ProjectionType::RecordView { mutable: true, .. }, Some(ref shape)))
                if shape.ranges().is_ok_and(|fields| fields.iter().all(|field|
                    field.is_some_and(|field| field.ty == Ty::Unsigned(64)))))
    });
    let Some(view) = views.next() else {
        return false;
    };
    views.next().is_none()
        && function.type_parameters.is_empty()
        && function
            .params
            .iter()
            .all(|param| param.name == view.name || scalar(&param.ty, &Binders::new()) == Ok(WIDE))
        && function.result == Type::Unit
        && function.effects.as_slice()
            == [
                syntax::Effect::Read(view.name.clone()),
                syntax::Effect::Write(view.name.clone()),
            ]
        && function.terminates
        && function.ensures.is_some()
        && function.borrowed_result.is_none()
        && function.imports.is_empty()
        && !function.deterministic_bytes
}

pub(crate) fn pure_word_record(function: &syntax::Function, records: &[syntax::Record]) -> bool {
    function.type_parameters.is_empty()
        && function
            .params
            .iter()
            .all(|param| scalar(&param.ty, &Binders::new()) == Ok(WIDE))
        && matches!(
            shapes::result(&function.result, &Binders::new(), records, true),
            Ok((ProjectionType::RecordResult(_), Some(_)))
        )
        && function.effects.is_empty()
        && function.terminates
        && function.ensures.is_some()
        && function.borrowed_result.is_none()
        && function.imports.is_empty()
        && !function.deterministic_bytes
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn provider_slice_subject<'a>(
    definition: Digest,
    program: &ir::Program,
    interface: &syntax::Function,
    provider: &'a syntax::Function,
    records: &'a [syntax::Record],
    helpers: &'a [syntax::Function],
    models: &'a [syntax::ModelExpression],
    concrete: &'a BTreeMap<usize, usize>,
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    project_subject(
        definition,
        program,
        interface,
        provider,
        records,
        helpers,
        models,
        &[],
        concrete,
        true,
    )
}

pub(crate) fn private_slice_subject<'a>(
    definition: Digest,
    program: &ir::Program,
    declaration: &'a syntax::Function,
    records: &'a [syntax::Record],
    helpers: &'a [syntax::Function],
    models: &'a [syntax::ModelExpression],
    concrete: &'a BTreeMap<usize, usize>,
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    if !matches!(
        declaration.result,
        Type::Unit | Type::UnsignedWord | Type::Named(_)
    ) {
        return Err(OUTSIDE.into());
    }
    let mut interface = declaration.clone();
    interface.body = None;
    let mut provider = declaration.clone();
    provider.effects.clear();
    provider.requires.clear();
    provider.ensures = None;
    project_subject(
        definition,
        program,
        &interface,
        &provider,
        records,
        helpers,
        models,
        &[],
        concrete,
        true,
    )
}

/// Reconstruct a bounded scalar or record-slice helper with independently admitted pure
/// generic imports. Its numeric and prefix obligations are ordinary affine leaves.
pub(crate) fn private_bounded_subject<'a>(
    definition: Digest,
    program: &ir::Program,
    declaration: &'a syntax::Function,
    records: &'a [syntax::Record],
    declarations: &'a [syntax::Function],
    equalities: &'a [ImportedEquality<'a>],
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    let result = scalar(&declaration.result, &Binders::new())?;
    if declaration
        .type_parameter_domains
        .iter()
        .all(Option::is_none)
        || declaration.imports.len() > 1
        || !declaration.terminates
        || !matches!(result, WIDE | UNIT)
        || !declaration
            .params
            .iter()
            .any(|param| shapes::record_view(&param.ty).is_some())
            && (result != WIDE
                || !declaration.effects.is_empty()
                || !declaration.imports.is_empty())
        || declaration.effects.iter().any(|effect| match effect {
            syntax::Effect::Read(_) => false,
            syntax::Effect::Write(_) => result != UNIT,
            _ => true,
        })
    {
        return Err(OUTSIDE.into());
    }
    let mut interface = declaration.clone();
    interface.body = None;
    interface.imports.clear();
    let mut body = declaration.clone();
    body.effects.clear();
    body.requires.clear();
    body.ensures = None;
    body.imports.clear();
    project_subject(
        definition,
        program,
        &interface,
        &body,
        records,
        declarations,
        &[],
        equalities,
        &BTreeMap::new(),
        false,
    )
}

pub(crate) struct ImportedEquality<'a> {
    pub alias: &'a str,
    pub operation: &'a str,
    pub domain: GenericDomain,
}

impl<'a> ImportedEquality<'a> {
    pub(crate) fn from_declaration(
        alias: &'a str,
        declaration: &'a syntax::Function,
    ) -> Option<Self> {
        let ([binder], [Some(domain)], [left, right]) = (
            declaration.type_parameters.as_slice(),
            declaration.type_parameter_domains.as_slice(),
            declaration.params.as_slice(),
        ) else {
            return None;
        };
        if !matches!(
            domain,
            GenericDomain::Integer | GenericDomain::UnsignedInteger
        ) || left.name == right.name
            || left.name == "result"
            || right.name == "result"
            || left.ty != Type::Named(binder.clone())
            || right.ty != left.ty
            || declaration.result != Type::Bool
            || declaration.body.is_some()
            || !declaration.terminates
            || declaration.deterministic_bytes
            || !declaration.imports.is_empty()
            || !declaration.effects.is_empty()
            || !declaration.requires.is_empty()
            || declaration.borrowed_result.is_some()
        {
            return None;
        }
        let Expr::If {
            condition,
            then_block,
            else_block: Some(otherwise),
        } = declaration.ensures.as_ref()?
        else {
            return None;
        };
        if !matches!(condition.as_ref(), Expr::Name(name) if name == "result") {
            return None;
        }
        let proves = |block: &syntax::Block, op| {
            let Some(Expr::Binary(actual, a, b, _)) = block.tail.as_deref() else {
                return false;
            };
            let (Expr::Name(a), Expr::Name(b)) = (a.as_ref(), b.as_ref()) else {
                return false;
            };
            block.statements.is_empty()
                && actual == &op
                && (a == &left.name && b == &right.name || a == &right.name && b == &left.name)
        };
        (proves(then_block, Op::Equal) && proves(otherwise, Op::NotEqual)).then_some(Self {
            alias,
            operation: &declaration.name,
            domain: *domain,
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn project_subject<'a>(
    definition: Digest,
    program: &ir::Program,
    interface: &syntax::Function,
    provider: &'a syntax::Function,
    records: &'a [syntax::Record],
    interface_functions: &'a [syntax::Function],
    models: &'a [syntax::ModelExpression],
    equalities: &'a [ImportedEquality<'a>],
    concrete: &'a BTreeMap<usize, usize>,
    has_plain: bool,
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    let has_records = interface.params.iter().any(|param| {
        shapes::record_view(&param.ty).is_some_and(|(name, _, _)| {
            matches!(name, Type::Named(name) if records.iter().any(|record| record.name == *name))
        })
    });
    if interface.name != provider.name
        || interface.type_parameter_domains != provider.type_parameter_domains
        || interface.body.is_some()
        || provider.ensures.is_some()
        || !provider.requires.is_empty()
        || [interface, provider].iter().any(|function| {
            function.borrowed_result.is_some()
                || !function.imports.is_empty()
                || function.deterministic_bytes
        })
    {
        return Err(OUTSIDE.into());
    }
    if has_plain
        && (has_records
            || interface.type_parameter_domains.iter().any(Option::is_some)
            || !interface.terminates)
    {
        return Err(OUTSIDE.into());
    }
    let interface_binders = binders(interface, has_records || has_plain)?;
    let provider_binders = binders(provider, has_records || has_plain)?;
    let declared = interface
        .params
        .iter()
        .enumerate()
        .map(|(slot, param)| {
            shapes::projected_parameter(&param.ty, &interface_binders, records, slot, has_plain)
        })
        .collect::<Check<Vec<_>>>()?;
    let implemented = provider
        .params
        .iter()
        .enumerate()
        .map(|(slot, param)| {
            shapes::projected_parameter(&param.ty, &provider_binders, records, slot, has_plain)
        })
        .collect::<Check<Vec<_>>>()?;
    let (result, result_record) = shapes::result(
        &interface.result,
        &interface_binders,
        records,
        has_records || has_plain,
    )?;
    let implemented_result = shapes::result(
        &provider.result,
        &provider_binders,
        records,
        has_records || has_plain,
    )?;
    if has_plain && !matches!(result, UNIT | BOOL | WIDE | ProjectionType::RecordResult(_)) {
        return Err(OUTSIDE.into());
    }
    if declared != implemented
        || declared.iter().any(|(ty, _)| *ty == UNIT)
        || implemented_result != (result, result_record.clone())
        || !provider.effects.is_empty()
    {
        return Err(OUTSIDE.into());
    }
    let parameters: Vec<_> = declared.iter().map(|(ty, _)| *ty).collect();
    if has_plain
        && !parameters.iter().any(|ty| {
            matches!(
                ty,
                ProjectionType::PlainView {
                    payload: Some(_),
                    ..
                }
            )
        })
    {
        return Err(OUTSIDE.into());
    }
    let copyable: BTreeSet<_> = declared
        .iter()
        .filter_map(|(_, shape)| shape.as_ref())
        .flat_map(shapes::RecordShape::copyable_formals)
        .collect();
    if parameters
        .iter()
        .copied()
        .chain([result])
        .filter_map(ProjectionType::opaque_binder)
        .any(|ordinal| !copyable.contains(&ordinal))
    {
        return Err(OUTSIDE.into());
    }
    let views: BTreeMap<_, _> = declared
        .into_iter()
        .enumerate()
        .filter_map(|(slot, (_, view))| view.map(|view| (slot, view)))
        .collect();
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for effect in &interface.effects {
        let (name, declared) = match effect {
            syntax::Effect::Read(name) => (name, &mut reads),
            syntax::Effect::Write(name) => (name, &mut writes),
            _ => return Err(OUTSIDE.into()),
        };
        let slot = interface
            .params
            .iter()
            .position(|param| param.name == *name)
            .ok_or(OUTSIDE)?;
        if !parameters[slot].view() || declared.contains(&slot) {
            return Err(OUTSIDE.into());
        }
        declared.push(slot);
    }
    if writes.iter().any(|&slot| !parameters[slot].mutable_view()) {
        return Err(OUTSIDE.into());
    }
    if parameters
        .iter()
        .enumerate()
        .any(|(slot, ty)| ty.view() && !reads.contains(&slot))
    {
        return Err(OUTSIDE.into());
    }
    let mut projector = Projector {
        binders: provider_binders,
        result,
        result_record,
        locals: parameters.iter().map(|ty| ty.carrier()).collect(),
        views,
        has_plain,
        equalities,
        mutable: Vec::new(),
        in_loop: false,
        records,
        interface_functions,
        models,
        concrete,
        calls: Vec::new(),
        first_call: program.functions.len(),
        writes,
        postcondition: false,
    };
    let body = provider.body.as_ref().ok_or(OUTSIDE)?;
    proof_budget::source_block_depth(body)?;
    let (body, _) = projector.block(body, scope(&provider.params, &parameters)?, Some(result))?;

    let proof = projector.contract(interface, &parameters)?;
    let function = ir::Function {
        name: interface.name.clone(),
        representation_scope: None,
        provider_specialization: None,
        parameters: parameters.len(),
        locals: projector.locals,
        mutable_locals: projector.mutable.clone(),
        host_io: false,
        reads,
        has_proof: true,
        proof,
        calls: (projector.first_call..projector.first_call + projector.calls.len()).collect(),
        result: result.carrier(),
        borrowed_result: None,
        body,
    };
    let entry_ranges: Vec<_> = parameters.iter().map(|ty| ty.entry_range()).collect();
    let roots = if has_records || has_plain {
        let entries = projector
            .views
            .iter()
            .map(|(&slot, record)| Ok((slot, record.ranges()?)))
            .collect::<Check<_>>()?;
        let fields: Option<Vec<Ty>> = projector
            .result_record
            .as_ref()
            .map(|shape| {
                shape
                    .ranges()?
                    .into_iter()
                    .map(|field| Ok(field.ok_or(OUTSIDE)?.ty))
                    .collect::<Check<_>>()
            })
            .transpose()?;
        let variants = if matches!(result, ProjectionType::RecordOption(_)) {
            let fields = fields
                .as_ref()
                .ok_or(OUTSIDE)?
                .iter()
                .enumerate()
                .map(|(slot, &ty)| (slot + 1, ty))
                .collect();
            Some(vec![Vec::new(), fields])
        } else if result == ProjectionType::IndexOption
            || matches!(result, ProjectionType::OpaqueOption(_))
        {
            Some(vec![Vec::new(), vec![(1, WIDE.carrier())]])
        } else {
            None
        };
        let layout = if let Some(variants) = variants.as_deref() {
            Some(NominalResult::Tagged(variants))
        } else {
            fields.as_deref().map(|fields| NominalResult::Record {
                ty: ProjectionType::RecordResult(fields.len() as u8).carrier(),
                fields,
            })
        };
        reconstruct_with_entry_fields(
            program,
            &function,
            &entry_ranges,
            &entries,
            &projector.calls,
            layout,
        )?
    } else {
        reconstruct_with_entry_ranges(program, &function, &entry_ranges)?
    };

    let mut seal = if has_plain {
        b"truss-package-generic-slice-loop-v1\0".to_vec()
    } else if has_records {
        b"truss-package-bounded-record-v1\0".to_vec()
    } else {
        b"truss-package-bounded-scalar-v1\0".to_vec()
    };
    seal.extend_from_slice(definition.as_bytes());
    seal.extend_from_slice(&(interface_binders.len() as u32).to_le_bytes());
    for domain in &interface.type_parameter_domains {
        seal.push(match domain {
            Some(GenericDomain::Integer) => 1,
            Some(GenericDomain::UnsignedInteger) => 2,
            Some(GenericDomain::Equatable) => 3,
            None if has_records || has_plain => 0,
            None => return Err(OUTSIDE.into()),
        });
    }
    seal.extend_from_slice(
        &u32::try_from(parameters.len())
            .map_err(|_| OUTSIDE)?
            .to_le_bytes(),
    );
    for ty in parameters.into_iter().chain([result]) {
        seal.extend_from_slice(&ty.descriptor());
        if let ProjectionType::RecordView { slot, .. } = ty {
            projector
                .views
                .get(&usize::from(slot))
                .ok_or(OUTSIDE)?
                .seal(&mut seal);
        }
    }
    if matches!(
        result,
        ProjectionType::RecordResult(_) | ProjectionType::RecordOption(_)
    ) && let Some(record) = &projector.result_record
    {
        record.seal(&mut seal);
    }
    let roots = compact_if_needed(roots);
    let subject = subject_for_judgments(sha256(&seal), &function.name, &roots)?;
    Ok((
        subject,
        roots,
        projector.calls.iter().map(|call| call.ordinal).collect(),
    ))
}

struct Projector<'a> {
    binders: Binders<'a>,
    result: ProjectionType,
    result_record: Option<shapes::RecordShape>,
    locals: Vec<Ty>,
    views: BTreeMap<usize, shapes::RecordShape>,
    has_plain: bool,
    equalities: &'a [ImportedEquality<'a>],
    mutable: Vec<usize>,
    in_loop: bool,
    records: &'a [syntax::Record],
    interface_functions: &'a [syntax::Function],
    models: &'a [syntax::ModelExpression],
    concrete: &'a BTreeMap<usize, usize>,
    calls: Vec<Call>,
    first_call: usize,
    writes: Vec<usize>,
    postcondition: bool,
}

type Value = (ir::Expr, Option<ProjectionType>);

fn require(found: Option<ProjectionType>, expected: Option<ProjectionType>) -> Check<()> {
    if let (Some(found), Some(expected)) = (found, expected)
        && found != expected
    {
        return Err(OUTSIDE.into());
    }
    Ok(())
}

impl<'a> Projector<'a> {
    fn has_views(&self) -> bool {
        !self.views.is_empty() || self.has_plain
    }

    fn contract(
        &mut self,
        interface: &syntax::Function,
        parameters: &[ProjectionType],
    ) -> Check<FunctionProof> {
        let result = self.result;
        let mut proof = FunctionProof {
            no_trap: true,
            terminates: interface.terminates,
            writes: self.writes.clone(),
            ..Default::default()
        };
        let mut spec = scope(&interface.params, parameters)?;
        for requirement in &interface.requires {
            proof_budget::source_depth(requirement)?;
            proof
                .requires
                .push(self.predicate(requirement, &spec, &BTreeMap::new())?);
        }
        if let Some(ensures) = &interface.ensures {
            proof_budget::source_depth(ensures)?;
            let slot = self.locals.len();
            // Unit has no proof value. The planner still needs a destination
            // for the return instruction when evaluating a Boolean guarantee.
            self.locals.push(if result == UNIT {
                Ty::Bool
            } else {
                result.carrier()
            });
            if spec.insert("result", (slot, result)).is_some() {
                return Err(OUTSIDE.into());
            }
            self.postcondition = true;
            proof.ensures = Some((slot, self.predicate(ensures, &spec, &BTreeMap::new())?));
            self.postcondition = false;
        }
        Ok(proof)
    }

    fn field<'b>(
        &self,
        source: &'b Expr,
        scope: &Scope<'_>,
    ) -> Check<(usize, Ty, &'b Expr, usize, ProjectionType)> {
        let Expr::Field(indexed, field) = source else {
            return Err(OUTSIDE.into());
        };
        let Expr::Index(base, index) = indexed.as_ref() else {
            return Err(OUTSIDE.into());
        };
        let Expr::Name(name) = base.as_ref() else {
            return Err(OUTSIDE.into());
        };
        let &(slot, view @ ProjectionType::RecordView { .. }) =
            scope.get(name.as_str()).ok_or(OUTSIDE)?
        else {
            return Err(OUTSIDE.into());
        };
        let (offset, field) = self.views.get(&slot).ok_or(OUTSIDE)?.field(field)?;
        let Ty::Slice { element, .. } = view.carrier() else {
            return Err(OUTSIDE.into());
        };
        Ok((slot, element.ty(), index, offset, field))
    }

    fn block(
        &mut self,
        source: &'a syntax::Block,
        mut scope: Scope<'a>,
        expected: Option<ProjectionType>,
    ) -> Check<(ir::Block, Option<ProjectionType>)> {
        let mut statements = Vec::new();
        let mut falls_through = true;
        for statement in &source.statements {
            if !falls_through {
                return Err(OUTSIDE.into());
            }
            let statement = match statement {
                Statement::Return(value, _) => {
                    let (value, ty) = self.expression(value, &scope, Some(self.result))?;
                    ty.ok_or(OUTSIDE)?;
                    falls_through = false;
                    Stmt::Return(value)
                }
                Statement::ReturnUnit(_) if self.result == UNIT => {
                    falls_through = false;
                    Stmt::Return(ir::Expr::new(Ty::Unit, ExprKind::Unit))
                }
                Statement::Expr(value) => {
                    let (value, ty) = self.expression(value, &scope, None)?;
                    falls_through = ty.is_some();
                    Stmt::Eval(value)
                }
                Statement::Let { name, ty, value } | Statement::LetMutable { name, ty, value } => {
                    let mutable = matches!(statement, Statement::LetMutable { .. });
                    if mutable && !self.has_views() {
                        return Err(OUTSIDE.into());
                    }
                    let hint = ty
                        .as_ref()
                        .map(|ty| scalar(ty, &self.binders))
                        .transpose()?;
                    let (value, ty) = self.expression(value, &scope, hint)?;
                    let ty = ty
                        .filter(|&ty| ty != UNIT && !matches!(ty, ProjectionType::PlainView { .. }))
                        .ok_or(OUTSIDE)?;
                    let slot = self.locals.len();
                    self.locals.push(ty.carrier());
                    if scope.insert(name, (slot, ty)).is_some() {
                        return Err(OUTSIDE.into());
                    }
                    if mutable {
                        if ty != WIDE {
                            return Err(OUTSIDE.into());
                        }
                        self.mutable.push(slot);
                    }
                    Stmt::Set(slot, value)
                }
                Statement::Assign {
                    target: Expr::Index(base, index),
                    value,
                } if !self.writes.is_empty() => self.store(base, index, value, &scope)?,
                Statement::Assign {
                    target: Expr::Name(name),
                    value,
                } if self.has_views() => {
                    let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                    if !self.mutable.contains(&slot) {
                        return Err(OUTSIDE.into());
                    }
                    let (value, actual) = self.expression(value, &scope, Some(ty))?;
                    actual.ok_or(OUTSIDE)?;
                    Stmt::Set(slot, value)
                }
                Statement::While {
                    condition,
                    invariants,
                    decreases,
                    body,
                    ..
                } if self.has_views() => {
                    let (condition, kind) = self.expression(condition, &scope, Some(BOOL))?;
                    kind.ok_or(OUTSIDE)?;
                    if self.in_loop || invariants.is_empty() || decreases.is_none() {
                        return Err(OUTSIDE.into());
                    }
                    self.postcondition = self.has_plain;
                    let invariants = invariants
                        .iter()
                        .map(|part| self.predicate(part, &scope, &BTreeMap::new()))
                        .collect::<Check<_>>()?;
                    self.postcondition = false;
                    let decreases = decreases
                        .as_ref()
                        .map(|rank| self.term(rank, &scope, &BTreeMap::new()))
                        .transpose()?;
                    self.in_loop = true;
                    let (body, _) = self.block(body, scope.clone(), Some(UNIT))?;
                    self.in_loop = false;
                    Stmt::While {
                        condition,
                        body,
                        proof: LoopProof {
                            invariants,
                            decreases,
                            locations: None,
                        },
                    }
                }
                Statement::Assert(clause) => {
                    self.postcondition = self.has_plain;
                    let assertion = self.predicate(clause, &scope, &BTreeMap::new());
                    self.postcondition = false;
                    Stmt::Assert(assertion?)
                }
                _ => return Err(OUTSIDE.into()),
            };
            statements.push(statement);
        }
        let (tail, ty) = match (&source.tail, falls_through) {
            (Some(tail), true) => {
                let (tail, ty) = self.expression(tail, &scope, expected)?;
                (Some(Box::new(tail)), ty)
            }
            (None, falls_through) => (None, falls_through.then_some(UNIT)),
            (Some(_), false) => return Err(OUTSIDE.into()),
        };
        require(ty, expected)?;
        Ok((ir::Block { statements, tail }, ty))
    }

    fn expression(
        &mut self,
        source: &'a Expr,
        scope: &Scope<'a>,
        expected: Option<ProjectionType>,
    ) -> Check<Value> {
        let (value, ty) = match source {
            Expr::Unit => (ir::Expr::new(Ty::Unit, ExprKind::Unit), Some(UNIT)),
            Expr::Bool(value) => (
                ir::Expr::new(Ty::Bool, ExprKind::Number(u64::from(*value))),
                Some(BOOL),
            ),
            Expr::Name(name)
                if name == "None" && self.result.option() && expected == Some(self.result) =>
            {
                let ty = self.result;
                (
                    ir::Expr::new(
                        ty.carrier(),
                        ExprKind::Pack {
                            tag: Some(0),
                            fields: Vec::new(),
                        },
                    ),
                    Some(ty),
                )
            }
            Expr::Record {
                qualifier: None,
                name,
                fields,
            } if matches!(self.result, ProjectionType::RecordResult(_)) => {
                let shape = self.result_record.clone().ok_or(OUTSIDE)?;
                let fields = self.pack_record(&shape, name, fields, scope)?;
                (
                    ir::Expr::new(self.result.carrier(), ExprKind::Pack { tag: None, fields }),
                    Some(self.result),
                )
            }
            Expr::BorrowMutable(place) if self.has_plain => {
                let Expr::SliceRange { base, start, end } = place.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                if !matches!(start.as_ref(), Expr::Number(0)) {
                    return Err(OUTSIDE.into());
                }
                let (base, ty) = self.expression(base, scope, expected)?;
                let Some(ty @ ProjectionType::PlainView { mutable: true, .. }) = ty else {
                    return Err(OUTSIDE.into());
                };
                let (start, first) = self.expression(start, scope, Some(WIDE))?;
                let (end, last) = self.expression(end, scope, Some(WIDE))?;
                if first != Some(WIDE) || last != Some(WIDE) {
                    return Err(OUTSIDE.into());
                }
                (
                    ir::Expr::new(
                        ty.carrier(),
                        ExprKind::Subslice {
                            base: Box::new(base),
                            start: Box::new(start),
                            end: Box::new(end),
                        },
                    ),
                    Some(ty),
                )
            }
            Expr::Borrow(place) if self.has_plain => {
                let Expr::Name(name) = place.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(
                    slot,
                    view @ ProjectionType::PlainView {
                        payload: None,
                        mutable: true,
                    },
                ) = scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let borrowed = ProjectionType::PlainView {
                    payload: None,
                    mutable: false,
                };
                (
                    ir::Expr::new(
                        borrowed.carrier(),
                        ExprKind::Borrow(Box::new(ir::Expr::new(
                            view.carrier(),
                            ExprKind::Local(slot),
                        ))),
                    ),
                    Some(borrowed),
                )
            }
            Expr::Borrow(place) if !self.views.is_empty() => {
                let Expr::Name(name) = place.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(local, view) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                let ProjectionType::RecordView {
                    slot,
                    width,
                    mutable: true,
                } = view
                else {
                    return Err(OUTSIDE.into());
                };
                if !self.views.contains_key(&local) {
                    return Err(OUTSIDE.into());
                }
                let borrowed = ProjectionType::RecordView {
                    slot,
                    width,
                    mutable: false,
                };
                (
                    ir::Expr::new(
                        borrowed.carrier(),
                        ExprKind::Borrow(Box::new(ir::Expr::new(
                            view.carrier(),
                            ExprKind::Local(local),
                        ))),
                    ),
                    Some(borrowed),
                )
            }
            Expr::Length(base) if self.has_views() => {
                let (base, ty) = self.expression(base, scope, None)?;
                if !ty.is_some_and(ProjectionType::view) {
                    return Err(OUTSIDE.into());
                }
                (
                    ir::Expr::new(WIDE.carrier(), ExprKind::Len(Box::new(base))),
                    Some(WIDE),
                )
            }
            Expr::Index(base, index) if self.has_plain => {
                let Expr::Name(name) = base.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, view @ ProjectionType::PlainView { payload, .. }) =
                    scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let (index, ty) = self.expression(index, scope, Some(WIDE))?;
                ty.ok_or(OUTSIDE)?;
                let base = ir::Expr::new(view.carrier(), ExprKind::Local(slot));
                let element = payload.map_or(WIDE, ProjectionType::OpaqueCopy);
                (
                    ir::Expr::new(
                        element.carrier(),
                        ExprKind::Index {
                            base: Box::new(base),
                            index: Box::new(index),
                            checked: true,
                        },
                    ),
                    Some(element),
                )
            }
            Expr::Field(base, name) if self.direct_result_field(base, name, scope).is_some() => {
                let (slot, offset, ty) =
                    self.direct_result_field(base, name, scope).ok_or(OUTSIDE)?;
                let record = ir::Expr::new(self.locals[slot], ExprKind::Local(slot));
                (
                    ir::Expr::new(
                        ty.carrier(),
                        ExprKind::Project {
                            base: Box::new(record),
                            offset,
                        },
                    ),
                    Some(ty),
                )
            }
            Expr::Field(..) if !self.views.is_empty() => {
                let (slot, record, index, offset, field) = self.field(source, scope)?;
                let (index, ty) = self.expression(index, scope, Some(WIDE))?;
                ty.ok_or(OUTSIDE)?;
                let sequence = ir::Expr::new(self.locals[slot], ExprKind::Local(slot));
                let base = ir::Expr::new(
                    record,
                    ExprKind::Index {
                        base: Box::new(sequence),
                        index: Box::new(index),
                        checked: true,
                    },
                );
                (
                    ir::Expr::new(
                        field.carrier(),
                        ExprKind::Project {
                            base: Box::new(base),
                            offset,
                        },
                    ),
                    Some(field),
                )
            }
            Expr::Name(name) => {
                let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                (ir::Expr::new(ty.carrier(), ExprKind::Local(slot)), Some(ty))
            }
            Expr::Number(_) | Expr::Negate(_) => {
                let value = integer_literal(source).ok_or(OUTSIDE)?;
                let negative_literal = matches!(source, Expr::Negate(_));
                let ty = expected.unwrap_or(if negative_literal {
                    ProjectionType::Concrete(Ty::Signed(64))
                } else {
                    WIDE
                });
                if negative_literal && !matches!(ty, ProjectionType::Concrete(Ty::Signed(_))) {
                    return Err("negative integer literals require a signed concrete type".into());
                }
                (ty.literal(value)?, Some(ty))
            }
            Expr::Binary(op, left, right, _) => {
                let op = match op {
                    Op::Add if self.has_views() => Binary::Add,
                    Op::Subtract if self.has_views() => Binary::Subtract,
                    Op::Multiply if self.has_plain => Binary::Multiply,
                    Op::Modulo if !self.views.is_empty() => Binary::Modulo,
                    other => runtime_operator(*other).ok_or(OUTSIDE)?,
                };
                let arithmetic = matches!(
                    op,
                    Binary::Add | Binary::Subtract | Binary::Multiply | Binary::Modulo
                );
                let logic = matches!(op, Binary::And | Binary::Or);
                let right_first = !logic
                    && is_integer_literal(left)
                    && (!is_integer_literal(right)
                        || matches!(
                            (left.as_ref(), right.as_ref()),
                            (Expr::Number(_), Expr::Negate(_))
                        ));
                let (first, second) = if right_first {
                    (right, left)
                } else {
                    (left, right)
                };
                let (first, ty) = self.expression(first, scope, logic.then_some(BOOL))?;
                let ty = ty.ok_or(OUTSIDE)?;
                let (second, second_type) = self.expression(second, scope, Some(ty))?;
                second_type.ok_or(OUTSIDE)?;
                if ty.opaque() || ty.equatable() && !matches!(op, Binary::Equal | Binary::NotEqual)
                {
                    return Err(OUTSIDE.into());
                }
                if !(logic
                    || ty.carrier().integer_range().is_some()
                    || ty == BOOL && matches!(op, Binary::Equal | Binary::NotEqual))
                {
                    return Err(OUTSIDE.into());
                }
                let (left, right) = if right_first {
                    (second, first)
                } else {
                    (first, second)
                };
                if arithmetic && ty != WIDE {
                    return Err(OUTSIDE.into());
                }
                let result = if arithmetic { WIDE } else { BOOL };
                (
                    ir::Expr::new(
                        result.carrier(),
                        ExprKind::Binary {
                            op,
                            left: Box::new(left),
                            right: Box::new(right),
                            checked: arithmetic,
                        },
                    ),
                    Some(result),
                )
            }
            Expr::Match { value, arms } if !self.views.is_empty() => {
                self.match_index(value, arms, scope, expected)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.result.option()
                && expected == Some(self.result)
                && (path.len() == 1 && matches!(path[0].as_str(), "Some" | "None")) =>
            {
                if !type_arguments.is_empty() {
                    return Err(OUTSIDE.into());
                }
                let (tag, fields) = match (path[0].as_str(), args.as_slice()) {
                    ("Some", [value]) => (1, self.option_payload(value, scope)?),
                    ("None", []) => (0, Vec::new()),
                    _ => return Err(OUTSIDE.into()),
                };
                let ty = self.result;
                (
                    ir::Expr::new(
                        ty.carrier(),
                        ExprKind::Pack {
                            tag: Some(tag),
                            fields,
                        },
                    ),
                    Some(ty),
                )
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["reinterpret_bits"] => {
                let ([target], [argument]) = (type_arguments.as_slice(), args.as_slice()) else {
                    return Err(OUTSIDE.into());
                };
                let ProjectionType::Concrete(target) = scalar(target, &self.binders)? else {
                    return Err(OUTSIDE.into());
                };
                let (value, Some(ProjectionType::Concrete(source))) =
                    self.expression(argument, scope, None)?
                else {
                    return Err(OUTSIDE.into());
                };
                if target.integer_bits().is_none() || target.integer_bits() != source.integer_bits()
                {
                    return Err(OUTSIDE.into());
                }
                (
                    ir::Expr::new(target, ExprKind::Reinterpret(Box::new(value))),
                    Some(ProjectionType::Concrete(target)),
                )
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path.len() == 2 => {
                let ([alias, name], [argument], [left, right]) =
                    (path.as_slice(), type_arguments.as_slice(), args.as_slice())
                else {
                    return Err(OUTSIDE.into());
                };
                let actual = scalar(argument, &self.binders)?;
                let requirement = self
                    .equalities
                    .iter()
                    .find(|callee| callee.alias == alias && callee.operation == name)
                    .ok_or(OUTSIDE)?
                    .domain;
                let ProjectionType::Formal(_, domain) = actual else {
                    return Err(OUTSIDE.into());
                };
                if domain != requirement
                    && !(requirement == GenericDomain::Integer
                        && domain == GenericDomain::UnsignedInteger)
                {
                    return Err(OUTSIDE.into());
                }
                let (left, left_type) = self.expression(left, scope, Some(actual))?;
                let (right, right_type) = self.expression(right, scope, Some(actual))?;
                if left_type != Some(actual) || right_type != Some(actual) {
                    return Err(OUTSIDE.into());
                }
                (
                    ir::Expr::new(
                        Ty::Bool,
                        ExprKind::Binary {
                            op: ir::Binary::Equal,
                            left: Box::new(left),
                            right: Box::new(right),
                            checked: false,
                        },
                    ),
                    Some(BOOL),
                )
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path.len() == 1
                && self.has_views()
                && self
                    .interface_functions
                    .iter()
                    .any(|option| option.name == path[0]) =>
            {
                if self.has_plain {
                    self.slice_call(&path[0], type_arguments, args, scope)?
                } else {
                    self.call(&path[0], type_arguments, args, scope)?
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } => {
                let ([target], [argument]) = (path.as_slice(), args.as_slice()) else {
                    return Err(OUTSIDE.into());
                };
                let target = scalar(&Type::Named(target.clone()), &self.binders)?;
                if !type_arguments.is_empty() {
                    return Err(OUTSIDE.into());
                }
                let (value, from) = self.expression(
                    argument,
                    scope,
                    is_integer_literal(argument).then_some(target),
                )?;
                let from = from.ok_or(OUTSIDE)?;
                if target.equatable() || from.equatable() || target.opaque() || from.opaque() {
                    return Err(OUTSIDE.into());
                }
                if from.carrier().integer_range().is_none() {
                    return Err(OUTSIDE.into());
                }
                if from == target {
                    (value, Some(target))
                } else if matches!(target, ProjectionType::Formal(..)) {
                    return Err(OUTSIDE.into());
                } else {
                    let value = ir::Expr::new(
                        target.carrier(),
                        ExprKind::Cast {
                            value: Box::new(value),
                            checked: true,
                        },
                    );
                    (value, Some(target))
                }
            }
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                let (condition, condition_type) = self.expression(condition, scope, Some(BOOL))?;
                condition_type.ok_or(OUTSIDE)?;
                let hint = expected.or_else(|| else_block.is_none().then_some(UNIT));
                let (then_body, yes) = self.block(then_block, scope.clone(), hint)?;
                let (else_body, no) = if let Some(otherwise) = else_block {
                    let (body, ty) = self.block(otherwise, scope.clone(), hint.or(yes))?;
                    (Some(body), ty)
                } else {
                    (None, Some(UNIT))
                };
                let result = yes.or(no);
                let value = ir::Expr::new(
                    result.unwrap_or(UNIT).carrier(),
                    ExprKind::If {
                        condition: Box::new(condition),
                        then_body,
                        else_body,
                    },
                );
                (value, result)
            }
            _ => return Err(OUTSIDE.into()),
        };
        require(ty, expected)?;
        Ok((value, ty))
    }
}

fn integer_literal(source: &Expr) -> Option<i128> {
    match source {
        Expr::Number(value) => Some(i128::from(*value)),
        Expr::Negate(value) if let Expr::Number(magnitude) = value.as_ref() => {
            Some(-i128::from(*magnitude))
        }
        _ => None,
    }
}

fn runtime_operator(op: Op) -> Option<Binary> {
    Some(match op {
        Op::Equal => Binary::Equal,
        Op::NotEqual => Binary::NotEqual,
        Op::Less => Binary::Less,
        Op::LessEqual => Binary::LessEqual,
        Op::Greater => Binary::Greater,
        Op::GreaterEqual => Binary::GreaterEqual,
        Op::And => Binary::And,
        Op::Or => Binary::Or,
        _ => return None,
    })
}

fn proof_branch(block: &syntax::Block) -> Check<&Expr> {
    if !block.statements.is_empty() {
        return Err(OUTSIDE.into());
    }
    block.tail.as_deref().ok_or_else(|| OUTSIDE.into())
}

impl Projector<'_> {
    fn term(
        &self,
        source: &Expr,
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<Term> {
        Ok(match source {
            Expr::Name(name) if payloads.contains_key(name.as_str()) => {
                if self.result != ProjectionType::IndexOption {
                    return Err(OUTSIDE.into());
                }
                Term::Field {
                    local: payloads[name.as_str()],
                    offset: 1,
                    ty: WIDE.carrier(),
                }
            }
            Expr::Field(base, field) if matches!(base.as_ref(), Expr::Name(name) if payloads.contains_key(name.as_str())) =>
            {
                let Expr::Name(name) = base.as_ref() else {
                    unreachable!()
                };
                let (offset, ty) = self.result_record.as_ref().ok_or(OUTSIDE)?.field(field)?;
                if ty.equatable() || ty.opaque() {
                    return Err(OUTSIDE.into());
                }
                Term::Field {
                    local: payloads[name.as_str()],
                    offset: 1 + offset,
                    ty: ty.carrier(),
                }
            }
            Expr::Name(name) => {
                let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                if ty.equatable() || ty.opaque() || ty.carrier().integer_range().is_none() {
                    return Err(OUTSIDE.into());
                }
                Term::Local(slot)
            }
            Expr::Length(base) if self.has_views() => {
                let Expr::Name(name) = base.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                if !ty.view() {
                    return Err(OUTSIDE.into());
                }
                Term::Length(slot)
            }
            Expr::Field(base, field) if self.direct_result_field(base, field, scope).is_some() => {
                let (local, offset, ty) = self
                    .direct_result_field(base, field, scope)
                    .ok_or(OUTSIDE)?;
                if ty.equatable() || ty.opaque() {
                    return Err(OUTSIDE.into());
                }
                Term::Field {
                    local,
                    offset,
                    ty: ty.carrier(),
                }
            }
            Expr::Field(..) if !self.views.is_empty() => {
                let (local, record, index, offset, field) = self.field(source, scope)?;
                if field.equatable() || field.opaque() {
                    return Err(OUTSIDE.into());
                }
                Term::RecordIndex {
                    local,
                    storage_offset: None,
                    index: Box::new(self.term(index, scope, payloads)?),
                    record,
                    offset,
                    ty: field.carrier(),
                }
            }
            Expr::Index(base, index) if self.has_plain => {
                let Expr::Name(name) = base.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(local, ProjectionType::PlainView { payload: None, .. }) =
                    scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                Term::Index {
                    local,
                    index: Box::new(self.term(index, scope, payloads)?),
                    ty: Ty::Unsigned(64),
                }
            }
            Expr::Binary(op, left, right, _)
                if self.has_views()
                    && (matches!(op, Op::Add | Op::Subtract)
                        || self.has_plain && *op == Op::Multiply) =>
            {
                let left = Box::new(self.term(left, scope, payloads)?);
                let right = Box::new(self.term(right, scope, payloads)?);
                match op {
                    Op::Add => Term::Add(left, right),
                    Op::Subtract => Term::Subtract(left, right),
                    Op::Multiply => Term::Multiply(left, right),
                    _ => unreachable!(),
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.has_views() && type_arguments.is_empty() && path == &["to_natural"] => {
                let [value] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                if let Expr::Name(name) = value
                    && let Some(&(slot, WIDE)) = scope.get(name.as_str())
                {
                    Term::Local(slot)
                } else if let Expr::Field(base, field) = value
                    && let Some((local, offset, WIDE)) =
                        self.direct_result_field(base, field, scope)
                {
                    Term::Field {
                        local,
                        offset,
                        ty: WIDE.carrier(),
                    }
                } else {
                    return Err(OUTSIDE.into());
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.has_plain
                && type_arguments.is_empty()
                && path.len() == 1
                && self.affine_model(&path[0]).is_some() =>
            {
                let [arg] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let visible = match arg {
                    Expr::Name(name) => scope
                        .get(name.as_str())
                        .is_some_and(|(_, kind)| *kind == WIDE),
                    Expr::Field(base, field) => self
                        .direct_result_field(base, field, scope)
                        .is_some_and(|(_, _, ty)| ty == WIDE),
                    _ => false,
                };
                if !visible {
                    return Err(OUTSIDE.into());
                }
                let (scale, offset) = self.affine_model(&path[0]).ok_or(OUTSIDE)?;
                Term::Add(
                    Box::new(Term::Multiply(
                        Box::new(Term::Constant(scale)),
                        Box::new(self.term(arg, scope, payloads)?),
                    )),
                    Box::new(Term::Constant(offset)),
                )
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition && type_arguments.is_empty() && path == &["old"] => {
                let [value] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                Term::Old(Box::new(self.term(value, scope, payloads)?))
            }
            _ => Term::Constant(integer_literal(source).ok_or(OUTSIDE)?),
        })
    }

    fn equatable_term(
        &self,
        source: &Expr,
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<(Term, ProjectionType)> {
        let (term, ty) = match source {
            Expr::Name(name) => {
                let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                (Term::Local(slot), ty)
            }
            Expr::Field(base, field) if self.direct_result_field(base, field, scope).is_some() => {
                let (local, offset, ty) = self
                    .direct_result_field(base, field, scope)
                    .ok_or(OUTSIDE)?;
                (
                    Term::Field {
                        local,
                        offset,
                        ty: ty.carrier(),
                    },
                    ty,
                )
            }
            Expr::Field(..) => {
                let (local, record, index, offset, ty) = self.field(source, scope)?;
                (
                    Term::RecordIndex {
                        local,
                        storage_offset: None,
                        index: Box::new(self.term(index, scope, payloads)?),
                        record,
                        offset,
                        ty: ty.carrier(),
                    },
                    ty,
                )
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition && type_arguments.is_empty() && path == &["old"] => {
                let [operand] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let (term, ty) = self.equatable_term(operand, scope, payloads)?;
                (Term::Old(Box::new(term)), ty)
            }
            _ => return Err(OUTSIDE.into()),
        };
        if !ty.equatable() {
            return Err(OUTSIDE.into());
        }
        Ok((term, ty))
    }

    fn comparison_term(
        &self,
        source: &Expr,
        expected: ProjectionType,
        comparison: Comparison,
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<Term> {
        if !expected.equatable() {
            return self.term(source, scope, payloads);
        }
        if !matches!(comparison, Comparison::Equal | Comparison::NotEqual) {
            return Err(OUTSIDE.into());
        }
        let (term, actual) = self.equatable_term(source, scope, payloads)?;
        if actual != expected {
            return Err(OUTSIDE.into());
        }
        Ok(term)
    }

    fn copy_identity_term(
        &self,
        source: &Expr,
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<(Term, ProjectionType)> {
        let (term, ty) = match source {
            Expr::Name(name) => {
                let &(local, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                (Term::Local(local), ty)
            }
            Expr::Field(..) => {
                let (local, record, index, offset, ty) = self.field(source, scope)?;
                (
                    Term::RecordIndex {
                        local,
                        storage_offset: None,
                        index: Box::new(self.term(index, scope, payloads)?),
                        record,
                        offset,
                        ty: ty.carrier(),
                    },
                    ty,
                )
            }
            _ => return Err(OUTSIDE.into()),
        };
        if !ty.opaque() {
            return Err(OUTSIDE.into());
        }
        Ok((term, ty))
    }

    fn predicate<'b>(
        &self,
        source: &'b Expr,
        scope: &Scope<'_>,
        payloads: &BTreeMap<&'b str, usize>,
    ) -> Check<Predicate> {
        Ok(match source {
            Expr::Bool(value) => Predicate::Truth(*value),
            Expr::Name(name) => {
                let &(slot, BOOL) = scope.get(name.as_str()).ok_or(OUTSIDE)? else {
                    return Err(OUTSIDE.into());
                };
                Predicate::Boolean(slot)
            }
            Expr::Field(base, field) if self.direct_result_field(base, field, scope).is_some() => {
                let (local, offset, ty) = self
                    .direct_result_field(base, field, scope)
                    .ok_or(OUTSIDE)?;
                if ty != BOOL {
                    return Err(OUTSIDE.into());
                }
                Predicate::BooleanField { local, offset }
            }
            Expr::Binary(op @ (Op::And | Op::Or), left, right, _) => {
                let left = Box::new(self.predicate(left, scope, payloads)?);
                let right = Box::new(self.predicate(right, scope, payloads)?);
                match op {
                    Op::And => Predicate::And(left, right),
                    _ => Predicate::Or(left, right),
                }
            }
            Expr::Binary(op, left, right, _) => {
                let comparison = match op {
                    Op::Equal => Comparison::Equal,
                    Op::NotEqual => Comparison::NotEqual,
                    Op::Less => Comparison::Less,
                    Op::LessEqual => Comparison::LessEqual,
                    Op::Greater => Comparison::Greater,
                    Op::GreaterEqual => Comparison::GreaterEqual,
                    _ => return Err(OUTSIDE.into()),
                };
                if let Ok((left, ty)) = self.equatable_term(left, scope, payloads) {
                    let right = self.comparison_term(right, ty, comparison, scope, payloads)?;
                    return Ok(Predicate::Compare(comparison, left, right));
                }
                match (
                    self.term(left, scope, payloads),
                    self.term(right, scope, payloads),
                    op,
                ) {
                    (Ok(left), Ok(right), _) => Predicate::Compare(comparison, left, right),
                    (_, _, Op::Equal | Op::NotEqual) => Predicate::EqualBool(
                        Box::new(self.predicate(left, scope, payloads)?),
                        Box::new(self.predicate(right, scope, payloads)?),
                        *op == Op::Equal,
                    ),
                    _ => return Err(OUTSIDE.into()),
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition
                && type_arguments.is_empty()
                && path == &["same_element_value"] =>
            {
                let [left, right] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let (left, left_ty) = self.copy_identity_term(left, scope, payloads)?;
                let (right, right_ty) = self.copy_identity_term(right, scope, payloads)?;
                if left_ty != right_ty {
                    return Err(OUTSIDE.into());
                }
                Predicate::Compare(Comparison::Equal, left, right)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition
                && !self.writes.is_empty()
                && type_arguments.is_empty()
                && path == &["exists"] =>
            {
                self.exists_at(args, scope, payloads)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition && type_arguments.is_empty() && path == &["unchanged"] => {
                let [Expr::Name(name)] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, _) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                if !self.writes.contains(&slot) {
                    return Err(OUTSIDE.into());
                }
                Predicate::Unchanged(slot)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.has_plain
                && type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if name == "forall" || name == "instantiate") =>
            {
                self.heap_prefix(&path[0], args, scope, payloads)?
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.has_plain
                && type_arguments.is_empty()
                && matches!(path.as_slice(), [name] if name == "transposed_pairs" || name == "permuted_pairs") =>
            {
                let (keys, values, swap) = match args.as_slice() {
                    [Expr::Name(keys), Expr::Name(values)]
                        if path == &["permuted_pairs"] && self.postcondition =>
                    {
                        (keys, values, None)
                    }
                    [Expr::Name(keys), Expr::Name(values), first, second]
                        if path == &["transposed_pairs"] =>
                    {
                        (
                            keys,
                            values,
                            Some([
                                self.term(first, scope, payloads)?,
                                self.term(second, scope, payloads)?,
                            ]),
                        )
                    }
                    _ => return Err(OUTSIDE.into()),
                };
                let &(
                    keys,
                    ProjectionType::PlainView {
                        payload: None,
                        mutable: true,
                    },
                ) = scope.get(keys.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let &(
                    values,
                    ProjectionType::PlainView {
                        payload: Some(_),
                        mutable: true,
                    },
                ) = scope.get(values.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                Predicate::Pairs(Box::new(crate::proof::PairSpec {
                    keys: Some(keys),
                    values,
                    value_element: Element::Unsigned(64),
                    value_fields: Vec::new(),
                    swap,
                }))
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.has_plain
                && type_arguments.is_empty()
                && path == &["same_elements_except"] =>
            {
                let [Expr::Name(name), first, second] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let &(
                    local,
                    ProjectionType::PlainView {
                        payload: None,
                        mutable: true,
                    },
                ) = scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                Predicate::SameElementsExcept {
                    local,
                    index: self.term(first, scope, payloads)?,
                    second: Some(self.term(second, scope, payloads)?),
                    element: Element::Unsigned(64),
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if self.postcondition
                && type_arguments.is_empty()
                && path == &["same_elements_except"] =>
            {
                let [Expr::Name(name), index] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, view) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                let Ty::Slice {
                    element: element @ Element::Record { .. },
                    mutable: true,
                } = view.carrier()
                else {
                    return Err(OUTSIDE.into());
                };
                if !self.writes.contains(&slot) {
                    return Err(OUTSIDE.into());
                }
                Predicate::SameElementsExcept {
                    local: slot,
                    index: self.term(index, scope, payloads)?,
                    second: None,
                    element,
                }
            }
            Expr::Call {
                path,
                args,
                type_arguments,
                ..
            } if !self.views.is_empty() && path.len() == 1 && path[0] == "forall" => {
                if !type_arguments.is_empty() {
                    return Err(OUTSIDE.into());
                }
                let [Expr::Name(binder), count, body] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                if scope.contains_key(binder.as_str()) || payloads.contains_key(binder.as_str()) {
                    return Err(OUTSIDE.into());
                }
                let Expr::Binary(op, left, right, _) = body else {
                    return Err(OUTSIDE.into());
                };
                let (entry, selected) = match left.as_ref() {
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } if self.postcondition && path == &["old"] && type_arguments.is_empty() => {
                        let [value] = args.as_slice() else {
                            return Err(OUTSIDE.into());
                        };
                        (true, value)
                    }
                    value => (false, value),
                };
                let (slot, record, index, offset, field) = self.field(selected, scope)?;
                if field.opaque() {
                    return Err(OUTSIDE.into());
                }
                if !matches!(index, Expr::Name(name) if *name == *binder) {
                    return Err(OUTSIDE.into());
                }
                let comparison = match op {
                    Op::Equal => Comparison::Equal,
                    Op::NotEqual => Comparison::NotEqual,
                    Op::Less => Comparison::Less,
                    Op::LessEqual => Comparison::LessEqual,
                    Op::Greater => Comparison::Greater,
                    Op::GreaterEqual => Comparison::GreaterEqual,
                    _ => return Err(OUTSIDE.into()),
                };
                Predicate::SequencePrefix(Box::new(PrefixSpec {
                    local: slot,
                    storage_offset: None,
                    entry,
                    bound: self.term(count, scope, payloads)?,
                    shift: None,
                    projection: PrefixProjection::Record {
                        record,
                        offset,
                        ty: field.carrier(),
                    },
                    comparison,
                    rhs: if !entry
                        && comparison == Comparison::LessEqual
                        && field == WIDE
                        && self.writes.contains(&slot)
                        && matches!(right.as_ref(), Expr::Name(name) if name == binder)
                    {
                        PrefixRhs::Index
                    } else {
                        PrefixRhs::Fixed(
                            self.comparison_term(right, field, comparison, scope, payloads)?,
                        )
                    },
                    lower: None,
                    excluded: None,
                    mask: None,
                    witness: None,
                }))
            }
            Expr::Match { value, arms } if self.result.option() => {
                let Expr::Name(name) = value.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, ty) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                if ty != self.result {
                    return Err(OUTSIDE.into());
                }
                if arms.len() != 2 {
                    return Err(OUTSIDE.into());
                }
                let mut branches = BTreeMap::new();
                for (pattern, body) in arms {
                    let (name, bindings) = pattern.parts();
                    let mut payload = payloads.clone();
                    let tag = match (name, bindings.as_slice()) {
                        ("None", []) => 0,
                        ("Some", [binding]) => {
                            if let Some(name) = binding
                                && (scope.contains_key(name)
                                    || payload.insert(name, slot).is_some())
                            {
                                return Err(OUTSIDE.into());
                            }
                            1
                        }
                        _ => return Err(OUTSIDE.into()),
                    };
                    if branches
                        .insert(tag, self.predicate(proof_branch(body)?, scope, &payload)?)
                        .is_some()
                    {
                        return Err(OUTSIDE.into());
                    }
                }
                Predicate::ResultMatch {
                    local: slot,
                    offset: 0,
                    check_tag: false,
                    arms: branches.into_iter().collect(),
                }
            }
            Expr::If {
                condition,
                then_block,
                else_block,
            } => Predicate::Conditional {
                condition: Box::new(self.predicate(condition, scope, payloads)?),
                then_predicate: Box::new(self.predicate(
                    proof_branch(then_block)?,
                    scope,
                    payloads,
                )?),
                else_predicate: Box::new(self.predicate(
                    proof_branch(else_block.as_ref().ok_or(OUTSIDE)?)?,
                    scope,
                    payloads,
                )?),
            },
            _ => return Err(OUTSIDE.into()),
        })
    }
}

impl<'a> Projector<'a> {
    fn option_payload(
        &mut self,
        value: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<Vec<(usize, ir::Expr)>> {
        let Some(shape) = &self.result_record else {
            let payload = match self.result {
                ProjectionType::OpaqueOption(ordinal) => ProjectionType::OpaqueCopy(ordinal),
                _ => WIDE,
            };
            let (value, ty) = self.expression(value, scope, Some(payload))?;
            ty.ok_or(OUTSIDE)?;
            return Ok(vec![(1, value)]);
        };
        let Expr::Record {
            qualifier: None,
            name,
            fields,
        } = value
        else {
            return Err(OUTSIDE.into());
        };
        if *name != shape.name || fields.len() != shape.width() {
            return Err(OUTSIDE.into());
        }
        let mut offsets = BTreeSet::new();
        let fields = fields
            .iter()
            .map(|(name, value)| {
                let (offset, ty) = shape.field(name)?;
                if !offsets.insert(offset) {
                    return Err(OUTSIDE.into());
                }
                Ok((offset + 1, ty, value))
            })
            .collect::<Check<Vec<_>>>()?;
        fields
            .into_iter()
            .map(|(offset, ty, value)| {
                let (value, actual) = self.expression(value, scope, Some(ty))?;
                actual.ok_or(OUTSIDE)?;
                Ok((offset, value))
            })
            .collect()
    }

    fn match_index(
        &mut self,
        value: &'a Expr,
        arms: &'a [(syntax::Pattern, syntax::Block)],
        scope: &Scope<'a>,
        expected: Option<ProjectionType>,
    ) -> Check<Value> {
        if arms.len() != 2 {
            return Err(OUTSIDE.into());
        }
        let (value, actual) = self.expression(value, scope, Some(ProjectionType::IndexOption))?;
        actual.ok_or(OUTSIDE)?;
        let mut shape = None;
        let mut branches = BTreeMap::new();
        for (pattern, arm) in arms {
            let (name, bindings) = pattern.parts();
            let mut scope = scope.clone();
            let mut slots = Vec::with_capacity(1);
            let tag = match (name, bindings.as_slice()) {
                ("None", []) => 0,
                ("Some", [binding]) => {
                    if let Some(name) = binding {
                        let local = self.locals.len();
                        self.locals.push(WIDE.carrier());
                        if scope.insert(name, (local, WIDE)).is_some() {
                            return Err(OUTSIDE.into());
                        }
                        slots.push((local, 1));
                    }
                    1
                }
                _ => return Err(OUTSIDE.into()),
            };
            let (body, actual) = self.block(arm, scope, expected.or(shape))?;
            if shape.is_none() {
                shape = actual;
            }
            if branches
                .insert(
                    tag,
                    ir::TagArm {
                        tag,
                        bindings: slots,
                        body,
                    },
                )
                .is_some()
            {
                return Err(OUTSIDE.into());
            }
        }
        let ty = shape.or(expected).unwrap_or(UNIT).carrier();
        let expression = ir::Expr::new(
            ty,
            ExprKind::MatchTag {
                value: Box::new(value),
                arms: branches.into_values().collect(),
            },
        );
        Ok((expression, shape))
    }
}

impl<'a> Projector<'a> {
    fn store(
        &mut self,
        base: &'a Expr,
        index: &'a Expr,
        value: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<Stmt> {
        let Expr::Name(name) = base else {
            return Err(OUTSIDE.into());
        };
        let &(slot, view) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
        if let ProjectionType::PlainView {
            payload,
            mutable: true,
        } = view
        {
            if !self.writes.contains(&slot) {
                return Err(OUTSIDE.into());
            }
            let expected = payload.map_or(WIDE, ProjectionType::OpaqueCopy);
            let (index, index_ty) = self.expression(index, scope, Some(WIDE))?;
            let (value, value_ty) = self.expression(value, scope, Some(expected))?;
            if index_ty != Some(WIDE) || value_ty != Some(expected) {
                return Err(OUTSIDE.into());
            }
            return Ok(Stmt::Store {
                base: ir::Expr::new(view.carrier(), ExprKind::Local(slot)),
                index,
                value,
            });
        }
        let Ty::Slice {
            element: Element::Record { id, words },
            mutable: true,
        } = view.carrier()
        else {
            return Err(OUTSIDE.into());
        };
        if !self.writes.contains(&slot) {
            return Err(OUTSIDE.into());
        }
        let shape = self.views.get(&slot).ok_or(OUTSIDE)?;
        let Expr::Record {
            qualifier: None,
            name,
            fields,
        } = value
        else {
            return Err(OUTSIDE.into());
        };
        if *name != shape.name || fields.len() != shape.width() {
            return Err(OUTSIDE.into());
        }
        let mut used = BTreeSet::new();
        let members = fields
            .iter()
            .map(|(name, item)| {
                let (offset, ty) = shape.field(name)?;
                if !used.insert(offset) {
                    return Err(OUTSIDE.into());
                }
                Ok((offset, ty, item))
            })
            .collect::<Check<Vec<_>>>()?;
        let (index, kind) = self.expression(index, scope, Some(WIDE))?;
        kind.ok_or(OUTSIDE)?;
        let fields = members
            .into_iter()
            .map(|(offset, ty, expression)| {
                let (value, observed) = self.expression(expression, scope, Some(ty))?;
                observed.ok_or(OUTSIDE)?;
                Ok((offset, value))
            })
            .collect::<Check<_>>()?;
        Ok(Stmt::Store {
            base: ir::Expr::new(view.carrier(), ExprKind::Local(slot)),
            index,
            value: ir::Expr::new(
                Ty::Aggregate { id, words },
                ExprKind::Pack { tag: None, fields },
            ),
        })
    }
}

impl<'a> Projector<'a> {
    fn pack_record(
        &mut self,
        shape: &shapes::RecordShape,
        name: &str,
        fields: &'a [(String, Expr)],
        scope: &Scope<'a>,
    ) -> Check<Vec<(usize, ir::Expr)>> {
        if name != shape.name || shape.width() != fields.len() {
            return Err(OUTSIDE.into());
        }
        let mut seen = BTreeSet::new();
        fields
            .iter()
            .map(|(name, item)| {
                let (offset, ty) = shape.field(name)?;
                if !seen.insert(offset) {
                    return Err(OUTSIDE.into());
                }
                let (value, observed) = self.expression(item, scope, Some(ty))?;
                observed.ok_or(OUTSIDE)?;
                Ok((offset, value))
            })
            .collect()
    }

    fn direct_result_field(
        &self,
        base: &Expr,
        field: &str,
        scope: &Scope<'_>,
    ) -> Option<(usize, usize, ProjectionType)> {
        let Expr::Name(name) = base else { return None };
        let &(local, ty) = scope.get(name.as_str())?;
        if !matches!(ty, ProjectionType::RecordResult(_)) {
            return None;
        }
        let (offset, field) = self.result_record.as_ref()?.field(field).ok()?;
        Some((local, offset, field))
    }

    fn exists_at(
        &self,
        args: &[Expr],
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<Predicate> {
        let [
            Expr::Name(binder),
            bound,
            Expr::Binary(Op::Equal, left, right, _),
            at,
        ] = args
        else {
            return Err(OUTSIDE.into());
        };
        if scope.contains_key(binder.as_str()) || payloads.contains_key(binder.as_str()) {
            return Err(OUTSIDE.into());
        }
        let (entry, selected) = match left.as_ref() {
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["old"] && type_arguments.is_empty() => {
                let [value] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                (true, value)
            }
            selected => (false, selected),
        };
        let (local, record, index, offset, field) = self.field(selected, scope)?;
        if field.opaque() {
            return Err(OUTSIDE.into());
        }
        if !matches!(index, Expr::Name(name) if name == binder) {
            return Err(OUTSIDE.into());
        }
        let bound = self.term(bound, scope, payloads)?;
        let witness = self.term(at, scope, payloads)?;
        let point = if entry {
            Term::EntryIndex {
                local,
                storage: None,
                index: Box::new(witness.clone()),
                projection: PrefixProjection::Record {
                    record,
                    offset,
                    ty: field.carrier(),
                },
            }
        } else {
            Term::RecordIndex {
                local,
                storage_offset: None,
                index: Box::new(witness.clone()),
                record,
                offset,
                ty: field.carrier(),
            }
        };
        let value = self.comparison_term(right, field, Comparison::Equal, scope, payloads)?;
        Ok(Predicate::And(
            Box::new(crate::elaborate::index_bounds(&bound, &witness)),
            Box::new(Predicate::Compare(Comparison::Equal, point, value)),
        ))
    }
}

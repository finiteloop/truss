// Copyright Bret Taylor

//! Type check storage contracts before a provider selects element layouts.
//!
//! Logical places identify parameters or a result and then select a field or
//! a case payload by declaration ordinal. They never contain frame offsets.

use std::collections::{BTreeMap, BTreeSet};

use super::aggregate::ALLOCATION_ERROR_VARIANTS;
use crate::{
    elaborate::integer_type,
    ir::Ty,
    syntax::{
        Block, Contract, Effect, Expr, Function, GenericDomain, ModelLemmaProof, Op, Pattern,
        Record, Source, Type,
    },
};

#[path = "logical_storage_body.rs"]
mod body;
pub(crate) use body::{
    grow_summary, growth_judgments, push_judgments, reserve_judgments, reserve_summary,
    transfer_proof,
};

type Check<T> = Result<T, String>;
type TypeId = usize;
type TypeParameters<'a> = BTreeMap<&'a str, TypeId>;
type Scope<'a> = BTreeMap<&'a str, Place>;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Scalar(Ty),
    Formal(usize),
    Storage(TypeId),
    Slice(TypeId, bool),
    Record(usize, Vec<TypeId>),
    Result(TypeId, TypeId),
    Option(TypeId),
    AllocationError,
    Opaque(usize),
    OpaqueRef(TypeId, bool),
    Tagged(usize),
}

struct Types<'a> {
    records: &'a [Record],
    record_names: BTreeMap<&'a str, usize>,
    storage_parameters: Vec<BTreeSet<usize>>,
    formal_domains: Vec<Option<GenericDomain>>,
    opaque_names: BTreeMap<&'a str, usize>,
    tagged_names: BTreeMap<&'a str, usize>,
    tags: Vec<Vec<(&'a str, Vec<TypeId>)>>,
    abstract_models: BTreeMap<&'a str, (Vec<TypeId>, bool)>,
    model_clause: bool,
    shapes: Vec<Shape>,
    ids: BTreeMap<Shape, TypeId>,
}

impl<'a> Types<'a> {
    fn new(records: &'a [Record]) -> Check<Self> {
        let mut record_names = BTreeMap::new();
        for (ordinal, record) in records.iter().enumerate() {
            if reserved_type_name(&record.name)
                || record_names.insert(record.name.as_str(), ordinal).is_some()
            {
                return Err(format!(
                    "duplicate or reserved logical record {}",
                    record.name
                ));
            }
        }
        Ok(Self {
            records,
            record_names,
            storage_parameters: vec![BTreeSet::new(); records.len()],
            formal_domains: Vec::new(),
            opaque_names: BTreeMap::new(),
            tagged_names: BTreeMap::new(),
            tags: Vec::new(),
            abstract_models: BTreeMap::new(),
            model_clause: false,
            shapes: Vec::new(),
            ids: BTreeMap::new(),
        })
    }

    fn parameters(&mut self, names: &'a [String]) -> Check<TypeParameters<'a>> {
        let mut parameters = BTreeMap::new();
        for (ordinal, name) in names.iter().enumerate() {
            if reserved_type_name(name)
                || parameters
                    .insert(name.as_str(), self.intern(Shape::Formal(ordinal)))
                    .is_some()
            {
                return Err("duplicate or reserved formal type binder".into());
            }
        }
        Ok(parameters)
    }

    fn intern(&mut self, shape: Shape) -> TypeId {
        if let Some(&id) = self.ids.get(&shape) {
            return id;
        }
        let id = self.shapes.len();
        self.ids.insert(shape.clone(), id);
        self.shapes.push(shape);
        id
    }

    fn resolve(
        &mut self,
        ty: &Type,
        parameters: &TypeParameters<'_>,
        depth: usize,
    ) -> Check<TypeId> {
        if depth == 0 {
            return Err("logical type exceeds checker nesting capacity".into());
        }
        let next = depth - 1;
        let shape = match ty {
            Type::Unit => Shape::Scalar(Ty::Unit),
            Type::Bool => Shape::Scalar(Ty::Bool),
            Type::UInt8 => Shape::Scalar(Ty::Unsigned(8)),
            Type::UInt16 => Shape::Scalar(Ty::Unsigned(16)),
            Type::UnsignedWord => Shape::Scalar(Ty::Unsigned(64)),
            Type::Named(name) => {
                if let Some(&parameter) = parameters.get(name.as_str()) {
                    return Ok(parameter);
                }
                if let Some(integer) = integer_type(name) {
                    Shape::Scalar(integer)
                } else if name == "AllocationError" {
                    Shape::AllocationError
                } else if let Some(&ordinal) = self.opaque_names.get(name.as_str()) {
                    Shape::Opaque(ordinal)
                } else if let Some(&ordinal) = self.tagged_names.get(name.as_str()) {
                    Shape::Tagged(ordinal)
                } else {
                    self.record(name, Vec::new())?
                }
            }
            Type::Application(base, arguments) => {
                let Type::Named(name) = base.as_ref() else {
                    return Err("a storage contract needs a named type constructor".into());
                };
                if parameters.contains_key(name.as_str()) {
                    return Err("a formal type cannot be used as a type constructor".into());
                }
                let arguments = arguments
                    .iter()
                    .map(|argument| self.resolve(argument, parameters, next))
                    .collect::<Check<Vec<_>>>()?;
                if name == "Storage" {
                    let [element] = arguments.as_slice() else {
                        return Err("Storage expects one element type".into());
                    };
                    // Admissibility of a formal element is a premise for its
                    // concrete storage specialization, not a guessed layout.
                    if !self.storage_element(*element) {
                        return Err("invalid storage element sort in logical signature".into());
                    }
                    Shape::Storage(*element)
                } else {
                    self.record(name, arguments)?
                }
            }
            Type::Ref(target) | Type::MutableRef(target) => {
                let write = matches!(ty, Type::MutableRef(_));
                if let Type::Slice(element) = target.as_ref() {
                    let element = self.resolve(element, parameters, next)?;
                    if !self.storage_element(element) {
                        return Err("invalid slice element sort in logical signature".into());
                    }
                    Shape::Slice(element, write)
                } else {
                    let owner = self.resolve(target, parameters, next)?;
                    if !matches!(self.shapes[owner], Shape::Opaque(_)) {
                        return Err("logical borrow requires a slice or an opaque nominal".into());
                    }
                    Shape::OpaqueRef(owner, write)
                }
            }
            Type::Result(success, failure) => Shape::Result(
                self.resolve(success, parameters, next)?,
                self.resolve(failure, parameters, next)?,
            ),
            Type::Option(value) => Shape::Option(self.resolve(value, parameters, next)?),
            _ => return Err("type is outside the logical storage contract profile".into()),
        };
        Ok(self.intern(shape))
    }

    fn record(&self, name: &str, arguments: Vec<TypeId>) -> Check<Shape> {
        let &id = self
            .record_names
            .get(name)
            .ok_or_else(|| format!("unknown logical type {name}"))?;
        if self.records[id].type_parameters.len() != arguments.len() {
            return Err(format!("wrong generic arity for logical record {name}"));
        }
        if self.storage_parameters[id]
            .iter()
            .any(|&index| !self.storage_element(arguments[index]))
        {
            return Err(format!(
                "a type argument of {name} cannot be stored as an element"
            ));
        }
        Ok(Shape::Record(id, arguments))
    }

    fn storage_element(&self, element: TypeId) -> bool {
        match self.shapes[element] {
            Shape::Formal(_) | Shape::Record(..) => true,
            Shape::Scalar(ty) => ty.integer_bits().is_some(),
            _ => false,
        }
    }

    fn sequence_element(&self, ty: TypeId) -> Option<TypeId> {
        match self.shapes[ty] {
            Shape::Storage(element) | Shape::Slice(element, _) => Some(element),
            _ => None,
        }
    }

    fn copyable_element(&mut self, element: TypeId) -> Check<bool> {
        if let Shape::Record(id, _) = &self.shapes[element] {
            for ordinal in 0..self.records[*id].fields.len() {
                let field = self.field(element, ordinal)?;
                if !matches!(
                    self.shapes[field],
                    Shape::Formal(_) | Shape::Scalar(Ty::Bool)
                ) && !matches!(self.shapes[field], Shape::Scalar(ty) if ty.integer_bits().is_some())
                {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(self.storage_element(element))
    }

    fn permutation_payload(&mut self, element: TypeId) -> Check<bool> {
        match self.shapes[element] {
            // Concrete materialization checks that this formal becomes an
            // admissible scalar or flat integer record.
            Shape::Formal(_) | Shape::Scalar(Ty::Unsigned(_)) => Ok(true),
            Shape::Record(id, _) => {
                let fields = self.records[id].fields.len();
                if !(1..=8).contains(&fields) {
                    return Ok(false);
                }
                for ordinal in 0..fields {
                    let field = self.field(element, ordinal)?;
                    if !matches!(self.shapes[field], Shape::Formal(_))
                        && !matches!(self.shapes[field], Shape::Scalar(ty) if ty.integer_bits().is_some())
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn validate_sequence_types(&mut self, ty: TypeId) -> Check<()> {
        let mut pending = vec![(ty, 0)];
        let mut seen = BTreeSet::new();
        while let Some((ty, depth)) = pending.pop() {
            if depth == 64 {
                return Err("logical type exceeds checker nesting capacity".into());
            }
            if depth != 0 && matches!(self.shapes[ty], Shape::Slice(..) | Shape::OpaqueRef(..)) {
                return Err("logical slice borrow must be a top-level parameter".into());
            }
            if !seen.insert(ty) {
                continue;
            }
            if let Some(element) = self.sequence_element(ty) {
                if !self.copyable_element(element)? {
                    return Err(
                        "logical sequence requires integer or copyable scalar record elements"
                            .into(),
                    );
                }
                continue;
            }
            let next = depth + 1;
            match self.shapes[ty].clone() {
                Shape::Record(id, args) => {
                    pending.extend(args.into_iter().map(|argument| (argument, next)));
                    for ordinal in 0..self.records[id].fields.len() {
                        pending.push((self.field(ty, ordinal)?, next));
                    }
                }
                Shape::Result(success, failure) => {
                    pending.extend([(success, next), (failure, next)])
                }
                Shape::Option(value) => pending.push((value, next)),
                _ => {}
            }
        }
        Ok(())
    }

    fn formal_integer(&self, ty: TypeId) -> bool {
        matches!(self.shapes[ty], Shape::Formal(index) if self.formal_domains.get(index).is_some_and(Option::is_some))
    }

    fn field(&mut self, ty: TypeId, ordinal: usize) -> Check<TypeId> {
        let Shape::Record(id, arguments) = &self.shapes[ty] else {
            return Err("a logical field requires a declared record".into());
        };
        let record = &self.records[*id];
        let field = record
            .fields
            .get(ordinal)
            .ok_or("unknown record field ordinal")?;
        let parameters = record
            .type_parameters
            .iter()
            .map(String::as_str)
            .zip(arguments.iter().copied())
            .collect();
        self.resolve(&field.ty, &parameters, 64)
    }

    fn variants(&self, ty: TypeId) -> Check<Vec<(&'a str, Vec<TypeId>)>> {
        Ok(match self.shapes[ty] {
            Shape::Result(success, failure) => {
                vec![("Success", vec![success]), ("Error", vec![failure])]
            }
            Shape::Option(value) => vec![("None", vec![]), ("Some", vec![value])],
            Shape::Tagged(id) => self.tags[id].clone(),
            Shape::AllocationError => ALLOCATION_ERROR_VARIANTS
                .iter()
                .map(|&name| (name, Vec::new()))
                .collect(),
            _ => return Err("logical match requires a tagged result or payload field".into()),
        })
    }
}

fn reserved_type_name(name: &str) -> bool {
    crate::elaborate::builtin(name)
        || matches!(
            name,
            "Bool" | "Natural" | "ByteRegion" | "Slice" | "Option" | "Result"
        )
}

pub(super) fn needs_symbolic_types(function: &Function) -> bool {
    if function.type_parameters.is_empty() {
        return false;
    }
    let mut pending: Vec<_> = function
        .params
        .iter()
        .map(|parameter| (&parameter.ty, false))
        .collect();
    pending.push((&function.result, false));
    while let Some((ty, nested)) = pending.pop() {
        match ty {
            Type::Named(name) if nested && function.type_parameters.contains(name) => return true,
            Type::Application(base, arguments) => {
                pending.push((base, true));
                pending.extend(arguments.iter().map(|argument| (argument, true)));
            }
            Type::Result(success, failure) => {
                pending.push((success, true));
                pending.push((failure, true));
            }
            Type::Array(inner, _)
            | Type::NamedArray(inner, _)
            | Type::Option(inner)
            | Type::Slice(inner)
            | Type::Ref(inner)
            | Type::MutableRef(inner) => pending.push((inner, true)),
            _ => {}
        }
    }
    false
}

/// Check the complete public record inventory. Recursive inline type
/// dependencies are forbidden even if no operation projects the field.
fn check_records(types: &mut Types<'_>) -> Check<()> {
    let records = types.records;
    let mut dependents = vec![Vec::new(); records.len()];
    let mut unresolved = vec![0; records.len()];
    let mut field_shapes = Vec::with_capacity(records.len());
    for (owner, record) in records.iter().enumerate() {
        let parameters = types
            .parameters(&record.type_parameters)
            .map_err(|error| format!("{}: {error}", record.name))?;
        if record.fields.is_empty() {
            return Err(format!(
                "logical record {} requires at least one field",
                record.name
            ));
        }
        let mut fields = BTreeSet::new();
        let mut pending = Vec::new();
        for field in &record.fields {
            if !fields.insert(field.name.as_str()) {
                return Err(format!(
                    "duplicate logical field {}.{}",
                    record.name, field.name
                ));
            }
            let ty = types
                .resolve(&field.ty, &parameters, 64)
                .map_err(|error| format!("{}.{}: {error}", record.name, field.name))?;
            pending.push(ty);
        }
        let mut visited = BTreeSet::new();
        let mut dependencies = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) {
                continue;
            }
            match &types.shapes[ty] {
                Shape::Record(record, arguments) => {
                    dependencies.insert(*record);
                    pending.extend(arguments);
                }
                Shape::Result(success, failure) => pending.extend([*success, *failure]),
                Shape::Option(inner) | Shape::Storage(inner) | Shape::Slice(inner, _) => {
                    pending.push(*inner)
                }
                _ => {}
            }
        }
        unresolved[owner] = dependencies.len();
        for dependency in dependencies {
            dependents[dependency].push(owner);
        }
        field_shapes.push(visited);
    }
    let mut ready: Vec<_> = unresolved
        .iter()
        .enumerate()
        .filter_map(|(record, &count)| (count == 0).then_some(record))
        .collect();
    while let Some(record) = ready.pop() {
        let mut constrained = BTreeSet::new();
        for &shape in &field_shapes[record] {
            match types.shapes[shape].clone() {
                Shape::Slice(..) => {
                    return Err("logical record fields cannot contain slice borrows".into());
                }
                Shape::Storage(element) => {
                    if !types.copyable_element(element)? {
                        return Err(format!(
                            "a field of {} has an invalid sequence element",
                            records[record].name
                        ));
                    }
                    if let Shape::Formal(index) = types.shapes[element] {
                        constrained.insert(index);
                    }
                }
                Shape::Record(dependency, arguments) => {
                    for index in types.storage_parameters[dependency].clone() {
                        let argument = arguments[index];
                        if !types.copyable_element(argument)? {
                            return Err(format!(
                                "a field of {} passes an inadmissible storage element to {}",
                                records[record].name, records[dependency].name,
                            ));
                        }
                        if let Shape::Formal(parameter) = types.shapes[argument] {
                            constrained.insert(parameter);
                        }
                    }
                }
                _ => {}
            }
        }
        types.storage_parameters[record] = constrained;
        for &dependent in &dependents[record] {
            unresolved[dependent] -= 1;
            if unresolved[dependent] == 0 {
                ready.push(dependent);
            }
        }
    }
    if let Some(record) = unresolved.iter().position(|&count| count != 0) {
        return Err(format!(
            "recursive inline logical type dependency from {}",
            records[record].name
        ));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Root {
    Parameter(usize),
    Result,
    Quantified,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Projection {
    Field(usize),
    Element,
    Payload { tag: usize, index: usize },
}

#[derive(Clone, PartialEq, Eq)]
struct Place {
    root: Root,
    projections: Vec<Projection>,
}

impl Place {
    fn project(mut self, projection: Projection) -> Self {
        self.projections.push(projection);
        self
    }
}

#[derive(Clone, Copy)]
struct Position {
    entry: bool,
    allow_storage_predicates: bool,
}

impl Position {
    fn term(self) -> Self {
        Self {
            allow_storage_predicates: false,
            ..self
        }
    }
}

enum Value {
    Integer,
    Boolean,
    Place(Place),
}

struct Checker<'a, 'types> {
    types: &'types mut Types<'a>,
    arguments: Vec<TypeId>,
    result: TypeId,
}

pub(super) struct Declarations<'a> {
    types: Types<'a>,
}

impl<'a> Declarations<'a> {
    pub(super) fn new(records: &'a [Record]) -> Check<Self> {
        let mut types = Types::new(records)?;
        check_records(&mut types)?;
        Ok(Self { types })
    }

    pub(super) fn check(&mut self, interface: &'a Function) -> Check<()> {
        check_interface(interface, &mut self.types)
    }
}

pub(super) fn needs_opaque_declarations(source: &Source) -> bool {
    source.contracts.iter().any(|contract| {
        !contract.opaque_types.is_empty()
            && (source.tagged_enums.iter().any(|enumeration| {
                enumeration.variants.iter().any(|variant| {
                    variant.payload.iter().any(|field| {
                        matches!(field, Type::Named(name) if contract.opaque_types.iter().any(|owner| owner.name == *name))
                    })
                })
            })
                || contract
                    .predicates
                    .iter()
                    .any(|model| matches!(&model.body, Expr::Name(name) if name == "abstract"))
                || contract
                    .lemmas
                    .iter()
                    .any(|lemma| matches!(lemma.proof, ModelLemmaProof::Provider)))
    })
}

pub(super) fn check_opaque_declarations(source: &Source) -> Check<()> {
    let [contract] = source.contracts.as_slice() else {
        return Err("logical opaque declarations require one owning contract".into());
    };
    if contract.functions.is_empty()
        || contract.functions.len() > 128
        || !source.records.is_empty()
        || !source.constants.is_empty()
        || !contract.enums.is_empty()
        || !contract.model_functions.is_empty()
        || contract.buffer_model.is_some()
    {
        return Err("unsupported companion declaration in an opaque contract".into());
    }
    let mut types = Types::new(&source.records)?;
    for (ordinal, owner) in contract.opaque_types.iter().enumerate() {
        if reserved_type_name(&owner.name)
            || types.opaque_names.insert(&owner.name, ordinal).is_some()
        {
            return Err(format!(
                "duplicate or reserved opaque declaration {}",
                owner.name
            ));
        }
    }
    for (ordinal, enumeration) in source.tagged_enums.iter().enumerate() {
        if reserved_type_name(&enumeration.name)
            || types.opaque_names.contains_key(enumeration.name.as_str())
            || types
                .tagged_names
                .insert(&enumeration.name, ordinal)
                .is_some()
            || enumeration.variants.is_empty()
            || enumeration.variants.len() >= 64
        {
            return Err(format!("invalid logical enum {}", enumeration.name));
        }
        let mut names = BTreeSet::new();
        let mut variants = Vec::new();
        for variant in &enumeration.variants {
            if !names.insert(variant.name.as_str())
                || variant.payload.len() >= usize::from(crate::ir::MAX_AGGREGATE_WORDS)
            {
                return Err(format!("invalid logical enum variant {}", variant.name));
            }
            let mut payload = Vec::new();
            for field in &variant.payload {
                let ty = types.resolve(field, &TypeParameters::new(), 64)?;
                if !matches!(
                    types.shapes[ty],
                    Shape::Opaque(_) | Shape::AllocationError | Shape::Scalar(Ty::Bool)
                ) && !matches!(types.shapes[ty], Shape::Scalar(ty) if ty.integer_bits().is_some())
                {
                    return Err(
                        "logical enum payload requires a scalar or an opaque nominal".into(),
                    );
                }
                payload.push(ty);
            }
            variants.push((variant.name.as_str(), payload));
        }
        types.tags.push(variants);
    }
    check_abstract_models(contract, &mut types)?;
    let mut names = BTreeSet::new();
    for operation in &contract.functions {
        if !operation.type_parameters.is_empty()
            || crate::elaborate::builtin(&operation.name)
            || !names.insert(operation.name.as_str())
            || types.abstract_models.contains_key(operation.name.as_str())
        {
            return Err(format!("invalid logical operation {}", operation.name));
        }
        check_interface(operation, &mut types)
            .map_err(|error| format!("{}.{}: {error}", contract.name, operation.name))?;
    }
    Ok(())
}

fn check_abstract_models<'a>(contract: &'a Contract, types: &mut Types<'a>) -> Check<()> {
    use crate::syntax::Parameter;
    let predicates = contract.predicates.iter().map(|model| {
        if matches!(&model.body, Expr::Name(name) if name == "abstract") {
            Ok((model.name.as_str(), model.params.as_slice(), false))
        } else {
            Err("logical opaque models require abstract predicates")
        }
    });
    let lemmas = contract.lemmas.iter().map(|lemma| {
        if matches!(lemma.proof, ModelLemmaProof::Provider) {
            Ok((lemma.name.as_str(), lemma.params.as_slice(), true))
        } else {
            Err("logical opaque declarations require provider lemmas")
        }
    });
    for model in predicates.chain(lemmas) {
        let (name, params, lemma) = model?;
        if super::proof_models::reserved(name)
            || types.abstract_models.contains_key(name)
            || params.is_empty()
            || params.len() > 8
        {
            return Err(format!("invalid abstract model {name}"));
        }
        let mut arguments = Vec::new();
        let mut names = BTreeSet::new();
        for Parameter { name, ty } in params {
            if super::proof_models::reserved(name) || !names.insert(name) {
                return Err(format!("invalid abstract model parameter {name}"));
            }
            let ty = types.resolve(ty, &TypeParameters::new(), 64)?;
            let owner = matches!(types.shapes[ty], Shape::OpaqueRef(_, false));
            let scalar =
                matches!(types.shapes[ty], Shape::Scalar(ty) if ty.integer_bits().is_some());
            if !owner && (arguments.is_empty() || !scalar) {
                return Err(
                    "abstract model requires an opaque first parameter and typed observations"
                        .into(),
                );
            }
            arguments.push(ty);
        }
        types.abstract_models.insert(name, (arguments, lemma));
    }
    types.model_clause = true;
    for lemma in &contract.lemmas {
        let (arguments, _) = types.abstract_models[lemma.name.as_str()].clone();
        let scope: Scope<'_> = lemma
            .params
            .iter()
            .enumerate()
            .map(|(index, param)| {
                (
                    param.name.as_str(),
                    Place {
                        root: Root::Parameter(index),
                        projections: Vec::new(),
                    },
                )
            })
            .collect();
        let result = types.intern(Shape::Scalar(Ty::Unit));
        let mut checker = Checker {
            types,
            arguments,
            result,
        };
        for clause in lemma.requires.iter().chain([&lemma.ensures]) {
            crate::proof_budget::source_depth(clause)?;
            checker
                .predicate(
                    clause,
                    &scope,
                    Position {
                        entry: true,
                        allow_storage_predicates: false,
                    },
                )
                .map_err(|error| format!("abstract lemma {}: {error}", lemma.name))?;
        }
    }
    types.model_clause = false;
    Ok(())
}

/// Reconstruct the types of a generic storage operation and all logical places
/// mentioned by its specification. This checks declaration well-formedness.
/// Provider correctness remains a separate judgement.
pub(crate) fn check<'a>(interface: &'a Function, records: &'a [Record]) -> Check<()> {
    Declarations::new(records)?.check(interface)
}

struct Signature<'a> {
    parameters: TypeParameters<'a>,
    scope: Scope<'a>,
    arguments: Vec<TypeId>,
    result: TypeId,
}

fn signature<'a>(function: &'a Function, types: &mut Types<'a>) -> Check<Signature<'a>> {
    if function.type_parameters.is_empty() && types.opaque_names.is_empty()
        || !function.imports.is_empty()
        || function.borrowed_result.is_some()
        || function.deterministic_bytes
        || function.params.len() > crate::ir::CALL_PARAMETER_LIMIT
    {
        return Err("signature is outside the logical storage contract profile".into());
    }
    let parameters = types.parameters(&function.type_parameters)?;
    types
        .formal_domains
        .clone_from(&function.type_parameter_domains);
    let mut scope = Scope::new();
    let mut arguments = Vec::new();
    for (index, parameter) in function.params.iter().enumerate() {
        let ty = types.resolve(&parameter.ty, &parameters, 64)?;
        types.validate_sequence_types(ty)?;
        if types.shapes[ty] == Shape::Scalar(Ty::Unit)
            || scope
                .insert(
                    parameter.name.as_str(),
                    Place {
                        root: Root::Parameter(index),
                        projections: Vec::new(),
                    },
                )
                .is_some()
        {
            return Err("invalid or duplicate logical parameter".into());
        }
        arguments.push(ty);
    }
    let result = types.resolve(&function.result, &parameters, 64)?;
    types.validate_sequence_types(result)?;
    if matches!(
        types.shapes[result],
        Shape::Slice(..) | Shape::OpaqueRef(..)
    ) {
        return Err("a logical result cannot return a slice borrow".into());
    }
    let mut effects = BTreeSet::new();
    for effect in &function.effects {
        let key = match effect {
            Effect::HostIo => (0, 0),
            Effect::Read(name) | Effect::Write(name) => {
                let Some(Place {
                    root: Root::Parameter(slot),
                    ..
                }) = scope.get(name.as_str())
                else {
                    return Err("a logical slice effect requires a declared parameter".into());
                };
                let write = matches!(effect, Effect::Write(_));
                let mutable = match types.shapes[arguments[*slot]] {
                    Shape::Slice(_, mutable) | Shape::OpaqueRef(_, mutable) => mutable,
                    _ => return Err("a logical borrow effect requires a borrowed parameter".into()),
                };
                if write && !mutable {
                    return Err("write effect requires a mutable logical slice".into());
                }
                (if write { 2 } else { 1 }, *slot)
            }
            _ => return Err("effect is outside the logical storage contract profile".into()),
        };
        if !effects.insert(key) {
            return Err("duplicate logical signature effect".into());
        }
    }
    Ok(Signature {
        parameters,
        scope,
        arguments,
        result,
    })
}

fn check_interface<'a>(interface: &'a Function, types: &mut Types<'a>) -> Check<()> {
    if interface.body.is_some() {
        return Err("signature is outside the logical storage contract profile".into());
    }
    let Signature {
        mut scope,
        arguments,
        result,
        ..
    } = signature(interface, types)?;
    let mut checker = Checker {
        types,
        arguments,
        result,
    };
    checker.specification(interface, &mut scope)
}

impl Checker<'_, '_> {
    fn specification(&mut self, function: &Function, scope: &mut Scope<'_>) -> Check<()> {
        for clause in &function.requires {
            crate::proof_budget::source_depth(clause)?;
            self.predicate(
                clause,
                scope,
                Position {
                    entry: true,
                    allow_storage_predicates: false,
                },
            )?;
        }
        if let Some(clause) = &function.ensures {
            if scope
                .insert(
                    "result",
                    Place {
                        root: Root::Result,
                        projections: Vec::new(),
                    },
                )
                .is_some()
            {
                return Err("result is reserved in a postcondition".into());
            }
            crate::proof_budget::source_depth(clause)?;
            self.predicate(
                clause,
                scope,
                Position {
                    entry: false,
                    allow_storage_predicates: true,
                },
            )?;
        }
        Ok(())
    }

    fn place_type(&mut self, place: &Place) -> Check<TypeId> {
        let mut ty = match place.root {
            Root::Parameter(index) => self.arguments[index],
            Root::Result => self.result,
            Root::Quantified => self.types.intern(Shape::Scalar(Ty::Unsigned(64))),
        };
        for projection in &place.projections {
            ty = match *projection {
                Projection::Field(ordinal) => self.types.field(ty, ordinal)?,
                Projection::Element => self
                    .types
                    .sequence_element(ty)
                    .ok_or("index projection requires a logical sequence")?,
                Projection::Payload { tag, index } => *self
                    .types
                    .variants(ty)?
                    .get(tag)
                    .and_then(|(_, fields)| fields.get(index))
                    .ok_or("unknown logical variant payload")?,
            };
        }
        Ok(ty)
    }

    fn boolean(&mut self, value: &Value) -> Check<bool> {
        Ok(match value {
            Value::Boolean => true,
            Value::Integer => false,
            Value::Place(place) => {
                let ty = self.place_type(place)?;
                self.types.shapes[ty] == Shape::Scalar(Ty::Bool)
            }
        })
    }

    fn integer(&mut self, value: &Value) -> Check<bool> {
        Ok(match value {
            Value::Integer => true,
            Value::Boolean => false,
            Value::Place(place) => {
                let ty = self.place_type(place)?;
                matches!(self.types.shapes[ty], Shape::Scalar(ty) if ty.integer_bits().is_some())
                    || self.types.formal_integer(ty)
            }
        })
    }

    fn predicate(&mut self, expression: &Expr, scope: &Scope<'_>, at: Position) -> Check<()> {
        let value = self.expression(expression, scope, at)?;
        self.boolean(&value)?
            .then_some(())
            .ok_or_else(|| "expected a logical predicate".into())
    }

    fn number(&mut self, expression: &Expr, scope: &Scope<'_>, at: Position) -> Check<()> {
        let value = self.expression(expression, scope, at.term())?;
        self.integer(&value)?
            .then_some(())
            .ok_or_else(|| "expected a mathematical integer".into())
    }

    fn place(&mut self, expression: &Expr, scope: &Scope<'_>, at: Position) -> Check<Place> {
        match self.expression(expression, scope, at.term())? {
            Value::Place(place) => Ok(place),
            _ => Err("expected a named logical place or field".into()),
        }
    }

    fn element(&mut self, expression: &Expr, scope: &Scope<'_>, at: Position) -> Check<TypeId> {
        let place = self.place(expression, scope, at)?;
        let ty = self.place_type(&place)?;
        let Shape::Storage(element) = self.types.shapes[ty] else {
            return Err("expected a logical storage owner".into());
        };
        Ok(element)
    }

    fn expression(&mut self, expression: &Expr, scope: &Scope<'_>, at: Position) -> Check<Value> {
        Ok(match expression {
            Expr::Bool(_) => Value::Boolean,
            Expr::Number(_) => Value::Integer,
            Expr::Name(name) => {
                let place = scope
                    .get(name.as_str())
                    .ok_or_else(|| format!("unknown logical name {name}"))?;
                if at.entry && place.root == Root::Result {
                    return Err("a result or its payload has no value at function entry".into());
                }
                Value::Place(place.clone())
            }
            Expr::Length(base) => {
                let base = self.place(base, scope, at)?;
                let ty = self.place_type(&base)?;
                self.types
                    .sequence_element(ty)
                    .ok_or("length requires a logical sequence")?;
                Value::Integer
            }
            Expr::Index(base, index) => {
                let base = self.place(base, scope, at)?;
                let ty = self.place_type(&base)?;
                self.types
                    .sequence_element(ty)
                    .ok_or("indexing requires a logical sequence")?;
                self.number(index, scope, at)?;
                Value::Place(base.project(Projection::Element))
            }
            Expr::Field(base, field) => {
                let place = self.place(base, scope, at)?;
                let ty = self.place_type(&place)?;
                if matches!(self.types.shapes[ty], Shape::Storage(_)) && field == "capacity" {
                    return Ok(Value::Integer);
                }
                let Shape::Record(record, _) = self.types.shapes[ty] else {
                    return Err(format!("{field} is not a logical storage or record field"));
                };
                let fields = &self.types.records[record].fields;
                let mut matches = fields
                    .iter()
                    .enumerate()
                    .filter(|(_, declaration)| declaration.name == *field);
                let (ordinal, _) = matches
                    .next()
                    .ok_or_else(|| format!("unknown logical field {field}"))?;
                if matches.next().is_some() {
                    return Err(format!("duplicate logical field {field}"));
                }
                Value::Place(place.project(Projection::Field(ordinal)))
            }
            Expr::Negate(value) => {
                self.number(value, scope, at)?;
                Value::Integer
            }
            Expr::Binary(operator, left, right, _) => match operator {
                Op::And | Op::Or => {
                    let at = if *operator == Op::And { at } else { at.term() };
                    self.predicate(left, scope, at)?;
                    self.predicate(right, scope, at)?;
                    Value::Boolean
                }
                Op::Equal | Op::NotEqual => {
                    let left = self.expression(left, scope, at.term())?;
                    let right = self.expression(right, scope, at.term())?;
                    if let (Value::Place(a), Value::Place(b)) = (&left, &right) {
                        let first = self.place_type(a)?;
                        let second = self.place_type(b)?;
                        if (matches!(self.types.shapes[first], Shape::Formal(_))
                            || matches!(self.types.shapes[second], Shape::Formal(_)))
                            && first != second
                        {
                            return Err(
                                "logical generic equality requires the same formal binder".into()
                            );
                        }
                    }
                    if !(self.boolean(&left)? && self.boolean(&right)?
                        || self.integer(&left)? && self.integer(&right)?)
                    {
                        return Err("logical equality requires Boolean or integer operands, including a declared Integer bound on formals".into());
                    }
                    Value::Boolean
                }
                Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Less
                | Op::LessEqual
                | Op::Greater
                | Op::GreaterEqual => {
                    self.number(left, scope, at)?;
                    self.number(right, scope, at)?;
                    if matches!(operator, Op::Add | Op::Subtract | Op::Multiply) {
                        Value::Integer
                    } else {
                        Value::Boolean
                    }
                }
                _ => return Err("operator is outside the logical storage contract profile".into()),
            },
            Expr::If {
                condition,
                then_block,
                else_block: Some(else_block),
            } => {
                self.predicate(condition, scope, at.term())?;
                self.predicate(tail(then_block)?, scope, at)?;
                self.predicate(tail(else_block)?, scope, at)?;
                Value::Boolean
            }
            Expr::Match { value, arms } => {
                self.match_result(value, arms, scope, at)?;
                Value::Boolean
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() => {
                let [name] = path.as_slice() else {
                    return Err("a logical storage predicate requires an unqualified name".into());
                };
                self.call(name, args, scope, at)?
            }
            _ => return Err("clause is outside the logical storage contract profile".into()),
        })
    }

    fn match_result(
        &mut self,
        value: &Expr,
        arms: &[(Pattern, Block)],
        scope: &Scope<'_>,
        at: Position,
    ) -> Check<()> {
        let place = self.place(value, scope, at)?;
        if place.root != Root::Result {
            return Err("logical match must inspect a result or result payload".into());
        }
        let ty = self.place_type(&place)?;
        let variants = self.types.variants(ty)?;
        let mut seen = BTreeSet::new();
        for (pattern, body) in arms {
            let (case, bindings) = pattern.parts();
            let (tag, (_, fields)) = variants
                .iter()
                .enumerate()
                .find(|(_, (name, _))| *name == case)
                .ok_or_else(|| format!("unknown result variant {case}"))?;
            if fields.len() != bindings.len() || !seen.insert(tag) {
                return Err(format!("wrong payload arity or duplicate case for {case}"));
            }
            let mut names = BTreeSet::new();
            let mut arm = scope.clone();
            for (index, name) in bindings.into_iter().enumerate() {
                if let Some(name) = name {
                    if !names.insert(name) {
                        return Err(format!("duplicate result binder {name}"));
                    }
                    arm.insert(
                        name,
                        place.clone().project(Projection::Payload { tag, index }),
                    );
                }
            }
            self.predicate(tail(body)?, &arm, at)?;
        }
        if seen.len() != variants.len() {
            return Err("logical match must cover every result case".into());
        }
        Ok(())
    }

    fn mutable_slice_parameter(&mut self, name: &str, scope: &Scope<'_>) -> Check<TypeId> {
        let place = scope.get(name).ok_or("unknown logical frame parameter")?;
        let ty = self.place_type(place)?;
        match self.types.shapes[ty] {
            Shape::Slice(element, true)
                if matches!(place.root, Root::Parameter(_)) && place.projections.is_empty() =>
            {
                Ok(element)
            }
            _ => Err("logical frame requires a mutable slice parameter".into()),
        }
    }

    fn call(&mut self, name: &str, args: &[Expr], scope: &Scope<'_>, at: Position) -> Check<Value> {
        if let Some((parameters, lemma)) = self.types.abstract_models.get(name).cloned() {
            if lemma || parameters.len() != args.len() {
                return Err(format!("invalid use of abstract model predicate {name}"));
            }
            for (expected, expression) in parameters.into_iter().zip(args) {
                let value = self.expression(expression, scope, at.term())?;
                let actual = if let Value::Place(place) = &value {
                    Some(self.place_type(place)?)
                } else {
                    None
                };
                let accepted = match self.types.shapes[expected] {
                    Shape::OpaqueRef(owner, false) => {
                        actual == Some(expected) || actual == Some(owner)
                    }
                    Shape::Scalar(ty) if ty.integer_bits().is_some() => {
                        actual.map_or(matches!(value, Value::Integer), |actual| actual == expected)
                    }
                    _ => false,
                };
                if !accepted {
                    return Err(format!(
                        "argument type does not match abstract model predicate {name}"
                    ));
                }
            }
            return Ok(Value::Boolean);
        }
        match (name, args) {
            ("old", [value]) => {
                if self.types.model_clause {
                    return Err("old belongs at the use site of a model".into());
                }
                return self.expression(
                    value,
                    scope,
                    Position {
                        entry: true,
                        allow_storage_predicates: false,
                    },
                );
            }
            ("to_natural", [value]) => {
                self.number(value, scope, at)?;
                return Ok(Value::Integer);
            }
            ("storage_element_bytes", [storage]) => {
                if !matches!(storage, Expr::Name(_) | Expr::Field(..)) {
                    return Err(
                        "storage_element_bytes requires a named storage place or field".into(),
                    );
                }
                self.element(storage, scope, at)?;
                return Ok(Value::Integer);
            }
            ("forall" | "exists", [Expr::Name(binder), extent, predicate, rest @ ..])
                if (name == "forall" && rest.is_empty())
                    || (name == "exists" && rest.len() <= 1) =>
            {
                if scope.contains_key(binder.as_str())
                    || reserved_type_name(binder)
                    || matches!(
                        binder.as_str(),
                        "result"
                            | "old"
                            | "forall"
                            | "exists"
                            | "instantiate"
                            | "to_natural"
                            | "same_elements"
                            | "same_elements_range"
                            | "same_elements_except"
                            | "unchanged"
                            | "_"
                    )
                {
                    return Err("bounded logical index requires a fresh binder".into());
                }
                self.number(extent, scope, at)?;
                if let Some(witness) = rest.first() {
                    self.number(witness, scope, at)?;
                }
                let mut body = scope.clone();
                body.insert(
                    binder,
                    Place {
                        root: Root::Quantified,
                        projections: Vec::new(),
                    },
                );
                self.predicate(predicate, &body, at.term())?;
            }
            _ if !at.allow_storage_predicates => {
                return Err(format!(
                    "{name} requires a positive postcondition in a logical storage contract"
                ));
            }
            ("unchanged" | "same_elements_except", [Expr::Name(parameter), indices @ ..])
                if (name == "unchanged" && indices.is_empty())
                    || (name == "same_elements_except" && (1..=2).contains(&indices.len())) =>
            {
                self.mutable_slice_parameter(parameter, scope)?;
                for index in indices {
                    self.number(index, scope, at)?;
                }
            }
            ("permuted_pairs" | "permuted_elements", arguments) => {
                let (keys, values) = match (name, arguments) {
                    ("permuted_pairs", [Expr::Name(keys), Expr::Name(values)]) => {
                        (Some(keys), values)
                    }
                    ("permuted_elements", [Expr::Name(values)]) => (None, values),
                    _ => return Err("permutation requires named mutable slice parameters".into()),
                };
                if let Some(keys) = keys {
                    let ty = self.mutable_slice_parameter(keys, scope)?;
                    if self.types.shapes[ty] != Shape::Scalar(Ty::Unsigned(64)) {
                        return Err("paired permutation requires UInt64 keys".into());
                    }
                }
                let element = self.mutable_slice_parameter(values, scope)?;
                if !self.types.permutation_payload(element)? {
                    return Err("permutation requires an unsigned or flat integer payload".into());
                }
            }
            ("same_elements" | "same_allocation", [left, right]) => {
                if self.element(left, scope, at)? != self.element(right, scope, at)? {
                    return Err(format!("{name} requires equal storage element types"));
                }
            }
            ("same_elements_range", [left, right, start, count]) => {
                if self.element(left, scope, at)? != self.element(right, scope, at)? {
                    return Err("same_elements_range requires equal storage element types".into());
                }
                self.number(start, scope, at)?;
                self.number(count, scope, at)?;
            }
            ("stored_element", [owner, index, value]) => {
                let element = self.element(owner, scope, at)?;
                let place = self.place(value, scope, at)?;
                if self.place_type(&place)? != element {
                    return Err(
                        "stored_element value does not match the storage element type".into(),
                    );
                }
                self.number(index, scope, at)?;
            }
            ("same_element_value", [left, right]) => {
                let left = self.place(left, scope, at)?;
                let right = self.place(right, scope, at)?;
                let ty = self.place_type(&left)?;
                if ty != self.place_type(&right)? || !self.types.copyable_element(ty)? {
                    return Err("same_element_value requires equal storage element types".into());
                }
            }
            ("allocation_rejected", [reason, bytes @ ..]) if bytes.len() <= 1 => {
                if !matches!(reason, Expr::Name(_) | Expr::Field(..)) {
                    return Err("allocation_rejected requires a named error or field".into());
                }
                let place = self.place(reason, scope, at)?;
                let ty = self.place_type(&place)?;
                if self.types.shapes[ty] != Shape::AllocationError {
                    return Err("allocation_rejected requires AllocationError".into());
                }
                if let Some(bytes) = bytes.first() {
                    self.number(bytes, scope, at)?;
                }
            }
            _ => return Err(format!("unsupported logical storage predicate {name}")),
        }
        Ok(Value::Boolean)
    }
}

fn tail(body: &Block) -> Check<&Expr> {
    body.tail
        .as_deref()
        .filter(|_| body.statements.is_empty())
        .ok_or_else(|| "logical clause arm must contain a single expression".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    const VEC: &str = include_str!("../../library/collections/vec/vec.truss");

    fn check_vec(source: &str) -> Check<()> {
        let source = crate::parser::parse_source(source)?;
        let [contract] = source.contracts.as_slice() else {
            return Err("expected one Vec contract".into());
        };
        assert_eq!(contract.functions.len(), 5);
        crate::elaborate::check_contract_declarations(&source, false)
            .map(|_| ())
            .map_err(String::from)
    }

    #[test]
    fn checks_all_vec_clauses_before_an_element_layout_exists() {
        check_vec(VEC).unwrap();
        let nested = format!("{VEC}\nrecord Nested<T> {{ failure: PushFailure<T> }}\n");
        check_vec(&nested).unwrap();
        let invalid = format!("{nested}\nrecord Unused<T> {{ invalid: Nested<Bool> }}\n");
        let error = check_vec(&invalid).unwrap_err();
        assert!(
            error.contains("inadmissible storage element to Nested"),
            "{error}"
        );
        for (present, replacement, error) in [
            (
                "original: Storage<Element>",
                "original: Storage<UInt8>",
                "requires equal storage element types",
            ),
            (
                "same_elements(grown, old(vector))",
                "same_elements(old(grown), old(vector))",
                "result or its payload has no value at function entry",
            ),
            (
                "Error(reason) => allocation_rejected(reason),",
                "",
                "must cover every result case",
            ),
            (
                "match failure.reason { SizeOverflow",
                "match failure.original { SizeOverflow",
                "requires a tagged result or payload field",
            ),
            (
                "stored_element(ready, old(vector.len), old(incoming))",
                "stored_element(ready, old(vector.len), ready)",
                "value does not match the storage element type",
            ),
            (
                "failure.original.capacity",
                "failure.unknown.capacity",
                "unknown logical field unknown",
            ),
            (
                "same_elements(grown, old(vector))\n                and",
                "same_elements(grown, old(vector))\n                or",
                "requires a positive postcondition",
            ),
        ] {
            let invalid = VEC.replacen(present, replacement, 1);
            assert_ne!(invalid, VEC);
            let diagnostic = check_vec(&invalid).unwrap_err();
            assert!(diagnostic.contains(error), "expected {error}: {diagnostic}");
        }
        for (declaration, error) in [
            (
                "record GrowthFailure<Unused> { value: Unused }",
                "duplicate or reserved logical record GrowthFailure",
            ),
            (
                "record Unused<T> { item: T, item: T }",
                "duplicate logical field Unused.item",
            ),
            (
                "record Unused<T> { item: Typo }",
                "unknown logical type Typo",
            ),
            (
                "record Unused<T> { child: &T }",
                "logical borrow requires a slice or an opaque nominal",
            ),
            (
                "record Unused<T> { child: Option<Unused<T>> }",
                "recursive inline logical type dependency",
            ),
            (
                "record Unused<T> { unused: PushFailure<Bool> }",
                "inadmissible storage element",
            ),
        ] {
            let invalid = format!("{VEC}\n{declaration}\n");
            let diagnostic = check_vec(&invalid).unwrap_err();
            assert!(diagnostic.contains(error), "expected {error}: {diagnostic}");
        }
    }
}

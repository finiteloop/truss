// Copyright Bret Taylor

//! Layout-free projection of bounded owner products into the affine checker.
//! Formal integer cells carry equality identities. The projection admits no
//! arithmetic, ordering, literals, or casts on those identities.

use super::{
    Check, Judgment, Key, OUTSIDE, generic, reconstruct_with_entry_fields, subject_for_judgments,
};
use crate::{
    elaborate::{index_bounds, integer_type},
    ir::{self, Binary, Callee, Element, ExprKind, Stmt, Ty},
    proof::{
        Comparison, FunctionProof, Predicate, PrefixProjection, PrefixRhs, PrefixSpec,
        ProofStorage, Term,
    },
    proof_budget,
    syntax::{self, Expr, GenericDomain, Op, Pattern, Statement, Type},
};
use std::collections::{BTreeMap, BTreeSet};
use truss::digest::Digest;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Scalar(Ty),
    Formal(usize),
    Row(usize, u8),
    Owner(usize, u8),
    View(usize, u8, bool),
    Popped(usize, u8),
    Product(usize, u8),
    Tagged(usize, u8),
    AllocationError,
}

const UNIT: Role = Role::Scalar(Ty::Unit);
const BOOL: Role = Role::Scalar(Ty::Bool);
const WORD: Role = Role::Scalar(Ty::Unsigned(64));
const ALLOCATION_ERROR: usize = usize::MAX / 2 - 1;

#[derive(Clone, Copy)]
pub(crate) enum StorageMotion {
    Reserve,
    Grow,
}

pub(crate) struct ImportedReserve<'a> {
    pub(crate) alias: &'a str,
    pub(crate) motion: StorageMotion,
    pub(crate) declaration: &'a syntax::Function,
    pub(crate) records: &'a [syntax::Record],
}

impl Role {
    fn ty(self) -> Ty {
        match self {
            Self::Scalar(ty) => ty,
            Self::Formal(_) => Ty::Signed(64),
            Self::AllocationError => Ty::Aggregate {
                id: ALLOCATION_ERROR,
                words: 1,
            },
            Self::Row(id, words) | Self::Product(id, words) | Self::Tagged(id, words) => {
                Ty::Aggregate { id, words }
            }
            Self::Owner(id, words) => Ty::Storage {
                element: Element::Record { id, words },
            },
            Self::View(id, words, mutable) => Ty::Slice {
                element: Element::Record { id, words },
                mutable,
            },
            Self::Popped(id, words) => Ty::Aggregate {
                id: usize::MAX - id,
                words: words + 1,
            },
        }
    }

    fn element(self) -> Check<Element> {
        if let Self::Owner(id, words) = self {
            Ok(Element::Record { id, words })
        } else {
            Err(OUTSIDE.into())
        }
    }

    fn cell(self) -> bool {
        matches!(
            self,
            Self::Formal(_)
                | Self::AllocationError
                | Self::Scalar(Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_))
        )
    }
}

#[derive(Clone)]
struct Field {
    name: String,
    offset: usize,
    role: Role,
}

struct Shape<'a> {
    declaration: &'a syntax::Record,
    arguments: Vec<Role>,
    fields: Vec<Field>,
    role: Role,
}

struct Layouts<'a> {
    declarations: &'a [syntax::Record],
    shapes: Vec<Shape<'a>>,
    variants: Vec<[Role; 2]>,
}

type Binders<'a> = BTreeMap<&'a str, Role>;
type Scope<'a> = BTreeMap<&'a str, (usize, Option<usize>, Role)>;

fn formal_binders(member: &syntax::Function) -> Check<Binders<'_>> {
    let types = &member.type_parameters;
    if types.is_empty()
        || types.len() > 8
        || types.len() != member.type_parameter_domains.len()
        || member.type_parameter_domains.iter().any(|domain| {
            !matches!(
                domain,
                Some(GenericDomain::Integer | GenericDomain::UnsignedInteger)
            )
        })
    {
        return Err(OUTSIDE.into());
    }
    let names: Binders<'_> = types
        .iter()
        .enumerate()
        .map(|(slot, name)| (name.as_str(), Role::Formal(slot)))
        .collect();
    if names.len() != types.len()
        || names.keys().any(|name| {
            matches!(*name, "Storage" | "Slice" | "result")
                || crate::elaborate::builtin(name)
                || integer_type(name).is_some()
        })
    {
        return Err(OUTSIDE.into());
    }
    Ok(names)
}

impl Layouts<'_> {
    fn lower(&mut self, ty: &Type, binders: &Binders<'_>, depth: usize) -> Check<Role> {
        if depth >= 12 {
            return Err(OUTSIDE.into());
        }
        let (name, arguments) = match ty {
            Type::Ref(inner) | Type::MutableRef(inner) => {
                let Type::Slice(element) = inner.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let Role::Row(id, words) = self.lower(element, binders, depth + 1)? else {
                    return Err(OUTSIDE.into());
                };
                return Ok(Role::View(id, words, matches!(ty, Type::MutableRef(_))));
            }
            Type::Result(ok, error) => {
                let variants = [
                    self.lower(ok, binders, depth + 1)?,
                    self.lower(error, binders, depth + 1)?,
                ];
                if variants
                    .iter()
                    .any(|role| !matches!(role, Role::Product(..) | Role::Owner(..)))
                    && !matches!(variants, [Role::Owner(..), Role::AllocationError])
                {
                    return Err(OUTSIDE.into());
                }
                let words = 1 + variants
                    .iter()
                    .map(|role| role.ty().words())
                    .max()
                    .ok_or(OUTSIDE)?;
                if words > 15 {
                    return Err(OUTSIDE.into());
                }
                let index = if let Some(index) = self
                    .variants
                    .iter()
                    .position(|candidate| *candidate == variants)
                {
                    index
                } else {
                    let index = self.variants.len();
                    self.variants.push(variants);
                    index
                };
                return Ok(Role::Tagged(Self::tagged_id(index), words as u8));
            }
            Type::Unit => return Ok(UNIT),
            Type::Bool => return Ok(BOOL),
            Type::UInt8 => return Ok(Role::Scalar(Ty::Unsigned(8))),
            Type::UInt16 => return Ok(Role::Scalar(Ty::Unsigned(16))),
            Type::UnsignedWord => return Ok(WORD),
            Type::Application(head, args) => {
                let Type::Named(name) = head.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                (name.as_str(), args.as_slice())
            }
            Type::Named(name) => {
                if let Some(&role) = binders.get(name.as_str()) {
                    return Ok(role);
                }
                if name == "AllocationError" {
                    return Ok(Role::AllocationError);
                }
                if name == "Bool" {
                    return Ok(BOOL);
                }
                if let Some(ty) = integer_type(name) {
                    return Ok(Role::Scalar(ty));
                }
                (name.as_str(), &[][..])
            }
            _ => return Err(OUTSIDE.into()),
        };
        if name == "Storage" {
            let [inner] = arguments else {
                return Err(OUTSIDE.into());
            };
            let Role::Row(id, words) = self.lower(inner, binders, depth + 1)? else {
                return Err(OUTSIDE.into());
            };
            return Ok(Role::Owner(id, words));
        }
        let declaration = self
            .declarations
            .iter()
            .find(|record| record.name == name)
            .ok_or(OUTSIDE)?;
        if declaration.type_parameters.len() != arguments.len() || declaration.fields.is_empty() {
            return Err(OUTSIDE.into());
        }
        let arguments = arguments
            .iter()
            .map(|ty| self.lower(ty, binders, depth + 1))
            .collect::<Check<Vec<_>>>()?;
        if arguments
            .iter()
            .any(|argument| !argument.cell() && !matches!(argument, Role::Row(..)))
        {
            return Err(OUTSIDE.into());
        }
        if let Some(shape) = self.shapes.iter().find(|shape| {
            std::ptr::eq(shape.declaration, declaration) && shape.arguments == arguments
        }) {
            return Ok(shape.role);
        }
        let formals = declaration
            .type_parameters
            .iter()
            .map(String::as_str)
            .zip(arguments.iter().copied())
            .collect();
        let mut fields = Vec::new();
        let mut offset = 0;
        for member in &declaration.fields {
            let role = self.lower(&member.ty, &formals, depth + 1)?;
            if !role.cell() && !matches!(role, Role::Owner(..))
                || fields.iter().any(|field: &Field| field.name == member.name)
            {
                return Err(OUTSIDE.into());
            }
            fields.push(Field {
                name: member.name.clone(),
                offset,
                role,
            });
            offset += role.ty().words();
        }
        let id = self.shapes.len();
        let role = if fields
            .iter()
            .any(|field| matches!(field.role, Role::Owner(..)))
        {
            if offset > 15 {
                return Err(OUTSIDE.into());
            }
            Role::Product(id, offset as u8)
        } else {
            if offset > 8 {
                return Err(OUTSIDE.into());
            }
            Role::Row(id, offset as u8)
        };
        self.shapes.push(Shape {
            declaration,
            arguments,
            fields,
            role,
        });
        Ok(role)
    }

    fn tagged_id(index: usize) -> usize {
        usize::MAX / 2 + index
    }

    fn branches(&self, ty: Role) -> Check<[Role; 2]> {
        let Role::Tagged(id, _) = ty else {
            return Err(OUTSIDE.into());
        };
        self.variants
            .get(id - Self::tagged_id(0))
            .copied()
            .ok_or_else(|| OUTSIDE.into())
    }

    fn field(&self, ty: Role, name: &str) -> Check<&Field> {
        let id = match ty {
            Role::Owner(id, _) | Role::Row(id, _) | Role::Product(id, _) | Role::View(id, _, _) => {
                id
            }
            _ => return Err(OUTSIDE.into()),
        };
        self.shapes[id]
            .fields
            .iter()
            .find(|field| field.name == name)
            .ok_or_else(|| OUTSIDE.into())
    }

    fn program(&self) -> ir::Program {
        let mut program = ir::Program::default();
        program.payload_free_enums.insert(ALLOCATION_ERROR, 2);
        for (id, shape) in self.shapes.iter().enumerate() {
            let entries: Vec<_> = shape
                .fields
                .iter()
                .map(|field| (field.offset, field.role.ty()))
                .collect();
            match shape.role {
                Role::Row(_, words) => {
                    let copied: Vec<_> = entries.iter().map(|&(_, ty)| ty).collect();
                    program.flat_scalar_records.insert(id, copied);
                    program.direct_record_fields.insert(id, entries.clone());
                    if words < 8 {
                        // This is the exact proof-core Option variant, not a native specialization.
                        let option_id = usize::MAX - id;
                        program.flat_scalar_variants.insert(
                            option_id,
                            vec![
                                vec![],
                                entries
                                    .into_iter()
                                    .map(|(offset, ty)| (offset + 1, ty))
                                    .collect(),
                            ],
                        );
                    }
                }
                Role::Product(_, words) => {
                    program.owned_aggregates.insert(
                        id,
                        ir::OwnedAggregate {
                            words,
                            fields: ir::OwnedFields::Record(entries),
                        },
                    );
                }
                _ => unreachable!(),
            }
        }
        for (ordinal, alternatives) in self.variants.iter().enumerate() {
            let payloads: Vec<_> = alternatives.iter().map(|role| role.ty()).collect();
            let width = 1 + payloads.iter().map(|ty| ty.words()).max().unwrap_or(0);
            program.owned_aggregates.insert(
                Self::tagged_id(ordinal),
                ir::OwnedAggregate {
                    words: width as u8,
                    fields: ir::OwnedFields::Tagged(
                        payloads.into_iter().map(|ty| vec![(1, ty)]).collect(),
                    ),
                },
            );
        }
        program
    }
}

#[derive(Clone, Copy)]
struct Place {
    local: usize,
    offset: Option<usize>,
    role: Role,
    old: bool,
}

impl Place {
    fn owner(self) -> Check<ProofStorage> {
        self.role.element()?;
        Ok(ProofStorage {
            local: self.local,
            offset: self.offset,
            old: self.old,
        })
    }

    fn logical(self, offset: usize, role: Role) -> Term {
        let term = if self.offset.is_some() || offset != 0 {
            Term::Field {
                local: self.local,
                offset: self.offset.unwrap_or(0) + offset,
                ty: role.ty(),
            }
        } else {
            Term::Local(self.local)
        };
        if self.old {
            Term::Old(Box::new(term))
        } else {
            term
        }
    }
}

struct Projector<'a> {
    layouts: Layouts<'a>,
    declarations: &'a [syntax::Function],
    public_declarations: usize,
    imports: &'a [ImportedReserve<'a>],
    local_helpers: &'a BTreeMap<&'a str, (&'a syntax::Function, &'a ir::Function)>,
    constants: crate::constants::Values<'a>,
    host_io: bool,
    private_contract: bool,
    result: Role,
    local_product: Option<Role>,
    whole_product: Option<usize>,
    locals: Vec<Ty>,
    mutable: Vec<usize>,
    calls: Vec<generic::Call>,
    dependencies: BTreeSet<usize>,
}

fn scoped<'a>(member: &'a syntax::Function, parameters: &[Role]) -> Check<Scope<'a>> {
    let states: Scope<'a> = member
        .params
        .iter()
        .zip(parameters)
        .enumerate()
        .map(|(id, (param, &role))| (param.name.as_str(), (id, None, role)))
        .collect();
    if states.len() != parameters.len() || states.contains_key("result") {
        return Err(OUTSIDE.into());
    }
    Ok(states)
}

fn check_type(actual: Role, expected: Role) -> Check<()> {
    if actual == expected {
        Ok(())
    } else {
        Err(OUTSIDE.into())
    }
}

fn unary<'a>(expression: &'a Expr, name: &str) -> Option<&'a Expr> {
    let Expr::Call {
        path,
        args,
        type_arguments,
        ..
    } = expression
    else {
        return None;
    };
    let [value] = args.as_slice() else {
        return None;
    };
    (path.as_slice() == [name] && type_arguments.is_empty()).then_some(value)
}

impl Projector<'_> {
    fn place(&self, value: &Expr, scope: &Scope<'_>) -> Check<Place> {
        match value {
            Expr::Name(name) => {
                let &(local, offset, role) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                Ok(Place {
                    local,
                    offset,
                    role,
                    old: false,
                })
            }
            Expr::Field(base, name) => {
                let base = self.place(base, scope)?;
                let cell = self.layouts.field(base.role, name)?;
                Ok(Place {
                    offset: Some(base.offset.unwrap_or(0) + cell.offset),
                    role: cell.role,
                    ..base
                })
            }
            source if unary(source, "old").is_some() => {
                let place = self.place(unary(source, "old").ok_or(OUTSIDE)?, scope)?;
                Ok(Place { old: true, ..place })
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn term(
        &self,
        source: &Expr,
        scope: &Scope<'_>,
        binder: Option<(&str, &Term)>,
    ) -> Check<(Term, Role)> {
        let extent = |owner: Place, capacity: bool| {
            if !matches!(owner.role, Role::Owner(..) | Role::View(..)) {
                return Err(OUTSIDE.into());
            }
            if owner.offset.is_some() {
                return Ok((owner.logical(if capacity { 2 } else { 1 }, WORD), WORD));
            }
            let term = if capacity {
                Term::StorageCapacity(owner.local)
            } else {
                Term::Length(owner.local)
            };
            Ok((
                if owner.old {
                    Term::Old(Box::new(term))
                } else {
                    term
                },
                WORD,
            ))
        };
        match source {
            Expr::Number(value) => Ok((Term::Constant(i128::from(*value)), WORD)),
            Expr::Name(name) if binder.is_some_and(|(binder, _)| name == binder) => {
                Ok((binder.ok_or(OUTSIDE)?.1.clone(), WORD))
            }
            Expr::Name(name) if self.private_contract && !scope.contains_key(name.as_str()) => {
                let constant = self.constants.get(name.as_str()).ok_or(OUTSIDE)?;
                if constant.ty != WORD.ty() {
                    return Err(OUTSIDE.into());
                }
                Ok((Term::Constant(i128::from(constant.bits)), WORD))
            }
            Expr::Length(owner) => extent(self.place(owner, scope)?, false),
            Expr::Field(owner, name)
                if name == "capacity"
                    && self
                        .place(owner, scope)
                        .is_ok_and(|p| matches!(p.role, Role::Owner(..))) =>
            {
                extent(self.place(owner, scope)?, true)
            }
            Expr::Field(indexed, field) if matches!(indexed.as_ref(), Expr::Index(..)) => {
                let Expr::Index(base, index) = indexed.as_ref() else {
                    unreachable!()
                };
                let place = self.place(base, scope)?;
                let (id, words) = match place.role {
                    Role::Owner(id, words) | Role::View(id, words, _) => (id, words),
                    _ => return Err(OUTSIDE.into()),
                };
                let selected = self.layouts.field(place.role, field)?;
                let (index, ty) = self.term(index, scope, binder)?;
                check_type(ty, WORD)?;
                let read = Term::RecordIndex {
                    local: place.local,
                    storage_offset: place.offset,
                    index: Box::new(index),
                    record: Ty::Aggregate { id, words },
                    offset: selected.offset,
                    ty: selected.role.ty(),
                };
                Ok((
                    if place.old {
                        Term::Old(Box::new(read))
                    } else {
                        read
                    },
                    selected.role,
                ))
            }
            Expr::Binary(op @ (Op::Add | Op::Subtract), left, right, _) => {
                let (left, a) = self.term(left, scope, binder)?;
                let (right, b) = self.term(right, scope, binder)?;
                check_type(a, WORD)?;
                check_type(b, WORD)?;
                let left = Box::new(left);
                let right = Box::new(right);
                let term = if *op == Op::Add {
                    Term::Add(left, right)
                } else {
                    Term::Subtract(left, right)
                };
                Ok((term, WORD))
            }
            source if unary(source, "to_natural").is_some() => {
                let (term, role) =
                    self.term(unary(source, "to_natural").ok_or(OUTSIDE)?, scope, binder)?;
                check_type(role, WORD)?;
                Ok((term, WORD))
            }
            source if unary(source, "old").is_some() => {
                let index_uses_witness = |value: &Expr| {
                    matches!(value, Expr::Field(indexed, _) if
                        matches!(indexed.as_ref(), Expr::Index(_, index) if
                            matches!(index.as_ref(), Expr::Name(name) if binder.is_some_and(|(bound, _)| name == bound))))
                };
                let source = unary(source, "old").ok_or(OUTSIDE)?;
                let (term, ty) = self.term(source, scope, binder)?;
                if index_uses_witness(source) {
                    let Term::RecordIndex {
                        local,
                        storage_offset: None,
                        index,
                        record,
                        offset,
                        ty: selected,
                    } = term
                    else {
                        return Err(OUTSIDE.into());
                    };
                    return Ok((
                        Term::EntryIndex {
                            local,
                            storage: None,
                            index,
                            projection: PrefixProjection::Record {
                                record,
                                offset,
                                ty: selected,
                            },
                        },
                        ty,
                    ));
                }
                Ok((Term::Old(Box::new(term)), ty))
            }
            value => {
                let place = self.place(value, scope)?;
                if !place.role.cell() {
                    return Err(OUTSIDE.into());
                }
                Ok((place.logical(0, place.role), place.role))
            }
        }
    }

    fn predicate(
        &self,
        source: &Expr,
        scope: &Scope<'_>,
        binder: Option<(&str, &Term)>,
    ) -> Check<Predicate> {
        match source {
            Expr::Bool(value) => Ok(Predicate::Truth(*value)),
            Expr::Binary(Op::And, a, b, _) => Ok(Predicate::And(
                Box::new(self.predicate(a, scope, binder)?),
                Box::new(self.predicate(b, scope, binder)?),
            )),
            Expr::Binary(Op::Or, a, b, _) => Ok(Predicate::Or(
                Box::new(self.predicate(a, scope, binder)?),
                Box::new(self.predicate(b, scope, binder)?),
            )),
            Expr::If {
                condition,
                then_block,
                else_block: Some(otherwise),
            } if then_block.statements.is_empty() && otherwise.statements.is_empty() => {
                Ok(Predicate::Conditional {
                    condition: Box::new(self.predicate(condition, scope, binder)?),
                    then_predicate: Box::new(self.predicate(
                        then_block.tail.as_deref().ok_or(OUTSIDE)?,
                        scope,
                        binder,
                    )?),
                    else_predicate: Box::new(self.predicate(
                        otherwise.tail.as_deref().ok_or(OUTSIDE)?,
                        scope,
                        binder,
                    )?),
                })
            }
            Expr::Match { value, arms }
                if binder.is_none()
                    && matches!(value.as_ref(), Expr::Name(name) if name == "result") =>
            {
                let &(slot, None, tagged) = scope.get("result").ok_or(OUTSIDE)? else {
                    return Err(OUTSIDE.into());
                };
                let branches = self.layouts.branches(tagged)?;
                if arms.len() != branches.len() {
                    return Err(OUTSIDE.into());
                }
                let mut seen = BTreeSet::new();
                let alternatives = arms
                    .iter()
                    .map(|(pattern, body)| {
                        let (tag, name) = match pattern {
                            Pattern::Success(name) => (0, Some(name)),
                            Pattern::Error(name) => (1, name.as_ref()),
                            _ => return Err(OUTSIDE.into()),
                        };
                        if !seen.insert(tag) || !body.statements.is_empty() {
                            return Err(OUTSIDE.into());
                        }
                        let mut scope = scope.clone();
                        if let Some(name) = name {
                            if name == "result" || scope.contains_key(name.as_str()) {
                                return Err(OUTSIDE.into());
                            }
                            scope.insert(name, (slot, Some(1), branches[tag]));
                        } else if branches[tag] != Role::AllocationError {
                            return Err(OUTSIDE.into());
                        }
                        let clause =
                            self.predicate(body.tail.as_deref().ok_or(OUTSIDE)?, &scope, None)?;
                        Ok((tag as u64, clause))
                    })
                    .collect::<Check<Vec<_>>>()?;
                Ok(Predicate::ResultMatch {
                    local: slot,
                    offset: 0,
                    check_tag: true,
                    arms: alternatives,
                })
            }
            Expr::Binary(op, a, b, _) => {
                let (a, a_role) = self.term(a, scope, binder)?;
                let (b, b_role) = self.term(b, scope, binder)?;
                check_type(a_role, b_role)?;
                let op = compare_op(*op).ok_or(OUTSIDE)?;
                if a_role != WORD && !matches!(op, Comparison::Equal | Comparison::NotEqual) {
                    return Err(OUTSIDE.into());
                }
                Ok(Predicate::Compare(op, a, b))
            }
            Expr::Call {
                path,
                args,
                type_arguments,
                ..
            } if path.as_slice() == ["forall"] && type_arguments.is_empty() => {
                let [Expr::Name(name), count, Expr::Binary(op, left, right, _)] = args.as_slice()
                else {
                    return Err(OUTSIDE.into());
                };
                if binder.is_some() || scope.contains_key(name.as_str()) || name == "result" {
                    return Err(OUTSIDE.into());
                }
                let old = unary(left, "old");
                let Expr::Field(indexed, field) = old.unwrap_or(left.as_ref()) else {
                    return Err(OUTSIDE.into());
                };
                let Expr::Index(base, at) = indexed.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                if !matches!(at.as_ref(), Expr::Name(index) if index == name) {
                    return Err(OUTSIDE.into());
                }
                let view = self.place(base, scope)?;
                let (id, words) = match view.role {
                    Role::View(id, words, _) | Role::Owner(id, words) => (id, words),
                    _ => return Err(OUTSIDE.into()),
                };
                let selected = self.layouts.field(view.role, field)?;
                let (bound, bound_ty) = self.term(count, scope, None)?;
                check_type(bound_ty, WORD)?;
                let comparison = compare_op(*op).ok_or(OUTSIDE)?;
                let rhs = if old.is_none()
                    && !view.old
                    && comparison == Comparison::LessEqual
                    && selected.role == WORD
                    && matches!(right.as_ref(), Expr::Name(at) if at == name)
                {
                    PrefixRhs::Index
                } else {
                    let (rhs, role) = self.term(right, scope, None)?;
                    check_type(role, selected.role)?;
                    if role != WORD
                        && !matches!(comparison, Comparison::Equal | Comparison::NotEqual)
                    {
                        return Err(OUTSIDE.into());
                    }
                    PrefixRhs::Fixed(rhs)
                };
                Ok(Predicate::SequencePrefix(Box::new(PrefixSpec {
                    local: view.local,
                    storage_offset: view.offset,
                    entry: view.old || old.is_some(),
                    bound,
                    shift: None,
                    projection: PrefixProjection::Record {
                        record: Ty::Aggregate { id, words },
                        offset: selected.offset,
                        ty: selected.role.ty(),
                    },
                    comparison,
                    rhs,
                    lower: None,
                    excluded: None,
                    mask: None,
                    witness: None,
                })))
            }
            Expr::Call {
                path,
                args,
                type_arguments,
                ..
            } if path.as_slice() == ["exists"] && type_arguments.is_empty() => {
                let [Expr::Name(name), count, clause, witness] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                if binder.is_some() || scope.contains_key(name.as_str()) {
                    return Err(OUTSIDE.into());
                }
                match witness {
                    Expr::Name(_) => {}
                    Expr::Field(base, _) if matches!(base.as_ref(), Expr::Name(_)) => {}
                    _ => return Err(OUTSIDE.into()),
                }
                let (witness, role) = self.term(witness, scope, None)?;
                check_type(role, WORD)?;
                let (count, role) = self.term(count, scope, None)?;
                check_type(role, WORD)?;
                Ok(Predicate::And(
                    Box::new(index_bounds(&count, &witness)),
                    Box::new(self.predicate(clause, scope, Some((name, &witness)))?),
                ))
            }
            Expr::Call {
                path,
                args,
                type_arguments,
                ..
            } if path.len() == 1
                && type_arguments.is_empty()
                && matches!(
                    path[0].as_str(),
                    "same_allocation" | "same_elements" | "same_elements_range"
                ) =>
            {
                let [a, b, rest @ ..] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let a = self.place(a, scope)?;
                let b = self.place(b, scope)?;
                check_type(a.role, b.role)?;
                let element = a.role.element()?;
                let destination = a.owner()?;
                let source = b.owner()?;
                match (path[0].as_str(), rest) {
                    ("same_allocation", []) => Ok(Predicate::SameAllocation {
                        destination,
                        source,
                        element,
                    }),
                    ("same_elements", []) => Ok(Predicate::SameElements {
                        destination,
                        source,
                        element,
                    }),
                    ("same_elements_range", [start, count]) => {
                        let (start, at) = self.term(start, scope, binder)?;
                        let (count, extent) = self.term(count, scope, binder)?;
                        check_type(at, WORD)?;
                        check_type(extent, WORD)?;
                        Ok(Predicate::SameElementsRange {
                            destination,
                            source,
                            start,
                            count,
                            element,
                        })
                    }
                    _ => Err(OUTSIDE.into()),
                }
            }
            Expr::Call {
                path,
                args,
                type_arguments,
                ..
            } if path.as_slice() == ["same_elements_except"] && type_arguments.is_empty() => {
                let [Expr::Name(name), point] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let &(local, None, Role::View(id, words, true)) =
                    scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let (index, role) = self.term(point, scope, binder)?;
                check_type(role, WORD)?;
                Ok(Predicate::SameElementsExcept {
                    local,
                    index,
                    second: None,
                    element: Element::Record { id, words },
                })
            }
            Expr::Name(_) | Expr::Field(_, _) => {
                let (observed, role) = self.term(source, scope, binder)?;
                check_type(role, BOOL)?;
                Ok(Predicate::Compare(
                    Comparison::Equal,
                    observed,
                    Term::Constant(1),
                ))
            }
            _ => Err(OUTSIDE.into()),
        }
    }
}

fn compare_op(op: Op) -> Option<Comparison> {
    Some(match op {
        Op::Equal => Comparison::Equal,
        Op::NotEqual => Comparison::NotEqual,
        Op::Less => Comparison::Less,
        Op::LessEqual => Comparison::LessEqual,
        Op::Greater => Comparison::Greater,
        Op::GreaterEqual => Comparison::GreaterEqual,
        _ => return None,
    })
}

fn body_compare(op: Op) -> Option<Binary> {
    Some(match op {
        Op::Equal => Binary::Equal,
        Op::NotEqual => Binary::NotEqual,
        Op::Less => Binary::Less,
        Op::LessEqual => Binary::LessEqual,
        Op::Greater => Binary::Greater,
        Op::GreaterEqual => Binary::GreaterEqual,
        _ => return None,
    })
}

fn empty_block() -> ir::Block {
    ir::Block {
        statements: vec![],
        tail: None,
    }
}

fn uses_sequence_prefix(clause: &Predicate) -> bool {
    match clause {
        Predicate::SequencePrefix(_) => true,
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            uses_sequence_prefix(left) || uses_sequence_prefix(right)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            uses_sequence_prefix(condition)
                || uses_sequence_prefix(then_predicate)
                || uses_sequence_prefix(else_predicate)
        }
        _ => false,
    }
}

// Use resolved scalar cells in the checked declaration's own proof frame.
fn scalar_predicate(source: &Predicate, depth: usize) -> Check<Predicate> {
    if depth >= 64 {
        return Err(OUTSIDE.into());
    }
    let nested = |part| scalar_predicate(part, depth + 1).map(Box::new);
    let term = |part| scalar_term(part, depth + 1);
    Ok(match source {
        Predicate::Truth(value) => Predicate::Truth(*value),
        Predicate::Compare(test, left, right) => {
            Predicate::Compare(*test, term(left)?, term(right)?)
        }
        Predicate::And(left, right) => Predicate::And(nested(left)?, nested(right)?),
        Predicate::Or(left, right) => Predicate::Or(nested(left)?, nested(right)?),
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => Predicate::Conditional {
            condition: nested(condition)?,
            then_predicate: nested(then_predicate)?,
            else_predicate: nested(else_predicate)?,
        },
        _ => return Err(OUTSIDE.into()),
    })
}

fn scalar_term(term: &Term, depth: usize) -> Check<Term> {
    if depth >= 64 {
        return Err(OUTSIDE.into());
    }
    let nested = |part| scalar_term(part, depth + 1).map(Box::new);
    Ok(match term {
        Term::Constant(value) => Term::Constant(*value),
        Term::Local(slot) => Term::Local(*slot),
        Term::Add(left, right) => Term::Add(nested(left)?, nested(right)?),
        Term::Subtract(left, right) => Term::Subtract(nested(left)?, nested(right)?),
        Term::Multiply(left, right) => Term::Multiply(nested(left)?, nested(right)?),
        _ => return Err(OUTSIDE.into()),
    })
}

fn checked_declaration(member: &syntax::Function) -> bool {
    !member.deterministic_bytes && member.imports.is_empty() && member.borrowed_result.is_none()
}

impl<'a> Projector<'a> {
    fn parameters(&mut self, member: &syntax::Function, types: &Binders<'_>) -> Check<Vec<Role>> {
        member
            .params
            .iter()
            .map(|argument| self.layouts.lower(&argument.ty, types, 0))
            .collect()
    }

    fn contract(
        &self,
        declaration: &'a syntax::Function,
        parameters: &[Role],
        result: Role,
        result_slot: usize,
        writes: Vec<usize>,
        retain_guarantee: bool,
    ) -> Check<FunctionProof> {
        if !checked_declaration(declaration) {
            return Err(OUTSIDE.into());
        }
        let mut scope = scoped(declaration, parameters)?;
        let mut requires = Vec::new();
        for requirement in &declaration.requires {
            proof_budget::source_depth(requirement)?;
            requires.push(self.predicate(requirement, &scope, None)?);
        }
        let observes_prefix = requires.iter().any(uses_sequence_prefix);
        let ensures = if (retain_guarantee || observes_prefix)
            && let Some(ensures) = &declaration.ensures
        {
            proof_budget::source_depth(ensures)?;
            scope.insert("result", (result_slot, None, result));
            Some((result_slot, self.predicate(ensures, &scope, None)?))
        } else {
            None
        };
        Ok(FunctionProof {
            no_trap: true,
            terminates: declaration.terminates,
            requires,
            ensures,
            writes,
            uses_record_reads: true,
            exposes_record_reads: true,
            ..Default::default()
        })
    }

    fn call(
        &mut self,
        name: &str,
        types: &[Type],
        arguments: &'a [Expr],
        scope: &Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
    ) -> Check<(ir::Expr, Role)> {
        if types.is_empty()
            && !builtin_reserved(name)
            && let Some(&(declaration, helper)) = self.local_helpers.get(name)
        {
            if helper.host_io {
                return self.construct_owner(
                    declaration,
                    helper,
                    arguments,
                    scope,
                    binders,
                    domains,
                );
            }
            if !helper.calls.is_empty()
                || helper.host_io
                || !helper.proof.no_trap
                || !helper.proof.terminates
                || helper.proof.ensures.is_none()
                || !helper.reads.is_empty()
                || !helper.proof.writes.is_empty()
                || helper.borrowed_result.is_some()
                || helper.result != WORD.ty()
                || helper.parameters != arguments.len()
                || !helper.locals[..helper.parameters]
                    .iter()
                    .all(|&ty| ty == WORD.ty())
            {
                return Err(OUTSIDE.into());
            }
            let (result, guarantee) = helper.proof.ensures.as_ref().ok_or(OUTSIDE)?;
            let proof = FunctionProof {
                requires: helper
                    .proof
                    .requires
                    .iter()
                    .map(|clause| scalar_predicate(clause, 0))
                    .collect::<Check<Vec<_>>>()?,
                ensures: Some((*result, scalar_predicate(guarantee, 0)?)),
                terminates: true,
                no_trap: true,
                ..Default::default()
            };
            let args = arguments
                .iter()
                .map(|argument| self.expression(argument, scope, binders, domains, WORD))
                .collect::<Check<Vec<_>>>()?;
            let target = self.calls.len();
            self.calls.push(generic::Call::projected(
                usize::MAX,
                ir::Function {
                    name: helper.name.clone(),
                    representation_scope: None,
                    provider_specialization: None,
                    parameters: helper.parameters,
                    locals: helper.locals.clone(),
                    mutable_locals: vec![],
                    host_io: false,
                    reads: vec![],
                    has_proof: true,
                    proof,
                    calls: vec![],
                    result: helper.result,
                    borrowed_result: None,
                    body: empty_block(),
                },
            ));
            return Ok((
                ir::Expr::new(
                    WORD.ty(),
                    ExprKind::Call {
                        callee: Callee::Function(target),
                        args,
                    },
                ),
                WORD,
            ));
        }
        let (ordinal, declaration) = self
            .declarations
            .iter()
            .enumerate()
            .find(|(_, declaration)| declaration.name == name)
            .ok_or(OUTSIDE)?;
        if builtin_reserved(name)
            || types.len() > binders.len()
            || Some(declaration.type_parameter_domains.as_slice()) != domains.get(..types.len())
            || declaration.body.is_some()
            || arguments.len() != declaration.params.len()
        {
            return Err(OUTSIDE.into());
        }
        let formals = formal_binders(declaration)?;
        for (slot, actual) in types.iter().enumerate() {
            if self.layouts.lower(actual, binders, 0)? != Role::Formal(slot) {
                return Err(OUTSIDE.into());
            }
        }
        let parameters = self.parameters(declaration, &formals)?;
        let result = self.layouts.lower(&declaration.result, &formals, 0)?;
        if self.host_io
            && !declaration.terminates
            && declaration.effects == [syntax::Effect::HostIo]
            && ordinal >= self.public_declarations
            && types.len() == binders.len()
            && parameters.len() == 2
            && parameters
                .iter()
                .all(|role| matches!(role, Role::Owner(..)))
            && self.locals.get(0..2).is_some_and(|locals| {
                locals
                    .iter()
                    .copied()
                    .eq(parameters.iter().map(|role| role.ty()))
            })
            && matches!(result, Role::Tagged(..))
        {
            let previous_scope = self.private_contract;
            self.private_contract = true;
            let proof = self.contract(
                declaration,
                &parameters,
                result,
                parameters.len(),
                vec![],
                true,
            );
            self.private_contract = previous_scope;
            let proof = proof?;
            let args = arguments
                .iter()
                .zip(&parameters)
                .map(|(arg, &ty)| self.expression(arg, scope, binders, domains, ty))
                .collect::<Check<Vec<_>>>()?;
            let target = self.calls.len();
            let mut locals = parameters.iter().copied().map(Role::ty).collect::<Vec<_>>();
            locals.push(result.ty());
            self.calls.push(generic::Call::record_pair(
                ordinal,
                ir::Function {
                    name: declaration.name.clone(),
                    representation_scope: None,
                    provider_specialization: None,
                    parameters: parameters.len(),
                    locals,
                    mutable_locals: vec![],
                    host_io: true,
                    reads: vec![],
                    has_proof: true,
                    proof,
                    calls: vec![],
                    result: result.ty(),
                    borrowed_result: None,
                    body: empty_block(),
                },
            ));
            self.dependencies.insert(ordinal);
            return Ok((
                ir::Expr::new(
                    result.ty(),
                    ExprKind::Call {
                        callee: Callee::Function(target),
                        args,
                    },
                ),
                result,
            ));
        }
        if !declaration.terminates {
            return Err(OUTSIDE.into());
        }
        let mut effects = Vec::new();
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        let mut identities = BTreeSet::new();
        for (slot, role) in parameters.iter().copied().enumerate() {
            if let Role::View(identity, _, writable) = role {
                if !identities.insert(identity) {
                    return Err(OUTSIDE.into());
                }
                let name = &declaration.params[slot].name;
                effects.push(syntax::Effect::Read(name.clone()));
                reads.push(slot);
                if writable {
                    effects.push(syntax::Effect::Write(name.clone()));
                    writes.push(slot);
                }
            } else if !role.cell() {
                return Err(OUTSIDE.into());
            }
        }
        let weak_frame = writes.len() == 1 && (reads.len() == 2 || declaration.ensures.is_none());
        if declaration.effects != effects
            || match (result, reads.len(), writes.len()) {
                (WORD, 1 | 2, 0) => declaration.ensures.is_none(),
                (UNIT, 1 | 2, 1) => declaration.requires.is_empty(),
                _ => true,
            }
        {
            return Err(OUTSIDE.into());
        }
        let args = arguments
            .iter()
            .zip(&parameters)
            .map(|(actual, &role)| {
                let value = self.expression(actual, scope, binders, domains, role)?;
                Ok(value)
            })
            .collect::<Check<Vec<_>>>()?;
        let proof = self.contract(
            declaration,
            &parameters,
            result,
            parameters.len(),
            writes,
            !weak_frame,
        )?;
        let target = self.calls.len();
        let mut locals: Vec<_> = parameters.iter().map(|role| role.ty()).collect();
        locals.push(if result == UNIT {
            Ty::Bool
        } else {
            result.ty()
        });
        let summary = ir::Function {
            name: declaration.name.clone(),
            representation_scope: None,
            provider_specialization: None,
            parameters: parameters.len(),
            locals,
            mutable_locals: vec![],
            host_io: false,
            reads,
            has_proof: true,
            proof,
            calls: vec![],
            result: result.ty(),
            borrowed_result: None,
            body: empty_block(),
        };
        self.calls.push(if weak_frame {
            generic::Call::record_writer(ordinal, summary)
        } else {
            generic::Call::projected(ordinal, summary)
        });
        self.dependencies.insert(ordinal);
        Ok((
            ir::Expr::new(
                result.ty(),
                ExprKind::Call {
                    callee: Callee::Function(target),
                    args,
                },
            ),
            result,
        ))
    }

    fn construct_owner(
        &mut self,
        declaration: &'a syntax::Function,
        checked: &ir::Function,
        arguments: &'a [Expr],
        scope: &Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
    ) -> Check<(ir::Expr, Role)> {
        if !self.host_io
            || !checked.proof.no_trap
            || !checked.proof.writes.is_empty()
            || checked.borrowed_result.is_some()
            || !checked.reads.is_empty()
            || checked.proof.ensures.is_none()
            || !declaration.type_parameters.is_empty()
            || declaration.effects != [syntax::Effect::HostIo]
            || declaration.params.len() != arguments.len()
        {
            return Err(OUTSIDE.into());
        }
        let parameters = self.parameters(declaration, &Binders::new())?;
        if parameters != [WORD] {
            return Err(OUTSIDE.into());
        }
        let known_shapes = self.layouts.shapes.len();
        let result = self
            .layouts
            .lower(&declaration.result, &Binders::new(), 0)?;
        let [Role::Owner(record, _), Role::AllocationError] = self.layouts.branches(result)? else {
            return Err(OUTSIDE.into());
        };
        if record >= known_shapes || !self.layouts.shapes[record].arguments.is_empty() {
            return Err(OUTSIDE.into());
        }
        let proof = self.contract(
            declaration,
            &parameters,
            result,
            parameters.len(),
            vec![],
            true,
        )?;
        let args = arguments
            .iter()
            .map(|arg| self.expression(arg, scope, binders, domains, WORD))
            .collect::<Check<Vec<_>>>()?;
        let target = self.calls.len();
        let mut locals: Vec<_> = parameters.into_iter().map(Role::ty).collect();
        locals.push(result.ty());
        self.calls.push(generic::Call::projected(
            usize::MAX,
            ir::Function {
                name: declaration.name.clone(),
                representation_scope: None,
                provider_specialization: None,
                parameters: arguments.len(),
                locals,
                mutable_locals: vec![],
                host_io: true,
                reads: vec![],
                has_proof: true,
                proof,
                calls: vec![],
                result: result.ty(),
                borrowed_result: None,
                body: empty_block(),
            },
        ));
        Ok((
            ir::Expr::new(
                result.ty(),
                ExprKind::Call {
                    callee: Callee::Function(target),
                    args,
                },
            ),
            result,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn reserve(
        &mut self,
        alias: &str,
        member: &str,
        types: &[Type],
        arguments: &'a [Expr],
        scope: &Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
    ) -> Check<(ir::Expr, Role)> {
        if !self.host_io {
            return Err(OUTSIDE.into());
        }
        let imported = self
            .imports
            .iter()
            .find(|summary| summary.alias == alias && summary.declaration.name == member)
            .ok_or(OUTSIDE)?;
        let [element] = types else {
            return Err(OUTSIDE.into());
        };
        let Role::Row(id, words) = self.layouts.lower(element, binders, 0)? else {
            return Err(OUTSIDE.into());
        };
        let inputs = [Role::Owner(id, words), WORD, WORD];
        let inputs = match imported.motion {
            StorageMotion::Reserve => &inputs[..],
            StorageMotion::Grow => &inputs[..2],
        };
        if arguments.len() != inputs.len() {
            return Err(OUTSIDE.into());
        }
        let args = arguments
            .iter()
            .zip(inputs)
            .map(|(value, role)| self.expression(value, scope, binders, domains, *role))
            .collect::<Check<Vec<_>>>()?;
        let [name] = imported.declaration.type_parameters.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let substitution = BTreeMap::from([(name.as_str(), Role::Row(id, words))]);
        let previous = std::mem::replace(&mut self.layouts.declarations, imported.records);
        let projected_type = self
            .layouts
            .lower(&imported.declaration.result, &substitution, 0);
        self.layouts.declarations = previous;
        let result = projected_type?;
        let target = self.calls.len();
        self.calls.push(generic::Call::reserve(
            imported.motion,
            ir::Function {
                name: member.to_owned(),
                representation_scope: None,
                provider_specialization: None,
                parameters: inputs.len(),
                locals: inputs.iter().copied().map(Role::ty).collect(),
                mutable_locals: vec![],
                host_io: true,
                reads: vec![],
                has_proof: true,
                proof: FunctionProof {
                    no_trap: true,
                    ..Default::default()
                },
                calls: vec![],
                result: result.ty(),
                borrowed_result: None,
                body: empty_block(),
            },
        ));
        Ok((
            ir::Expr::new(
                result.ty(),
                ExprKind::Call {
                    callee: Callee::Function(target),
                    args,
                },
            ),
            result,
        ))
    }

    fn expression(
        &mut self,
        expression: &'a Expr,
        scope: &Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
        role: Role,
    ) -> Check<ir::Expr> {
        let (value, actual) = self.value(expression, scope, binders, domains, Some(role))?;
        check_type(actual, role)?;
        Ok(value)
    }

    fn value(
        &mut self,
        expression: &'a Expr,
        scope: &Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
        expected: Option<Role>,
    ) -> Check<(ir::Expr, Role)> {
        let (role, kind) = match expression {
            Expr::Unit => (UNIT, ExprKind::Unit),
            Expr::Bool(value) => (BOOL, ExprKind::Number(u64::from(*value))),
            Expr::Number(value) if expected.is_none_or(|role| role == WORD) => {
                (WORD, ExprKind::Number(*value))
            }
            Expr::Name(name) if !scope.contains_key(name.as_str()) => {
                if let Some(constant) = self.constants.get(name.as_str()) {
                    if constant.ty != Ty::Unsigned(64) {
                        return Err(OUTSIDE.into());
                    }
                    (WORD, ExprKind::Number(constant.bits))
                } else {
                    let ordinal = match name.as_str() {
                        "SizeOverflow" => 0,
                        "OutOfMemory" => 1,
                        _ => return Err(OUTSIDE.into()),
                    };
                    if expected != Some(Role::AllocationError) {
                        return Err(OUTSIDE.into());
                    }
                    (
                        Role::AllocationError,
                        ExprKind::Pack {
                            tag: Some(ordinal),
                            fields: vec![],
                        },
                    )
                }
            }
            Expr::Name(name) => {
                let &(slot, None, role) = scope.get(name.as_str()).ok_or(OUTSIDE)? else {
                    return Err(OUTSIDE.into());
                };
                let kind = match role {
                    Role::Owner(..) => ExprKind::MoveLocal(slot),
                    Role::Product(..)
                        if self.whole_product == Some(slot) && expected == Some(role) =>
                    {
                        ExprKind::MoveLocal(slot)
                    }
                    Role::Row(..) | Role::Formal(_) | Role::Scalar(_) | Role::AllocationError => {
                        ExprKind::Local(slot)
                    }
                    _ => return Err(OUTSIDE.into()),
                };
                (role, kind)
            }
            Expr::Length(source) | Expr::Field(source, _)
                if matches!(expression, Expr::Length(_))
                    || matches!(expression, Expr::Field(_, name) if name == "capacity")
                        && matches!(source.as_ref(), Expr::Name(name) if scope.get(name.as_str()).is_some_and(|(_, _, role)| matches!(role, Role::Owner(..)))) =>
            {
                let Expr::Name(name) = source.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(local, None, Role::Owner(..)) = scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                (
                    WORD,
                    ExprKind::StorageExtent {
                        local,
                        capacity: matches!(expression, Expr::Field(..)),
                    },
                )
            }
            Expr::Field(base, name)
                if matches!(base.as_ref(), Expr::Name(base)
                if scope.get(base.as_str()).is_some_and(|(_, offset, role)| offset.is_none() && matches!(role, Role::Product(..)))) =>
            {
                let Expr::Name(base) = base.as_ref() else {
                    unreachable!()
                };
                let &(local, None, product) = scope.get(base.as_str()).ok_or(OUTSIDE)? else {
                    return Err(OUTSIDE.into());
                };
                let field = self.layouts.field(product, name)?;
                let kind = if matches!(field.role, Role::Owner(..)) {
                    ExprKind::MoveField {
                        local,
                        offset: field.offset,
                    }
                } else {
                    ExprKind::ReadBorrowedField {
                        local,
                        offset: field.offset,
                    }
                };
                (field.role, kind)
            }
            Expr::Field(base, name) => {
                let (base, base_role) = self.value(base, scope, binders, domains, None)?;
                if !matches!(base_role, Role::Row(..)) {
                    return Err(OUTSIDE.into());
                }
                let field = self.layouts.field(base_role, name)?;
                (
                    field.role,
                    ExprKind::Project {
                        base: Box::new(base),
                        offset: field.offset,
                    },
                )
            }
            Expr::Borrow(source) | Expr::BorrowMutable(source) => {
                let Expr::Name(name) = source.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, None, owner @ Role::Owner(id, words)) =
                    scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let writable = matches!(expression, Expr::BorrowMutable(_));
                if writable && !self.mutable.contains(&slot) {
                    return Err(OUTSIDE.into());
                }
                (
                    Role::View(id, words, writable),
                    ExprKind::Borrow(Box::new(ir::Expr::new(owner.ty(), ExprKind::Local(slot)))),
                )
            }
            Expr::Index(source, index) => {
                let Expr::Name(name) = source.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let &(slot, None, owner @ Role::Owner(id, words)) =
                    scope.get(name.as_str()).ok_or(OUTSIDE)?
                else {
                    return Err(OUTSIDE.into());
                };
                let base = ir::Expr::new(
                    Role::View(id, words, false).ty(),
                    ExprKind::Borrow(Box::new(ir::Expr::new(owner.ty(), ExprKind::Local(slot)))),
                );
                let index = self.expression(index, scope, binders, domains, WORD)?;
                (
                    Role::Row(id, words),
                    ExprKind::Index {
                        base: Box::new(base),
                        index: Box::new(index),
                        checked: true,
                    },
                )
            }
            Expr::Binary(op, left, right, _) => {
                let (left, a) = self.value(left, scope, binders, domains, None)?;
                let right = self.expression(right, scope, binders, domains, a)?;
                let (result, op, checked) = match op {
                    Op::Add | Op::Subtract if a == WORD => (
                        WORD,
                        if *op == Op::Add {
                            Binary::Add
                        } else {
                            Binary::Subtract
                        },
                        true,
                    ),
                    Op::And | Op::Or if a == BOOL => (
                        BOOL,
                        if *op == Op::And {
                            Binary::And
                        } else {
                            Binary::Or
                        },
                        false,
                    ),
                    _ if a == WORD || a.cell() && matches!(op, Op::Equal | Op::NotEqual) => {
                        (BOOL, body_compare(*op).ok_or(OUTSIDE)?, false)
                    }
                    _ => return Err(OUTSIDE.into()),
                };
                (
                    result,
                    ExprKind::Binary {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                        checked,
                    },
                )
            }
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                let result = expected.unwrap_or(UNIT);
                if result != UNIT && (!matches!(result, Role::Product(..)) || else_block.is_none())
                {
                    return Err(OUTSIDE.into());
                }
                let condition = self.expression(condition, scope, binders, domains, BOOL)?;
                let then_body = self.block(then_block, scope.clone(), binders, domains, result)?;
                let else_body = else_block
                    .as_ref()
                    .map(|block| self.block(block, scope.clone(), binders, domains, result))
                    .transpose()?;
                (
                    result,
                    ExprKind::If {
                        condition: Box::new(condition),
                        then_body,
                        else_body,
                    },
                )
            }
            Expr::Match { value, arms } => {
                let (value, tagged) = self.value(value, scope, binders, domains, None)?;
                let branches = self.layouts.branches(tagged)?;
                let result = match (expected, &value.kind, branches[0]) {
                    (Some(role), _, _) => role,
                    (
                        None,
                        ExprKind::Call {
                            callee: Callee::Function(target),
                            ..
                        },
                        owner @ Role::Owner(..),
                    ) if self.calls[*target].host_io() => owner,
                    _ => return Err(OUTSIDE.into()),
                };
                let paired = matches!(&value.kind, ExprKind::Call { callee: Callee::Function(target), .. }
                    if self.calls[*target].replaces_record_pair());
                if paired && !matches!(result, Role::Product(..)) {
                    return Err(OUTSIDE.into());
                }
                let mut seen = BTreeSet::new();
                if arms.len() != branches.len() {
                    return Err(OUTSIDE.into());
                }
                let arms = arms
                    .iter()
                    .map(|(pattern, body)| {
                        let (tag, name) = match pattern {
                            Pattern::Success(name) => (0, name),
                            Pattern::Error(Some(name)) => (1, name),
                            _ => return Err(OUTSIDE.into()),
                        };
                        if name == "result"
                            || scope.contains_key(name.as_str())
                            || !seen.insert(tag)
                        {
                            return Err(OUTSIDE.into());
                        }
                        if paired {
                            let forwarded = if tag == 0 {
                                body.statements.is_empty()
                                    && matches!(body.tail.as_deref(), Some(Expr::Name(value)) if value == name)
                            } else {
                                body.tail.is_none() && matches!(body.statements.as_slice(),
                                    [Statement::Return(Expr::Call { path, type_arguments, args, .. }, _)]
                                    if path.as_slice() == ["Error"] && type_arguments.is_empty()
                                        && matches!(args.as_slice(), [Expr::Name(value)] if value == name))
                            };
                            if !forwarded { return Err(OUTSIDE.into()); }
                        }
                        let mut arm_scope = scope.clone();
                        let slot = self.locals.len();
                        let role = branches[tag];
                        arm_scope.insert(name, (slot, None, role));
                        self.locals.push(role.ty());
                        let prior = self.whole_product;
                        if paired { self.whole_product = Some(slot); }
                        let body = self.block(body, arm_scope, binders, domains, result);
                        self.whole_product = prior;
                        let body = body?;
                        Ok(ir::TagArm {
                            tag: tag as u64,
                            bindings: vec![(slot, 1)],
                            body,
                        })
                    })
                    .collect::<Check<Vec<_>>>()?;
                (
                    result,
                    ExprKind::MatchTag {
                        value: Box::new(value),
                        arms,
                    },
                )
            }
            Expr::Record {
                qualifier: None,
                name,
                fields,
            } => {
                let Some(role @ (Role::Product(id, _) | Role::Row(id, _))) = expected else {
                    return Err(OUTSIDE.into());
                };
                let declared = &self.layouts.shapes[id];
                if declared.declaration.name != *name || declared.fields.len() != fields.len() {
                    return Err(OUTSIDE.into());
                }
                let assigned = declared.fields.clone();
                let mut members = BTreeSet::new();
                let fields = fields
                    .iter()
                    .map(|(name, value)| {
                        let field = assigned
                            .iter()
                            .find(|field| field.name == *name)
                            .ok_or(OUTSIDE)?;
                        if !members.insert(field.offset) {
                            return Err(OUTSIDE.into());
                        }
                        Ok((
                            field.offset,
                            self.expression(value, scope, binders, domains, field.role)?,
                        ))
                    })
                    .collect::<Check<Vec<_>>>()?;
                (role, ExprKind::Pack { tag: None, fields })
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } => {
                if let [alias, member] = path.as_slice() {
                    return self.reserve(
                        alias,
                        member,
                        type_arguments,
                        args,
                        scope,
                        binders,
                        domains,
                    );
                }
                let [name] = path.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                if let Some(role @ Role::Tagged(..)) = expected
                    && matches!(name.as_str(), "Success" | "Error")
                {
                    let [payload] = args.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    if !type_arguments.is_empty() {
                        return Err(OUTSIDE.into());
                    }
                    let tag = usize::from(name == "Error");
                    let branch = self.layouts.branches(role)?[tag];
                    let value = self.expression(payload, scope, binders, domains, branch)?;
                    return Ok((
                        ir::Expr::new(
                            role.ty(),
                            ExprKind::Pack {
                                tag: Some(tag as u64),
                                fields: vec![(1, value)],
                            },
                        ),
                        role,
                    ));
                }
                if name == "release_storage" {
                    let [owner] = args.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    if !self.host_io || !type_arguments.is_empty() {
                        return Err(OUTSIDE.into());
                    }
                    let (owner, role) = self.value(owner, scope, binders, domains, None)?;
                    role.element()?;
                    return Ok((
                        ir::Expr::new(
                            Ty::Unit,
                            ExprKind::ReleaseStorage {
                                owner: Box::new(owner),
                                return_on_nonempty: false,
                            },
                        ),
                        UNIT,
                    ));
                }
                if name == "initialize_next" {
                    let [Expr::Name(owner), value] = args.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    let &(slot, None, role @ Role::Owner(id, words)) =
                        scope.get(owner.as_str()).ok_or(OUTSIDE)?
                    else {
                        return Err(OUTSIDE.into());
                    };
                    if !self.mutable.contains(&slot) || !type_arguments.is_empty() {
                        return Err(OUTSIDE.into());
                    }
                    let value =
                        self.expression(value, scope, binders, domains, Role::Row(id, words))?;
                    return Ok((
                        ir::Expr::new(
                            Ty::Bool,
                            ExprKind::InitializeStorage {
                                local: slot,
                                element: role.element()?,
                                value: Box::new(value),
                                return_on_full: false,
                            },
                        ),
                        BOOL,
                    ));
                }
                if name == "pop_initialized" {
                    let [Expr::Name(owner)] = args.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    let &(slot, None, role @ Role::Owner(id, words)) =
                        scope.get(owner.as_str()).ok_or(OUTSIDE)?
                    else {
                        return Err(OUTSIDE.into());
                    };
                    if expected.is_some()
                        || !type_arguments.is_empty()
                        || !self.mutable.contains(&slot)
                        || words >= 8
                    {
                        return Err(OUTSIDE.into());
                    }
                    (
                        Role::Popped(id, words),
                        ExprKind::PopStorage {
                            local: slot,
                            element: role.element()?,
                        },
                    )
                } else {
                    return self.call(name, type_arguments, args, scope, binders, domains);
                }
            }
            _ => return Err(OUTSIDE.into()),
        };
        Ok((ir::Expr::new(role.ty(), kind), role))
    }

    fn block(
        &mut self,
        source: &'a syntax::Block,
        mut scope: Scope<'a>,
        binders: &Binders<'a>,
        domains: &[Option<GenericDomain>],
        result: Role,
    ) -> Check<ir::Block> {
        let statements = source
            .statements
            .iter()
            .map(|statement| match statement {
                Statement::Let { name, ty, value } | Statement::LetMutable { name, ty, value } => {
                    if scope.contains_key(name.as_str())
                        || name == "result"
                        || name == "_"
                        || builtin_reserved(name)
                    {
                        return Err(OUTSIDE.into());
                    }
                    let expected = ty
                        .as_ref()
                        .map(|ty| self.layouts.lower(ty, binders, 0))
                        .transpose()?;
                    let (value, role) = self.value(value, &scope, binders, domains, expected)?;
                    if expected.is_some_and(|expected| expected != role)
                        || !role.cell()
                            && !matches!(role, Role::Owner(..) | Role::Row(..) | Role::Product(..))
                    {
                        return Err(OUTSIDE.into());
                    }
                    if matches!(role, Role::Product(..)) {
                        if ty.is_none()
                            || matches!(statement, Statement::LetMutable { .. })
                            || self.local_product.is_some_and(|prior| prior != role)
                        {
                            return Err(OUTSIDE.into());
                        }
                        self.local_product = Some(role);
                    }
                    let index = self.locals.len();
                    self.locals.push(role.ty());
                    scope.insert(name, (index, None, role));
                    if matches!(statement, Statement::LetMutable { .. }) {
                        self.mutable.push(index);
                    }
                    Ok(Stmt::Set(index, value))
                }
                Statement::Assign {
                    target: Expr::Name(name),
                    value,
                } if self.host_io => {
                    let &(slot, None, owner @ Role::Owner(..)) =
                        scope.get(name.as_str()).ok_or(OUTSIDE)?
                    else {
                        return Err(OUTSIDE.into());
                    };
                    if !self.mutable.contains(&slot) {
                        return Err(OUTSIDE.into());
                    }
                    let value = self.expression(value, &scope, binders, domains, owner)?;
                    Ok(Stmt::Set(slot, value))
                }
                Statement::Assert(value) if self.host_io => {
                    Ok(Stmt::Assert(self.predicate(value, &scope, None)?))
                }
                Statement::Return(value, _) => {
                    let value = self.expression(value, &scope, binders, domains, self.result)?;
                    Ok(Stmt::Return(value))
                }
                Statement::Expr(value) => {
                    let (value, role) = self.value(value, &scope, binders, domains, None)?;
                    if role != UNIT && !matches!(role, Role::Popped(..)) {
                        return Err(OUTSIDE.into());
                    }
                    Ok(Stmt::Eval(value))
                }
                _ => Err(OUTSIDE.into()),
            })
            .collect::<Check<Vec<_>>>()?;
        let tail = source
            .tail
            .as_deref()
            .map(|tail| {
                self.expression(tail, &scope, binders, domains, result)
                    .map(Box::new)
            })
            .transpose()?;
        if tail.is_none() && result != UNIT && !matches!(statements.last(), Some(Stmt::Return(_))) {
            return Err(OUTSIDE.into());
        }
        Ok(ir::Block { statements, tail })
    }
}

fn builtin_reserved(name: &str) -> bool {
    crate::elaborate::builtin(name)
        || matches!(
            name,
            "old"
                | "len"
                | "pop_initialized"
                | "exists"
                | "same_allocation"
                | "same_elements_except"
        )
}

pub(crate) fn candidate(function: &syntax::Function) -> bool {
    function.params.iter().any(|parameter| matches!(&parameter.ty,
        Type::Application(head, args) if matches!(head.as_ref(), Type::Named(name) if name == "Storage")
            && matches!(args.as_slice(), [Type::Application(..)])))
        && function.ensures.is_some() && function.result != Type::Unit
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn subject<'a>(
    definition: Digest,
    interface: &'a syntax::Function,
    provider: &'a syntax::Function,
    records: &'a [syntax::Record],
    declarations: &'a [syntax::Function],
    public_declarations: usize,
    imports: &'a [ImportedReserve<'a>],
    constants: &'a [syntax::Constant],
    local_helpers: &'a BTreeMap<&'a str, (&'a syntax::Function, &'a ir::Function)>,
    private_contract: bool,
) -> Check<(Key, Vec<Judgment>, BTreeSet<usize>)> {
    let host_io = interface.effects == [syntax::Effect::HostIo];
    if !checked_declaration(interface)
        || interface.body.is_some()
        || (if host_io {
            interface.terminates
        } else {
            !interface.effects.is_empty() || !interface.terminates
        })
        || interface.name != provider.name
        || !provider.effects.is_empty()
        || provider
            .imports
            .iter()
            .any(|(alias, _)| !imports.iter().any(|imported| imported.alias == alias))
        || provider.deterministic_bytes
        || provider.borrowed_result.is_some()
        || provider.ensures.is_some()
        || !provider.requires.is_empty()
        || interface.type_parameter_domains != provider.type_parameter_domains
        || constants
            .iter()
            .any(|constant| matches!(constant.name.as_str(), "SizeOverflow" | "OutOfMemory"))
    {
        return Err(OUTSIDE.into());
    }
    let mut projector = Projector {
        layouts: Layouts {
            declarations: records,
            shapes: vec![],
            variants: vec![],
        },
        declarations,
        public_declarations,
        imports,
        local_helpers,
        constants: crate::constants::evaluate(constants)?,
        host_io,
        private_contract,
        result: UNIT,
        local_product: None,
        whole_product: None,
        locals: vec![],
        mutable: vec![],
        calls: vec![],
        dependencies: BTreeSet::new(),
    };
    let interface_binders = formal_binders(interface)?;
    let provider_binders = formal_binders(provider)?;
    let parameters = projector.parameters(interface, &interface_binders)?;
    if parameters.len() > 8 || projector.parameters(provider, &provider_binders)? != parameters {
        return Err(OUTSIDE.into());
    }
    let result = projector
        .layouts
        .lower(&interface.result, &interface_binders, 0)?;
    let branches = match result {
        Role::Product(..) => vec![result],
        Role::Tagged(..) => projector.layouts.branches(result)?.into_iter().collect(),
        _ => return Err(OUTSIDE.into()),
    };
    projector.result = result;
    check_type(
        projector
            .layouts
            .lower(&provider.result, &provider_binders, 0)?,
        result,
    )?;
    let owners: Vec<_> = parameters
        .iter()
        .copied()
        .filter(|role| matches!(role, Role::Owner(..)))
        .collect();
    if !(1..=2).contains(&owners.len()) || owners.len() == 2 && owners[0] == owners[1]
        || parameters.iter().any(|role| !role.cell() && !matches!(role, Role::Owner(..)))
        || branches.iter().any(|role| {
            let Role::Product(id, _) = *role else { return true; };
            let fields = &projector.layouts.shapes[id].fields;
            fields.iter().filter(|field| matches!(field.role, Role::Owner(..))).count() != owners.len()
                || owners.iter().any(|owner| fields.iter().filter(|field| field.role == *owner).count() != 1)
        })
        || !owners.iter().any(|owner| matches!(owner, Role::Owner(id, _) if projector.layouts.shapes[*id].fields.iter().any(|field| matches!(field.role, Role::Formal(_)))))
    {
        return Err(OUTSIDE.into());
    }
    projector.locals = parameters.iter().map(|role| role.ty()).collect();
    let body = provider.body.as_ref().ok_or(OUTSIDE)?;
    proof_budget::source_block_depth(body)?;
    let body = projector.block(
        body,
        scoped(provider, &parameters)?,
        &provider_binders,
        &provider.type_parameter_domains,
        result,
    )?;
    if host_io
        && imports.is_empty()
        && !projector
            .calls
            .iter()
            .any(generic::Call::replaces_record_pair)
    {
        return Err(OUTSIDE.into());
    }
    let proof = projector.contract(
        interface,
        &parameters,
        result,
        projector.locals.len(),
        vec![],
        true,
    )?;
    projector.locals.push(result.ty());
    let function = ir::Function {
        name: interface.name.clone(),
        representation_scope: None,
        provider_specialization: None,
        parameters: parameters.len(),
        locals: projector.locals,
        mutable_locals: projector.mutable,
        host_io,
        reads: vec![],
        has_proof: true,
        proof,
        calls: (0..projector.calls.len()).collect(),
        result: result.ty(),
        borrowed_result: None,
        body,
    };
    let program = projector.layouts.program();
    let roots = reconstruct_with_entry_fields(
        &program,
        &function,
        &vec![None; parameters.len()],
        &BTreeMap::new(),
        &projector.calls,
        None,
    )?;
    let mut seal = b"truss-package-generic-record-owner-v1\0".to_vec();
    seal.extend_from_slice(definition.as_bytes());
    let subject = subject_for_judgments(truss::digest::sha256(&seal), &interface.name, &roots)?;
    Ok((subject, roots, projector.dependencies))
}

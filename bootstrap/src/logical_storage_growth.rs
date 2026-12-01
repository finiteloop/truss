// Copyright Bret Taylor

//! Typed pre-layout control flow for allocating and moving a storage prefix.

use super::super::{
    Check, Checker, Declarations, Shape, Signature, TypeId, TypeParameters, Types, signature,
};
use super::{
    OUTSIDE, lower_clause, move_destination,
    transition::{Chunk, Owner, Snapshot},
};
use crate::{
    ir::Ty,
    linear::Linear,
    portable_affine::Judgment,
    proof::Comparison,
    syntax::{Block, Contract, Effect, Expr, Implementation, Op, Record, Statement},
};
use std::collections::{BTreeMap, BTreeSet};

type ScalarHelpers<'a> = BTreeMap<&'a str, &'a crate::ir::Function>;

#[path = "logical_storage_growth_eval.rs"]
mod eval;
#[path = "logical_storage_growth_spec.rs"]
mod spec;

#[derive(Clone, Copy)]
struct Local {
    slot: usize,
    ty: TypeId,
    mutable: bool,
}

type Locals<'a> = BTreeMap<&'a str, Local>;

#[derive(Clone, Copy)]
enum Extent {
    Length,
    Capacity,
}

enum ValueExpr {
    Local(Local),
    Number(u64),
    Extent(Local, Extent),
    Field(Local, usize),
    Arithmetic(Op, Box<ValueExpr>, Box<ValueExpr>),
    Overflow,
    Record(Vec<(usize, ValueExpr)>),
    Variant(usize, Box<ValueExpr>),
    Move { source: Local, destination: Local },
}

struct Condition {
    op: Comparison,
    lhs: ValueExpr,
    rhs: ValueExpr,
}

enum Step {
    Bind(Local, ValueExpr),
    ScalarCall(Local, usize, Vec<ValueExpr>),
    Allocate {
        capacity: ValueExpr,
        output: Local,
        success: Arm,
        failure: Arm,
    },
    If(Condition, Body, Body),
    Return(ValueExpr),
    Reserve {
        owner: Local,
        extra: ValueExpr,
        limit: ValueExpr,
        owner_field: usize,
        output: Local,
        success: Arm,
        failure: Arm,
    },
    AssertPrefix(Local),
    Impossible,
    Initialize {
        owner: Local,
        incoming: Local,
        returned: Local,
        success: Body,
        failure: Body,
    },
}

struct Arm {
    payload: Local,
    body: Body,
}

#[derive(Default)]
struct Body {
    steps: Vec<Step>,
    tail: Option<ValueExpr>,
}

/// Each allowed Move callee has a complete claim in this provider's proof
/// inventory. The caller reconstructs the instantiated premises. The envelope
/// admission checks all witnesses, including the independently scoped callees.
pub(crate) fn growth_judgments<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    operation: usize,
    move_helpers: &BTreeSet<usize>,
) -> Check<Vec<Judgment>> {
    storage_judgments(
        records,
        contract,
        provider,
        operation,
        move_helpers,
        None,
        None,
    )
}

pub(crate) fn reserve_judgments<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    operation: usize,
    move_helpers: &BTreeSet<usize>,
    scalar_helpers: &ScalarHelpers<'a>,
) -> Check<Vec<Judgment>> {
    storage_judgments(
        records,
        contract,
        provider,
        operation,
        move_helpers,
        Some(scalar_helpers),
        None,
    )
}

pub(crate) fn push_judgments<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    operation: usize,
    reserve_operations: &BTreeSet<usize>,
) -> Check<Vec<Judgment>> {
    storage_judgments(
        records,
        contract,
        provider,
        operation,
        &BTreeSet::new(),
        None,
        Some(reserve_operations),
    )
}

fn storage_judgments<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    operation: usize,
    move_helpers: &BTreeSet<usize>,
    scalar_helpers: Option<&ScalarHelpers<'a>>,
    reserves: Option<&BTreeSet<usize>>,
) -> Check<Vec<Judgment>> {
    let reserve = scalar_helpers.is_some();
    let push = reserves.is_some();
    if (reserve || push)
        && provider
            .constants
            .iter()
            .any(|constant| constant.name == "SizeOverflow")
    {
        return Err("allocation error variant is shadowed by a provider constant".into());
    }
    let interface = contract.functions.get(operation).ok_or(OUTSIDE)?;
    let mut bodies = provider
        .functions
        .iter()
        .filter(|function| function.name == interface.name);
    let function = bodies.next().ok_or(OUTSIDE)?;
    if bodies.next().is_some()
        || provider.contract != contract.name
        || interface.terminates
        || function.terminates
        || !interface.requires.is_empty()
        || !function.requires.is_empty()
        || function.ensures.is_some()
        || interface.effects != [Effect::HostIo]
        || !matches!(function.effects.as_slice(), [] | [Effect::HostIo])
    {
        return Err(OUTSIDE.into());
    }
    let mut declarations = Declarations::new(records)?;
    let types = &mut declarations.types;
    let mut declared = signature(interface, types)?;
    let actual = signature(function, types)?;
    let word = types.intern(Shape::Scalar(Ty::Unsigned(64)));
    let Shape::Result(storage, failure) = types.shapes[declared.result] else {
        return Err(OUTSIDE.into());
    };
    let Shape::Storage(element) = types.shapes[storage] else {
        return Err(OUTSIDE.into());
    };
    let Shape::Record(failure_record, _) = types.shapes[failure] else {
        return Err(OUTSIDE.into());
    };
    let expected: &[TypeId] = if push {
        &[storage, element, word]
    } else if reserve {
        &[storage, word, word]
    } else {
        &[storage, word]
    };
    if types.shapes[element] != Shape::Formal(0)
        || types.records[failure_record].fields.len() != if push { 3 } else { 2 }
        || declared.parameters.len() != 1
        || actual.parameters.len() != 1
        || declared.arguments != expected
        || actual.arguments != declared.arguments
        || actual.result != declared.result
    {
        return Err(OUTSIDE.into());
    }
    let error = types.intern(Shape::AllocationError);
    let fields = if push {
        vec![storage, element, error]
    } else {
        vec![storage, error]
    };
    let failure_owner = failure_owner(types, failure, &fields)?;
    let mut checker = Checker {
        types,
        arguments: declared.arguments,
        result: declared.result,
    };
    checker.specification(interface, &mut declared.scope)?;
    let ensure = spec::lower(
        &mut checker,
        &declared.scope,
        interface.ensures.as_ref().ok_or(OUTSIDE)?,
    )?;
    let mut lower = Lower {
        types,
        parameters: actual.parameters,
        provider,
        contract,
        move_helpers,
        word,
        storage,
        element,
        result: declared.result,
        next: 0,
        scalar_helpers,
        reserves,
        error,
    };
    let mut locals = Locals::new();
    for (parameter, ty) in function.params.iter().zip(actual.arguments) {
        lower.bind(&mut locals, &parameter.name, ty)?;
    }
    let source = function.body.as_ref().ok_or(OUTSIDE)?;
    crate::proof_budget::source_block_depth(source)?;
    let body = lower.block(source, &mut locals, Some(declared.result))?;
    if push && !push_body_profile(&body) {
        return Err(OUTSIDE.into());
    }
    if !reserve
        && !push
        && (!growth_body_profile(&body, failure_owner)
            || !spec::growth_postcondition(&ensure, failure_owner))
    {
        return Err(OUTSIDE.into());
    }
    eval::execute(body, lower.next, scalar_helpers, push, &ensure)
}

/// Verify the exact generic reserve theorem without selecting an element layout.
/// The caller separately establishes that the selected provider's evidence was
/// admitted and that its argument is a legal instance of the abstract Element.
pub(crate) fn reserve_summary<'a>(
    records: &'a [Record],
    operation: &'a crate::syntax::Function,
) -> Check<()> {
    let mut declarations = Declarations::new(records)?;
    inspect_reserve(operation, &mut declarations.types).map(|_| ())
}

pub(crate) fn grow_summary<'a>(
    records: &'a [Record],
    operation: &'a crate::syntax::Function,
) -> Check<()> {
    if outside_reserve_summary(operation) {
        return Err(OUTSIDE.into());
    }
    let mut declarations = Declarations::new(records)?;
    let types = &mut declarations.types;
    let Signature {
        parameters,
        mut scope,
        arguments,
        result,
    } = signature(operation, types)?;
    let Shape::Result(storage, failure) = types.shapes[result] else {
        return Err(OUTSIDE.into());
    };
    let Shape::Storage(element) = types.shapes[storage] else {
        return Err(OUTSIDE.into());
    };
    let word = types.intern(Shape::Scalar(Ty::Unsigned(64)));
    let error = types.intern(Shape::AllocationError);
    if arguments != [storage, word]
        || parameters.len() != 1
        || types.shapes[element] != Shape::Formal(0)
    {
        return Err(OUTSIDE.into());
    }
    let field = failure_owner(types, failure, &[storage, error])?;
    let mut checker = Checker {
        types,
        arguments,
        result,
    };
    checker.specification(operation, &mut scope)?;
    let claims = spec::lower(
        &mut checker,
        &scope,
        operation.ensures.as_ref().ok_or(OUTSIDE)?,
    )?;
    if !spec::growth_postcondition(&claims, field) {
        return Err(
            "checked grow declaration does not supply the required branching theorem".into(),
        );
    }
    Ok(())
}

fn inspect_reserve<'a>(
    callee: &'a crate::syntax::Function,
    types: &mut Types<'a>,
) -> Check<(TypeId, TypeId, usize)> {
    if outside_reserve_summary(callee) {
        return Err(OUTSIDE.into());
    }
    let Signature {
        parameters,
        mut scope,
        arguments,
        result,
    } = signature(callee, types)?;
    let Shape::Result(storage, failure) = types.shapes[result] else {
        return Err(OUTSIDE.into());
    };
    let Shape::Storage(element) = types.shapes[storage] else {
        return Err(OUTSIDE.into());
    };
    let word = types.intern(Shape::Scalar(Ty::Unsigned(64)));
    let error = types.intern(Shape::AllocationError);
    if arguments != [storage, word, word]
        || parameters.len() != 1
        || types.shapes[element] != Shape::Formal(0)
    {
        return Err(OUTSIDE.into());
    }
    let field = failure_owner(types, failure, &[storage, error])?;
    let mut checker = Checker {
        types,
        arguments,
        result,
    };
    checker.specification(callee, &mut scope)?;
    let claims = spec::lower(
        &mut checker,
        &scope,
        callee.ensures.as_ref().ok_or(OUTSIDE)?,
    )?;
    if !spec::matches_reserve(&claims, field) {
        return Err(
            "checked reserve declaration does not supply the required branching theorem".into(),
        );
    }
    Ok((storage, failure, field))
}

fn outside_reserve_summary(callee: &crate::syntax::Function) -> bool {
    !callee.requires.is_empty()
        || callee.terminates
        || callee.effects != [Effect::HostIo]
        || callee.body.is_some()
        || callee.type_parameter_domains.iter().any(Option::is_some)
}

fn failure_owner(types: &mut Types<'_>, ty: TypeId, required: &[TypeId]) -> Check<usize> {
    let Shape::Record(record, _) = types.shapes[ty] else {
        return Err(OUTSIDE.into());
    };
    if types.records[record].fields.len() != required.len() {
        return Err(OUTSIDE.into());
    }
    let actual = (0..required.len())
        .map(|field| types.field(ty, field))
        .collect::<Check<Vec<_>>>()?;
    if required.iter().any(|ty| !actual.contains(ty)) {
        return Err(OUTSIDE.into());
    }
    actual
        .iter()
        .position(|ty| ty == &required[0])
        .ok_or_else(|| OUTSIDE.into())
}

/// Match the common profile on typed local and field ordinals. Declaration
/// names and record initializer order carry no proof authority.
fn growth_body_profile(body: &Body, owner_field: usize) -> bool {
    let [
        Step::If(test, no_change, grow),
        Step::Allocate {
            capacity,
            output,
            success,
            failure,
        },
    ] = body.steps.as_slice()
    else {
        return false;
    };
    let is_local =
        |expr: &ValueExpr, id| matches!(expr, ValueExpr::Local(local) if local.slot == id);
    let is_capacity = |expr: &ValueExpr| matches!(expr, ValueExpr::Extent(local, Extent::Capacity) if local.slot == 0);
    let unchanged = match test.op {
        Comparison::LessEqual => is_local(&test.lhs, 1) && is_capacity(&test.rhs),
        Comparison::GreaterEqual => is_capacity(&test.lhs) && is_local(&test.rhs, 1),
        _ => false,
    };
    if !unchanged
        || !grow.steps.is_empty()
        || grow.tail.is_some()
        || !matches!(no_change.steps.as_slice(), [Step::Return(ValueExpr::Variant(0, owner))] if is_local(owner, 0))
        || !is_local(capacity, 1)
        || !success.body.steps.is_empty()
        || !success
            .body
            .tail
            .as_ref()
            .is_some_and(|value| is_local(value, success.payload.slot))
        || failure.body.tail.is_some()
    {
        return false;
    }
    let [Step::Return(ValueExpr::Variant(1, error))] = failure.body.steps.as_slice() else {
        return false;
    };
    let ValueExpr::Record(fields) = error.as_ref() else {
        return false;
    };
    if fields.len() != 2
        || fields.iter().any(|(ordinal, expr)| {
            !is_local(
                expr,
                if *ordinal == owner_field {
                    0
                } else {
                    failure.payload.slot
                },
            )
        })
    {
        return false;
    }
    matches!(body.tail.as_ref(), Some(ValueExpr::Variant(0, moved)) if matches!(moved.as_ref(),
        ValueExpr::Move { source, destination } if source.slot == 0 && destination.slot == output.slot))
}

/// Check the typed arm roles even when the proof establishes that append's
/// full arm cannot execute. An unreachable branch still has to type-check.
fn push_body_profile(body: &Body) -> bool {
    let [
        Step::Reserve {
            owner,
            extra: ValueExpr::Number(1),
            limit: ValueExpr::Local(limit),
            owner_field,
            output,
            success: ready,
            failure: rejected,
        },
        Step::AssertPrefix(prefix),
        Step::Initialize {
            owner: target,
            incoming,
            returned,
            success: stored,
            failure: full,
        },
    ] = body.steps.as_slice()
    else {
        return false;
    };
    let local = |expr: &ValueExpr, id| matches!(expr, ValueExpr::Local(local) if local.slot == id);
    if body.tail.is_some()
        || owner.slot != 0
        || limit.slot != 2
        || output.slot != prefix.slot
        || output.slot != target.slot
        || incoming.slot != 1
        || !ready.body.steps.is_empty()
        || !ready
            .body
            .tail
            .as_ref()
            .is_some_and(|value| local(value, ready.payload.slot))
        || !stored.steps.is_empty()
        || !matches!(stored.tail.as_ref(), Some(ValueExpr::Variant(0, owner)) if local(owner, output.slot))
        || !matches!(full.steps.as_slice(), [Step::Impossible])
        || rejected.body.tail.is_some()
    {
        return false;
    }
    let [Step::Return(ValueExpr::Variant(1, fields))] = rejected.body.steps.as_slice() else {
        return false;
    };
    let ValueExpr::Record(rejection_fields) = fields.as_ref() else {
        return false;
    };
    let Some(ValueExpr::Variant(1, retained)) = full.tail.as_ref() else {
        return false;
    };
    let ValueExpr::Record(full_fields) = retained.as_ref() else {
        return false;
    };
    let projected = |expr: &ValueExpr, expected| {
        matches!(expr, ValueExpr::Field(place, field)
        if place.slot == rejected.payload.slot && *field == expected)
    };
    rejection_fields.iter().any(|(_, value)| local(value, 1))
        && rejection_fields
            .iter()
            .any(|(_, value)| projected(value, *owner_field))
        && rejection_fields
            .iter()
            .any(|(_, value)| projected(value, 1 - *owner_field))
        && full_fields
            .iter()
            .any(|(_, value)| local(value, output.slot))
        && full_fields
            .iter()
            .any(|(_, value)| local(value, returned.slot))
        && full_fields
            .iter()
            .any(|(_, value)| matches!(value, ValueExpr::Overflow))
}

struct Lower<'a, 'source> {
    types: &'a mut Types<'source>,
    parameters: TypeParameters<'source>,
    provider: &'source Implementation,
    contract: &'source Contract,
    move_helpers: &'a BTreeSet<usize>,
    scalar_helpers: Option<&'a ScalarHelpers<'source>>,
    reserves: Option<&'a BTreeSet<usize>>,
    word: TypeId,
    storage: TypeId,
    element: TypeId,
    result: TypeId,
    error: TypeId,
    next: usize,
}

impl<'source> Lower<'_, 'source> {
    fn bind(
        &mut self,
        scope: &mut Locals<'source>,
        name: &'source str,
        ty: TypeId,
    ) -> Check<Local> {
        if self.next >= 24 || matches!(name, "_" | "result") {
            return Err(OUTSIDE.into());
        }
        let local = Local {
            slot: self.next,
            ty,
            mutable: false,
        };
        self.next += 1;
        if scope.insert(name, local).is_some() {
            return Err("duplicate logical storage local".into());
        }
        Ok(local)
    }

    fn local(&self, scope: &Locals<'source>, expr: &Expr, ty: Option<TypeId>) -> Check<Local> {
        let Expr::Name(name) = expr else {
            return Err(OUTSIDE.into());
        };
        let local = *scope.get(name.as_str()).ok_or(OUTSIDE)?;
        if ty.is_some_and(|ty| local.ty != ty) {
            return Err("wrong logical storage local type".into());
        }
        Ok(local)
    }

    fn parameter(&mut self, args: &[crate::syntax::Type]) -> Check<()> {
        let [element] = args else {
            return Err(OUTSIDE.into());
        };
        if self.types.resolve(element, &self.parameters, 64)? != self.element {
            return Err(OUTSIDE.into());
        }
        Ok(())
    }

    fn block(
        &mut self,
        block: &'source Block,
        scope: &mut Locals<'source>,
        expected: Option<TypeId>,
    ) -> Check<Body> {
        let mut steps = Vec::new();
        for statement in &block.statements {
            let step = match statement {
                Statement::Let { name, ty, value } | Statement::LetMutable { name, ty, value } => {
                    let mutable = matches!(statement, Statement::LetMutable { .. });
                    if mutable && self.reserves.is_none() {
                        return Err(OUTSIDE.into());
                    }
                    let annotation = ty
                        .as_ref()
                        .map(|ty| self.types.resolve(ty, &self.parameters, 64))
                        .transpose()?;
                    if let Expr::Match { value, arms } = value {
                        self.match_binding(scope, name, annotation, mutable, value, arms)?
                    } else if let Some((callee, args)) = self.scalar_call(value, scope)? {
                        if annotation.is_some_and(|ty| ty != self.word) {
                            return Err(OUTSIDE.into());
                        }
                        Step::ScalarCall(self.bind(scope, name, self.word)?, callee, args)
                    } else {
                        let (value, ty) = self.value(value, scope, annotation)?;
                        Step::Bind(self.bind(scope, name, ty)?, value)
                    }
                }
                Statement::Expr(Expr::If {
                    condition,
                    then_block,
                    else_block,
                }) => {
                    let condition = self.condition(condition, scope)?;
                    let yes = self.block(then_block, &mut scope.clone(), None)?;
                    let no = else_block
                        .as_ref()
                        .map(|body| self.block(body, &mut scope.clone(), None))
                        .transpose()?
                        .unwrap_or_default();
                    if yes.tail.is_some() || no.tail.is_some() {
                        return Err(OUTSIDE.into());
                    }
                    Step::If(condition, yes, no)
                }
                Statement::Return(expr, _) => {
                    Step::Return(self.value(expr, scope, Some(self.result))?.0)
                }
                Statement::Assert(expr) if self.reserves.is_some() => {
                    if matches!(expr, Expr::Bool(false)) {
                        Step::Impossible
                    } else {
                        Step::AssertPrefix(self.prefix_assertion(expr, scope)?)
                    }
                }
                _ => return Err(OUTSIDE.into()),
            };
            steps.push(step);
        }
        if let Some(Expr::Match { value, arms }) = block.tail.as_deref()
            && expected == Some(self.result)
            && self.reserves.is_some()
        {
            steps.push(self.initialize(value, arms, scope)?);
            return Ok(Body { steps, tail: None });
        }
        let tail = block
            .tail
            .as_deref()
            .map(|tail| self.value(tail, scope, expected).map(|value| value.0))
            .transpose()?;
        Ok(Body { steps, tail })
    }

    fn condition(&mut self, expr: &Expr, scope: &Locals<'source>) -> Check<Condition> {
        let Expr::Binary(op, lhs, rhs, _) = expr else {
            return Err(OUTSIDE.into());
        };
        let op = ordering(*op)?;
        Ok(Condition {
            op,
            lhs: self.value(lhs, scope, Some(self.word))?.0,
            rhs: self.value(rhs, scope, Some(self.word))?.0,
        })
    }

    fn scalar_call(
        &mut self,
        expression: &Expr,
        scope: &Locals<'source>,
    ) -> Check<Option<(usize, Vec<ValueExpr>)>> {
        let Some(helpers) = self.scalar_helpers else {
            return Ok(None);
        };
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expression
        else {
            return Ok(None);
        };
        let [name] = path.as_slice() else {
            return Ok(None);
        };
        let Some((index, (_, function))) = helpers
            .iter()
            .enumerate()
            .find(|(_, (key, _))| **key == name)
        else {
            return Ok(None);
        };
        if !type_arguments.is_empty()
            || crate::elaborate::builtin(name)
            || self
                .provider
                .functions
                .iter()
                .any(|candidate| &candidate.name == name)
            || self
                .provider
                .externals
                .iter()
                .any(|candidate| &candidate.declaration.name == name)
            || self
                .provider
                .private_functions
                .iter()
                .filter(|candidate| {
                    &candidate.name == name
                        && candidate.type_parameters.is_empty()
                        && candidate.params.len() == args.len()
                })
                .count()
                != 1
            || function.parameters != args.len()
            || function.result != Ty::Unsigned(64)
            || function
                .locals
                .iter()
                .take(function.parameters)
                .any(|&ty| ty != Ty::Unsigned(64))
        {
            return Err(OUTSIDE.into());
        }
        let args = args
            .iter()
            .map(|arg| self.value(arg, scope, Some(self.word)).map(|typed| typed.0))
            .collect::<Check<Vec<_>>>()?;
        Ok(Some((index, args)))
    }

    fn match_binding(
        &mut self,
        scope: &mut Locals<'source>,
        name: &'source str,
        annotation: Option<TypeId>,
        mutable: bool,
        value: &'source Expr,
        arms: &'source [(crate::syntax::Pattern, Block)],
    ) -> Check<Step> {
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = value
        else {
            return Err(OUTSIDE.into());
        };
        if annotation.is_some_and(|ty| ty != self.storage) {
            return Err(OUTSIDE.into());
        }
        self.parameter(type_arguments)?;
        let mut is_reserve = None;
        let failure_type = if path == &["allocate"] {
            self.error
        } else {
            let [name] = path.as_slice() else {
                return Err(OUTSIDE.into());
            };
            let (failure, field) = self.reserve_call(name)?;
            is_reserve = Some(field);
            failure
        };
        let mut success = None;
        let mut failure = None;
        for (pattern, body) in arms {
            let (variant, parameters) = pattern.parts();
            let [Some(parameter)] = parameters.as_slice() else {
                return Err(OUTSIDE.into());
            };
            let (ty, arm) = match variant {
                "Success" if success.is_none() => (self.storage, &mut success),
                "Error" if failure.is_none() => (failure_type, &mut failure),
                _ => return Err(OUTSIDE.into()),
            };
            let mut branch = scope.clone();
            let payload = self.bind(&mut branch, parameter, ty)?;
            let body = self.block(body, &mut branch, Some(self.storage))?;
            *arm = Some(Arm { payload, body });
        }
        let (success, failure) = (success.ok_or(OUTSIDE)?, failure.ok_or(OUTSIDE)?);
        // Resolve call arguments before introducing the result binding.
        let mut output = Local {
            slot: self.next,
            ty: self.storage,
            mutable,
        };
        let step = if let Some(owner_field) = is_reserve {
            let [owner, extra, limit] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            Step::Reserve {
                owner: self.local(scope, owner, Some(self.storage))?,
                extra: self.value(extra, scope, Some(self.word))?.0,
                limit: self.value(limit, scope, Some(self.word))?.0,
                owner_field,
                output,
                success,
                failure,
            }
        } else {
            let [capacity] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            Step::Allocate {
                capacity: self.value(capacity, scope, Some(self.word))?.0,
                output,
                success,
                failure,
            }
        };
        output = self.bind(scope, name, self.storage)?;
        scope.get_mut(name).unwrap().mutable = mutable;
        debug_assert_eq!(output.slot + 1, self.next);
        Ok(step)
    }

    fn reserve_call(&mut self, name: &str) -> Check<(TypeId, usize)> {
        let allowed = self.reserves.ok_or(OUTSIDE)?;
        if crate::elaborate::builtin(name)
            || self
                .provider
                .private_functions
                .iter()
                .any(|function| function.name == name)
            || self
                .provider
                .externals
                .iter()
                .any(|function| function.declaration.name == name)
            || self
                .provider
                .functions
                .iter()
                .filter(|function| function.name == name)
                .count()
                != 1
        {
            return Err(OUTSIDE.into());
        }
        let mut candidates = self
            .contract
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let (id, callee) = candidates.next().ok_or(OUTSIDE)?;
        if candidates.next().is_some() || !allowed.contains(&id) {
            return Err(OUTSIDE.into());
        }
        let (storage, failure, owner_field) = inspect_reserve(callee, self.types)?;
        if storage != self.storage {
            return Err(OUTSIDE.into());
        }
        Ok((failure, owner_field))
    }

    fn prefix_assertion(&self, expr: &Expr, scope: &Locals<'source>) -> Check<Local> {
        fn old(value: &Expr) -> Check<&Expr> {
            let Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } = value
            else {
                return Err(OUTSIDE.into());
            };
            match args.as_slice() {
                [saved] if path == &["old"] && type_arguments.is_empty() => Ok(saved),
                _ => Err(OUTSIDE.into()),
            }
        }
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expr
        else {
            return Err(OUTSIDE.into());
        };
        let [left, right, Expr::Number(0), count] = args.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let (current, entry) = if let Ok(entry) = old(left) {
            (right, entry)
        } else {
            (left, old(right)?)
        };
        let Expr::Length(owner) = old(count)? else {
            return Err(OUTSIDE.into());
        };
        if path != &["same_elements_range"]
            || !type_arguments.is_empty()
            || self.local(scope, entry, Some(self.storage))?.slot != 0
            || self.local(scope, owner, Some(self.storage))?.slot != 0
        {
            return Err(OUTSIDE.into());
        }
        self.local(scope, current, Some(self.storage))
    }

    fn initialize(
        &mut self,
        expr: &Expr,
        arms: &'source [(crate::syntax::Pattern, Block)],
        scope: &Locals<'source>,
    ) -> Check<Step> {
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expr
        else {
            return Err(OUTSIDE.into());
        };
        let [owner, incoming] = args.as_slice() else {
            return Err(OUTSIDE.into());
        };
        if path != &["try_initialize_next"] || !type_arguments.is_empty() {
            return Err(OUTSIDE.into());
        }
        let owner = self.local(scope, owner, Some(self.storage))?;
        let incoming = self.local(scope, incoming, Some(self.element))?;
        if !owner.mutable {
            return Err("initialization requires a mutable storage owner".into());
        }
        let mut after_call = scope.clone();
        after_call.retain(|_, local| local.slot != incoming.slot);
        let mut success = None;
        let mut failure = None;
        for (pattern, body) in arms {
            let (variant, payload) = pattern.parts();
            match (variant, payload.as_slice()) {
                ("Success", [discard])
                    if success.is_none() && discard.is_none_or(|name| name == "_") =>
                {
                    success = Some(self.block(body, &mut after_call.clone(), Some(self.result))?)
                }
                ("Error", [Some(name)]) if failure.is_none() => {
                    let mut branch = after_call.clone();
                    let local = self.bind(&mut branch, name, self.element)?;
                    failure = Some((local, self.block(body, &mut branch, Some(self.result))?));
                }
                _ => return Err(OUTSIDE.into()),
            }
        }
        let (returned, failure) = failure.ok_or(OUTSIDE)?;
        Ok(Step::Initialize {
            owner,
            incoming,
            returned,
            success: success.ok_or(OUTSIDE)?,
            failure,
        })
    }

    fn value(
        &mut self,
        expr: &Expr,
        scope: &Locals<'source>,
        expected: Option<TypeId>,
    ) -> Check<(ValueExpr, TypeId)> {
        let (value, ty) = match expr {
            Expr::Name(name)
                if name == "SizeOverflow"
                    && expected == Some(self.error)
                    && !scope.contains_key(name.as_str())
                    && (self.scalar_helpers.is_some() || self.reserves.is_some()) =>
            {
                (ValueExpr::Overflow, self.error)
            }
            Expr::Name(_) => {
                let local = self.local(scope, expr, expected)?;
                (ValueExpr::Local(local), local.ty)
            }
            Expr::Number(value) => (ValueExpr::Number(*value), self.word),
            Expr::Binary(op @ (Op::Add | Op::Subtract), lhs, rhs, _)
                if self.scalar_helpers.is_some() =>
            {
                (
                    ValueExpr::Arithmetic(
                        *op,
                        Box::new(self.value(lhs, scope, Some(self.word))?.0),
                        Box::new(self.value(rhs, scope, Some(self.word))?.0),
                    ),
                    self.word,
                )
            }
            Expr::Length(owner) => (
                ValueExpr::Extent(
                    self.local(scope, owner, Some(self.storage))?,
                    Extent::Length,
                ),
                self.word,
            ),
            Expr::Field(owner, field) if field == "capacity" => (
                ValueExpr::Extent(
                    self.local(scope, owner, Some(self.storage))?,
                    Extent::Capacity,
                ),
                self.word,
            ),
            Expr::Field(base, field) if self.reserves.is_some() => {
                let place = self.local(scope, base, None)?;
                let Shape::Record(record, _) = self.types.shapes[place.ty] else {
                    return Err(OUTSIDE.into());
                };
                let ordinal = self.types.records[record]
                    .fields
                    .iter()
                    .position(|candidate| candidate.name == *field)
                    .ok_or(OUTSIDE)?;
                (
                    ValueExpr::Field(place, ordinal),
                    self.types.field(place.ty, ordinal)?,
                )
            }
            Expr::Record {
                qualifier: None,
                name,
                fields,
            } => {
                let ty = expected.ok_or(OUTSIDE)?;
                let Shape::Record(record, _) = self.types.shapes[ty] else {
                    return Err(OUTSIDE.into());
                };
                let declaration = &self.types.records[record];
                if name != &declaration.name || fields.len() != declaration.fields.len() {
                    return Err(OUTSIDE.into());
                }
                let mut seen = BTreeSet::new();
                let mut assigned = Vec::new();
                for (name, value) in fields {
                    let field = declaration
                        .fields
                        .iter()
                        .position(|field| &field.name == name)
                        .ok_or(OUTSIDE)?;
                    if !seen.insert(field) {
                        return Err(OUTSIDE.into());
                    }
                    let field_ty = self.types.field(ty, field)?;
                    assigned.push((field, self.value(value, scope, Some(field_ty))?.0));
                }
                (ValueExpr::Record(assigned), ty)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } => {
                let [name] = path.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                if matches!(name.as_str(), "Success" | "Error") {
                    let [value] = args.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    if !type_arguments.is_empty() {
                        return Err(OUTSIDE.into());
                    }
                    let ty = expected.ok_or(OUTSIDE)?;
                    let Shape::Result(success, failure) = self.types.shapes[ty] else {
                        return Err(OUTSIDE.into());
                    };
                    let tag = usize::from(name == "Error");
                    let payload = self
                        .value(value, scope, Some(if tag == 0 { success } else { failure }))?
                        .0;
                    (ValueExpr::Variant(tag, Box::new(payload)), ty)
                } else {
                    self.parameter(type_arguments)?;
                    (self.move_call(name, args, scope)?, self.storage)
                }
            }
            _ => return Err(OUTSIDE.into()),
        };
        if expected.is_some_and(|expected| expected != ty) {
            return Err("wrong storage expression type".into());
        }
        Ok((value, ty))
    }

    fn move_call(
        &mut self,
        name: &str,
        args: &[Expr],
        scope: &Locals<'source>,
    ) -> Check<ValueExpr> {
        let [first, second] = args else {
            return Err(OUTSIDE.into());
        };
        let first = self.local(scope, first, Some(self.storage))?;
        let second = self.local(scope, second, Some(self.storage))?;
        if first.slot == second.slot
            || crate::elaborate::builtin(name)
            || self
                .provider
                .functions
                .iter()
                .any(|function| function.name == name)
            || self
                .provider
                .externals
                .iter()
                .any(|external| external.declaration.name == name)
        {
            return Err(OUTSIDE.into());
        }
        let mut candidates = self
            .provider
            .private_functions
            .iter()
            .enumerate()
            .filter(|(_, helper)| helper.name == name);
        let (id, helper) = candidates.next().ok_or(OUTSIDE)?;
        if candidates.next().is_some() || !self.move_helpers.contains(&id) {
            return Err(OUTSIDE.into());
        }
        let Signature {
            mut scope,
            arguments,
            result,
            ..
        } = signature(helper, self.types)?;
        if arguments != [self.storage, self.storage] || result != self.storage {
            return Err(OUTSIDE.into());
        }
        let mut checker = Checker {
            types: self.types,
            arguments,
            result,
        };
        checker.specification(helper, &mut scope)?;
        let mut requires = Vec::new();
        for requirement in &helper.requires {
            lower_clause(&mut checker, &scope, true, requirement, &mut requires)?;
        }
        let mut ensures = Vec::new();
        lower_clause(
            &mut checker,
            &scope,
            false,
            helper.ensures.as_ref().ok_or(OUTSIDE)?,
            &mut ensures,
        )?;
        let (source, destination) = if move_destination(&requires, &ensures)? == 1 {
            (first, second)
        } else {
            (second, first)
        };
        Ok(ValueExpr::Move {
            source,
            destination,
        })
    }
}

fn ordering(op: Op) -> Check<Comparison> {
    Ok(match op {
        Op::Less => Comparison::Less,
        Op::LessEqual => Comparison::LessEqual,
        Op::Greater => Comparison::Greater,
        Op::GreaterEqual => Comparison::GreaterEqual,
        _ => return Err(OUTSIDE.into()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_source;

    const VEC: &str = include_str!("../../library/collections/vec/vec.truss");
    const INLINE: &str = include_str!("../../library/collections/vec/inline/inline_vec.truss");

    fn judgments(contract: &str, provider: &str, include_move: bool) -> Check<Vec<Judgment>> {
        let contract = parse_source(contract)?;
        let provider = parse_source(provider)?;
        let implementation = &provider.implementations[0];
        let movement = implementation
            .private_functions
            .iter()
            .position(|function| function.name == "move_to" || function.name == "relocate")
            .unwrap();
        let mut helpers = BTreeSet::new();
        if include_move {
            let proofs = super::super::transfer_judgments(
                &contract.records,
                &contract.contracts[0],
                implementation,
                movement,
            )?;
            for root in proofs {
                root.replay(&root.prove()?)?;
            }
            helpers.insert(movement);
        }
        let operation = contract.contracts[0]
            .functions
            .iter()
            .position(|function| function.name == "grow")
            .unwrap();
        growth_judgments(
            &contract.records,
            &contract.contracts[0],
            implementation,
            operation,
            &helpers,
        )
    }

    #[test]
    fn proves_the_actual_vec_grow_outcomes_before_layout() {
        assert!(judgments(VEC, INLINE, true).unwrap().is_empty());
        let changed = INLINE
            .replace("move_to", "relocate")
            .replace("let grown = match", "let fresh: Storage<Element> = match")
            .replace("vector, grown))", "vector, fresh))")
            .replace(
                "if minimum <= vector.capacity",
                "if vector.capacity >= minimum",
            )
            .replace(
                "original: vector, reason: reason",
                "reason: reason, original: vector",
            );
        assert!(judgments(VEC, &changed, true).unwrap().is_empty());
    }

    #[test]
    fn rejects_wrong_growth_effects_and_failure_provenance() {
        assert!(judgments(VEC, INLINE, false).is_err());
        for changed in [
            INLINE.replace(
                "allocate<Element>(minimum)",
                "allocate<Element>(vector.capacity)",
            ),
            INLINE.replace("reason: reason }) },", "reason: SizeOverflow }) },"),
            INLINE.replace("Success(move_to<Element>(vector, grown))", "Success(grown)"),
            INLINE.replace(
                "move_to<Element>(vector, grown)",
                "move_to<Element>(grown, vector)",
            ),
            INLINE.replace(
                "if minimum <= vector.capacity",
                "if minimum > vector.capacity",
            ),
        ] {
            assert_ne!(changed, INLINE);
            let rejected = match judgments(VEC, &changed, true) {
                Ok(proofs) => proofs.iter().any(|root| root.prove().is_err()),
                Err(_) => true,
            };
            assert!(rejected, "accepted altered growth source: {changed}",);
        }
        let contract = VEC.replace(
            "to_natural(minimum) * storage_element_bytes(vector)",
            "to_natural(old(vector.capacity)) * storage_element_bytes(vector)",
        );
        assert!(judgments(&contract, INLINE, true).is_err());
    }
}

#[cfg(test)]
mod reserve_tests {
    use super::*;
    use crate::parser::parse_source;
    use truss::digest::Digest;

    const VEC: &str = include_str!("../../library/collections/vec/vec.truss");
    const INLINE: &str = include_str!("../../library/collections/vec/inline/inline_vec.truss");

    pub(super) fn judgments(source: &str) -> Check<Vec<Judgment>> {
        let contract = parse_source(VEC)?;
        let source = parse_source(source)?;
        let provider = &source.implementations[0];
        let id = provider
            .private_functions
            .iter()
            .position(|clause| clause.name == "move_to")
            .unwrap();
        let arithmetic = provider
            .private_functions
            .iter()
            .find(|clause| clause.name == "growth_capacity")
            .unwrap();
        let provider_scope = (String::from("test/inline"), String::new());
        let contract_scope = (String::from("test/vec"), String::from("1.0.0"));
        let identity = Digest::from_bytes([0; 32]);
        let binding = crate::elaborate::Binding {
            contract: &contract.contracts[0],
            contract_records: &contract.records,
            contract_enums: &contract.tagged_enums,
            contract_constants: &contract.constants,
            provider,
            frame_threshold: None,
            declaring: None,
            contract_scope: &contract_scope,
            provider_scope: &provider_scope,
            provider_definition_id: identity,
        };
        let typed = crate::elaborate::elaborate_package(
            &source,
            &[binding],
            false,
            Some((&provider_scope.0, identity)),
            None,
            false,
        )
        .map_err(String::from)?;
        let typed_arithmetic = typed
            .functions
            .iter()
            .find(|function| function.name == arithmetic.name)
            .ok_or(OUTSIDE)?;
        let (_, judgment) = crate::portable_affine::function_subject(
            Digest::from_bytes([0; 32]),
            &typed,
            typed_arithmetic,
            &BTreeSet::new(),
            &std::collections::BTreeMap::new(),
            None,
        )?;
        for root in judgment {
            root.replay(&root.prove().map_err(|error| {
                format!("scalar helper {}: {error}", Digest::from_bytes(root.key))
            })?)?;
        }
        for root in super::super::transfer_judgments(
            &contract.records,
            &contract.contracts[0],
            provider,
            id,
        )? {
            root.replay(&root.prove()?)?;
        }
        let operation = contract.contracts[0]
            .functions
            .iter()
            .position(|function| function.name == "reserve_extra")
            .unwrap();
        reserve_judgments(
            &contract.records,
            &contract.contracts[0],
            provider,
            operation,
            &BTreeSet::from([id]),
            &BTreeMap::from([(arithmetic.name.as_str(), typed_arithmetic)]),
        )
    }

    #[test]
    fn proves_real_reserve_overflow_and_allocation_paths() {
        let roots = judgments(INLINE).unwrap();
        assert_eq!(roots.len(), 6);
        for root in roots {
            root.replay(&root.prove().unwrap()).unwrap();
        }
    }

    #[test]
    fn rejects_wrong_reservation_guards_and_rejection_sources() {
        for source in [
            INLINE.replace("if extra > limit - length", "if extra < limit - length"),
            INLINE.replace("allocate<Element>(minimum)", "allocate<Element>(required)"),
            INLINE.replace("reason: reason }) },", "reason: SizeOverflow }) },"),
            INLINE.replace(
                "growth_capacity(capacity, required, limit)",
                "growth_capacity(required, capacity, limit)",
            ),
        ] {
            assert_ne!(source, INLINE);
            let rejected = match judgments(&source) {
                Ok(roots) => roots.iter().any(|root| root.prove().is_err()),
                Err(_) => true,
            };
            assert!(rejected, "accepted altered reserve operation: {source}");
        }
    }
}

#[cfg(test)]
mod push_tests {
    use super::*;
    use crate::parser::parse_source;

    const VEC: &str = include_str!("../../library/collections/vec/vec.truss");
    const INLINE: &str = include_str!("../../library/collections/vec/inline/inline_vec.truss");

    fn judgments(contract: &str, source: &str, include_reserve: bool) -> Check<Vec<Judgment>> {
        let contract = parse_source(contract)?;
        let source = parse_source(source)?;
        let operation = |name| {
            contract.contracts[0]
                .functions
                .iter()
                .position(|method| method.name == name)
                .unwrap()
        };
        let reserves = if include_reserve {
            BTreeSet::from([operation("reserve_extra")])
        } else {
            BTreeSet::new()
        };
        push_judgments(
            &contract.records,
            &contract.contracts[0],
            &source.implementations[0],
            operation("push"),
            &reserves,
        )
    }

    #[test]
    fn proves_actual_push_prefix_and_incoming_owner_before_layout() {
        for root in reserve_tests::judgments(INLINE).unwrap() {
            root.replay(&root.prove().unwrap()).unwrap();
        }
        let roots = judgments(VEC, INLINE, true).unwrap();
        assert_eq!(roots.len(), 6);
        for root in roots {
            root.replay(&root.prove().unwrap()).unwrap();
        }
    }

    #[test]
    fn rejects_uncovered_or_weakened_reserve_and_altered_push_frames() {
        assert!(judgments(VEC, INLINE, false).is_err());
        let weaker = VEC.replace("and ready.capacity <= limit", "");
        assert_ne!(weaker, VEC);
        assert!(judgments(&weaker, INLINE, true).is_err());
        let reused = INLINE.replace(
            "incoming: value, reason: SizeOverflow",
            "incoming: incoming, reason: SizeOverflow",
        );
        assert_ne!(reused, INLINE);
        assert!(judgments(VEC, &reused, true).is_err());
        for source in [
            INLINE.replace(
                "reserve_extra<Element>(vector, 1, limit)",
                "reserve_extra<Element>(vector, 0, limit)",
            ),
            INLINE.replace(
                "original: failure.original, incoming: incoming, reason: failure.reason",
                "original: failure.original, incoming: incoming, reason: SizeOverflow",
            ),
            INLINE.replace(
                "same_elements_range(ready, old(vector), 0, old(vector.len))",
                "same_elements_range(ready, old(vector), 1, old(vector.len))",
            ),
            INLINE.replace("let mutable ready = match", "let ready = match"),
        ] {
            assert_ne!(source, INLINE);
            let rejected = match judgments(VEC, &source, true) {
                Ok(roots) => roots.iter().any(|root| root.prove().is_err()),
                Err(_) => true,
            };
            assert!(rejected, "accepted altered push source: {source}");
        }
    }
}

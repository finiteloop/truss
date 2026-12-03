// Copyright Bret Taylor

//! Affine scalar call premises in the native validator's path model.

use crate::{
    linear::Linear,
    proof::{Comparison, Predicate, Term},
};

use super::{Budget, Check, Path, Relation, limit, restrict};

pub(super) enum Parameter {
    Scalar(Linear),
    Slice(Linear),
    Other,
}

pub(super) fn assume_requirements(
    path: Path,
    requirements: &[Predicate],
    arguments: &[Linear],
) -> Check<Vec<Path>> {
    assume_call_requirements(path, requirements, &scalar_parameters(arguments))
}

pub(super) fn assume_call_requirements(
    path: Path,
    requirements: &[Predicate],
    arguments: &[Parameter],
) -> Check<Vec<Path>> {
    let mut budget = Budget(super::MAX_STEPS);
    let mut paths = vec![path];
    for requirement in requirements {
        let mut next = Vec::new();
        for path in paths {
            next.extend(assume(&path, requirement, arguments, true, &mut budget)?);
            limit(&next)?;
        }
        paths = next;
    }
    Ok(paths)
}

pub(super) fn check_requirements(
    path: &Path,
    requirements: &[Predicate],
    arguments: &[Linear],
) -> Check<()> {
    check_call_requirements(path, requirements, &scalar_parameters(arguments))
}

pub(super) fn check_call_requirements(
    path: &Path,
    requirements: &[Predicate],
    arguments: &[Parameter],
) -> Check<()> {
    let mut budget = Budget(super::MAX_STEPS);
    for requirement in requirements {
        if !assume(path, requirement, arguments, false, &mut budget)?.is_empty() {
            return Err("call precondition is not established on the checked path".into());
        }
    }
    Ok(())
}

fn scalar_parameters(arguments: &[Linear]) -> Vec<Parameter> {
    arguments.iter().cloned().map(Parameter::Scalar).collect()
}

fn parameter(arguments: &[Parameter], id: usize) -> Check<Linear> {
    match arguments.get(id) {
        Some(Parameter::Scalar(value)) => Ok(value.clone()),
        _ => Err("native call precondition requires a scalar parameter".into()),
    }
}

fn term(expression: &Term, arguments: &[Parameter], budget: &mut Budget) -> Check<Linear> {
    budget.step()?;
    match expression {
        Term::Constant(value) => Ok(Linear::constant(*value)),
        Term::CallCount | Term::CallReturnSum | Term::CallCaptureSum => Ok(Linear::constant(0)),
        Term::Local(id) => parameter(arguments, *id),
        Term::Length(id) => match arguments.get(*id) {
            Some(Parameter::Slice(length)) => Ok(length.clone()),
            _ => Err("native call precondition requires a slice parameter".into()),
        },
        Term::Old(expression) => term(expression, arguments, budget),
        Term::Add(left, right) => {
            term(left, arguments, budget)?.add(term(right, arguments, budget)?)
        }
        Term::Subtract(left, right) => {
            term(left, arguments, budget)?.sub(term(right, arguments, budget)?)
        }
        Term::Multiply(left, right) => {
            let left = term(left, arguments, budget)?;
            let right = term(right, arguments, budget)?;
            if left.terms.is_empty() {
                right.scale(left.constant)
            } else if right.terms.is_empty() {
                left.scale(right.constant)
            } else {
                Err("native call precondition multiplication is not affine".into())
            }
        }
        _ => Err("native call precondition uses non-scalar storage".into()),
    }
}

fn assume(
    path: &Path,
    predicate: &Predicate,
    arguments: &[Parameter],
    truth: bool,
    budget: &mut Budget,
) -> Check<Vec<Path>> {
    budget.step()?;
    match predicate {
        Predicate::Unchanged(_) => Err("unchanged is outside native call preconditions".into()),
        Predicate::ResultMatch { .. } => {
            Err("result matching is outside native call preconditions".into())
        }
        Predicate::StableFile(_) => {
            Err("stable-file premises require an explicit host audit".into())
        }
        Predicate::CaptureBytes { .. }
        | Predicate::CaptureProjection { .. }
        | Predicate::CaptureExtent { .. }
        | Predicate::CaptureArgument { .. }
        | Predicate::CaptureResult { .. } => {
            Err("byte captures are local to source assertions".into())
        }
        Predicate::SameBytes { .. } => {
            Err("same_bytes is outside native call preconditions".into())
        }
        Predicate::SameAllocation { .. } => {
            Err("same_allocation is outside native call preconditions".into())
        }
        Predicate::SameElements { .. } => {
            Err("same_elements is outside native call preconditions".into())
        }
        Predicate::SameElementsRange { .. } => {
            Err("same_elements_range is outside native call preconditions".into())
        }
        Predicate::StoredElement { .. } => {
            Err("stored_element is outside native call preconditions".into())
        }
        Predicate::SameElementValue { .. } => {
            Err("same_element_value is outside native call preconditions".into())
        }
        Predicate::MappedElements(_) => {
            Err("mapped_elements is outside native call preconditions".into())
        }
        Predicate::SameElementsExcept { .. } => {
            Err("same_elements_except is outside native call preconditions".into())
        }
        Predicate::Quantified(_) => Err("bounded quantification requires a source audit".into()),
        Predicate::RadixFits(_) => Err("radix_fits is outside native call preconditions".into()),
        Predicate::BytePatternAbsent(_) => {
            Err("byte pattern absence is outside native call preconditions".into())
        }
        Predicate::EscapedPrefix(_) => {
            Err("escaped_prefix is outside native call preconditions".into())
        }
        Predicate::ComputedBytes(_) | Predicate::BlockDigest(_) => {
            Err("deterministic byte results require a checked source interface".into())
        }
        Predicate::OpaqueModel(_) => {
            Err("opaque model premises require a checked source interface".into())
        }
        Predicate::BlockHistory(_) => {
            Err("block_history is outside native call preconditions".into())
        }
        Predicate::RadixFold(_) | Predicate::RadixFoldPair(_) | Predicate::FoldPrefix(_) => {
            Err("radix_fold is outside native call preconditions".into())
        }
        Predicate::RowPrefix(_)
        | Predicate::ProbeIndex(_)
        | Predicate::ChainIndex(_)
        | Predicate::AllocationRejected { .. }
        | Predicate::ProbeVacancy(_)
        | Predicate::SequencePrefix(_)
        | Predicate::Pairs(_)
        | Predicate::PairSum(_)
        | Predicate::LexWitness(_) => {
            Err("sequence universals are outside native call preconditions".into())
        }
        Predicate::Truth(value) => Ok((*value == truth)
            .then(|| path.clone())
            .into_iter()
            .collect()),
        Predicate::Boolean(id) => restrict(
            path,
            &parameter(arguments, *id)?,
            if truth { Relation::Ne } else { Relation::Eq },
        ),
        Predicate::Old(predicate) => assume(path, predicate, arguments, truth, budget),
        Predicate::Compare(op, left, right) => {
            let difference = term(left, arguments, budget)?.sub(term(right, arguments, budget)?)?;
            let relation = match op {
                Comparison::Equal => Relation::Eq,
                Comparison::NotEqual => Relation::Ne,
                Comparison::Less => Relation::Lt,
                Comparison::LessEqual => Relation::Le,
                Comparison::Greater => Relation::Gt,
                Comparison::GreaterEqual => Relation::Ge,
            };
            restrict(
                path,
                &difference,
                if truth { relation } else { relation.negate() },
            )
        }
        Predicate::And(left, right) | Predicate::Or(left, right) => {
            let both = matches!(predicate, Predicate::And(..)) == truth;
            let mut paths = if both {
                Vec::new()
            } else {
                assume(path, left, arguments, truth, budget)?
            };
            for prefix in assume(
                path,
                left,
                arguments,
                if both { truth } else { !truth },
                budget,
            )? {
                paths.extend(assume(&prefix, right, arguments, truth, budget)?);
                limit(&paths)?;
            }
            Ok(paths)
        }
        Predicate::EqualBool(left, right, equal) => {
            let mut paths = Vec::new();
            for value in [false, true] {
                for prefix in assume(path, left, arguments, value, budget)? {
                    let right_value = if truth == *equal { value } else { !value };
                    paths.extend(assume(&prefix, right, arguments, right_value, budget)?);
                    limit(&paths)?;
                }
            }
            Ok(paths)
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            let mut paths = Vec::new();
            for (test, branch) in [(true, then_predicate), (false, else_predicate)] {
                for prefix in assume(path, condition, arguments, test, budget)? {
                    paths.extend(assume(&prefix, branch, arguments, truth, budget)?);
                    limit(&paths)?;
                }
            }
            Ok(paths)
        }
        Predicate::BooleanField { .. } | Predicate::BooleanTerm(_) => {
            Err("native call precondition uses a record field".into())
        }
    }
}

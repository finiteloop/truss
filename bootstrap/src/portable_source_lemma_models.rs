// Copyright Bret Taylor

//! Well-defined ranked calls and word operations in scoped formulas.

use super::{Check, Checker, Formula, OUTSIDE, Scope, Source, Value, View, compare, unsigned};
use crate::{
    ir::{Binary, Function},
    proof::{Comparison, QuantifiedArgument, QuantifiedPlace, RankedExpression, Term},
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum WordOperation {
    Xor,
    Multiply,
    Remainder,
}

impl WordOperation {
    pub(super) fn resolve(operator: Binary) -> Check<Self> {
        match operator {
            Binary::BitXor => Ok(Self::Xor),
            Binary::Multiply => Ok(Self::Multiply),
            Binary::Modulo => Ok(Self::Remainder),
            _ => Err(OUTSIDE.into()),
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Application {
    binding: usize,
    name: String,
    width: u8,
    actuals: Vec<Actual>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Actual {
    Word(Value),
    Sequence(View),
}

impl Application {
    pub(super) fn map(
        &self,
        depth: usize,
        visit: &impl Fn(&Value, usize) -> Option<Value>,
    ) -> Self {
        let mut result = self.clone();
        for actual in &mut result.actuals {
            match actual {
                Actual::Word(term) => *term = term.map(depth, visit),
                Actual::Sequence(view) => *view = view.map(depth, visit),
            }
        }
        result
    }
}

impl<'a> Source<'a, '_> {
    fn ranked_model(&self, binding: usize, name: &str) -> Check<&'a Function> {
        if self.lemma.proof.lemma_binding != Some(binding)
            && !(self.ranked_imports.is_some() && self.lemma.representation_scope == Some(binding))
        {
            return Err(OUTSIDE.into());
        }
        let mut models = self.models.iter().filter(|item| {
            item.proof
                .ranked_definition
                .as_deref()
                .is_some_and(|model| model.binding == binding && model.name == name)
        });
        let model = models.next().ok_or(OUTSIDE)?;
        if models.next().is_some()
            || self
                .ranked_imports
                .is_some_and(|claims| !claims.admits_lemma(model))
        {
            return Err(OUTSIDE.into());
        }
        Ok(model)
    }

    pub(super) fn ranked_call(
        &self,
        binding: usize,
        name: &str,
        arguments: &[QuantifiedArgument<Term, QuantifiedPlace>],
        scope: &Scope,
        depth: usize,
    ) -> Check<Value> {
        let model = self.ranked_model(binding, name)?;
        let definition = model.proof.ranked_definition.as_deref().ok_or(OUTSIDE)?;
        if definition.parameters.len() != arguments.len() {
            return Err(OUTSIDE.into());
        }
        let actuals = definition
            .parameters
            .iter()
            .zip(arguments)
            .map(|(ty, argument)| match argument {
                QuantifiedArgument::Integer(term) => {
                    unsigned(*ty)?;
                    Ok(Actual::Word(self.quantified_value(term, scope, depth)?))
                }
                QuantifiedArgument::Sequence(sequence) => {
                    let view = self.sequence(sequence, scope, depth)?;
                    let mut origin = &view;
                    while let View::Slice(parent, ..) = origin {
                        origin = parent;
                    }
                    let View::Argument(slot) = origin else {
                        return Err(OUTSIDE.into());
                    };
                    if scope.model_views.is_empty() {
                        if self.argument(*slot)? != *ty {
                            return Err(OUTSIDE.into());
                        }
                    } else if *ty
                        != (crate::ir::Ty::Slice {
                            element: sequence.element(),
                            mutable: false,
                        })
                    {
                        return Err(OUTSIDE.into());
                    }
                    Ok(Actual::Sequence(view))
                }
            })
            .collect::<Check<_>>()?;
        Ok(Value::Model(Application {
            binding,
            name: name.to_owned(),
            width: unsigned(definition.result.ok_or(OUTSIDE)?)?,
            actuals,
        }))
    }
}

impl Checker<'_, '_> {
    pub(super) fn model_word(&mut self, scope: &Scope, value: Value, width: u8) -> Check<Value> {
        let value = self.defined_scalar(scope, value)?;
        match &value {
            Value::Model(application) if application.width <= width => return Ok(value),
            Value::Word(_, bits, ..) if *bits <= width => return Ok(value),
            _ => {}
        }
        for condition in [
            compare(Comparison::LessEqual, Value::Integer(0), value.clone()),
            compare(
                Comparison::LessEqual,
                value.clone(),
                Value::Integer((1_i128 << width) - 1),
            ),
        ] {
            self.require(scope, &condition)?;
        }
        Ok(value)
    }

    pub(super) fn defined_application(
        &mut self,
        scope: &Scope,
        mut call: Application,
    ) -> Check<Value> {
        self.step()?;
        let model = self.source.ranked_model(call.binding, &call.name)?;
        let definition = model.proof.ranked_definition.as_deref().ok_or(OUTSIDE)?;
        let types = &definition.parameters;
        let mut lengths = Vec::with_capacity(call.actuals.len());
        for (actual, ty) in call.actuals.iter_mut().zip(types) {
            lengths.push(match actual {
                Actual::Word(word) => {
                    *word = self.model_word(scope, word.clone(), unsigned(*ty)?)?;
                    None
                }
                Actual::Sequence(view) => {
                    let (root, origin, extent) = self.defined_view(scope, view)?;
                    if origin == Value::Integer(0)
                        && extent == Value::Length(Box::new(View::Argument(root)))
                    {
                        *view = View::Argument(root);
                    }
                    Some(extent)
                }
            });
        }

        // Ranked definition totality is a separate checked subject of the
        // same envelope. The call only uses it at these checked actuals.
        let source = Source {
            lemma: model,
            records: self.source.records,
            view_arguments: None,
            ranked_imports: None,
            models: &[],
        };
        let entry = Scope::default();
        let substitute = |term: &Value, _| match term {
            Value::Argument(slot) => match call.actuals.get(*slot)? {
                Actual::Word(value) => Some(value.clone()),
                Actual::Sequence(_) => None,
            },
            Value::Length(view) => match view.as_ref() {
                View::Argument(slot) => lengths.get(*slot)?.clone(),
                _ => None,
            },
            _ => None,
        };
        for domain in &definition.requirements {
            let domain = source.formula(domain, &entry)?;
            super::ranked::validate_numeric(&domain)?;
            self.require_guarded(scope, &domain.map(0, &substitute))?;
        }
        let rank = source.quantified_value(&definition.rank, &entry, 0)?;
        super::ranked::validate_scalar(&rank)?;
        self.require(
            scope,
            &compare(
                Comparison::LessEqual,
                Value::Integer(0),
                rank.map(0, &substitute),
            ),
        )?;
        Ok(Value::Model(call))
    }

    pub(super) fn unfold_ranked(&mut self, scope: &Scope, formula: Formula) -> Check<Vec<Scope>> {
        self.source.ranked_imports.ok_or(OUTSIDE)?;
        let Formula::Compare(Comparison::Equal, Value::Model(application), _) = formula else {
            return Err(OUTSIDE.into());
        };
        let scope = self.expose(scope)?;
        let call = self.defined_application(&scope, application.clone())?;
        let model = self
            .source
            .ranked_model(application.binding, &application.name)?;
        let definition = model.proof.ranked_definition.as_deref().ok_or(OUTSIDE)?;
        let source = Source {
            lemma: model,
            records: self.source.records,
            models: self.source.models,
            view_arguments: None,
            ranked_imports: self.source.ranked_imports,
        };
        let mut arguments = Scope::default();
        for (slot, actual) in application.actuals.into_iter().enumerate() {
            match actual {
                Actual::Word(value) => {
                    arguments.locals.insert(slot, value);
                }
                Actual::Sequence(view) => {
                    arguments.model_views.insert(slot, view);
                }
            }
        }
        let split = scope.next_call != 0;
        self.unfold_ranked_branch(&source, &arguments, scope, &call, &definition.body, split)
    }

    fn unfold_ranked_branch(
        &mut self,
        source: &Source,
        arguments: &Scope,
        mut scope: Scope,
        call: &Value,
        expression: &RankedExpression,
        split: bool,
    ) -> Check<Vec<Scope>> {
        self.step()?;
        match expression {
            RankedExpression::Term(term) => {
                let Value::Model(application) = call else {
                    return Err(OUTSIDE.into());
                };
                let result = source.quantified_value(term, arguments, 0)?;
                let value = self.model_word(&scope, result, application.width)?;
                scope.remember(compare(Comparison::Equal, call.clone(), value));
                Ok(vec![scope])
            }
            RankedExpression::If(guard, yes, no) => {
                let guard = source.quantified(guard, arguments, 0)?;
                if let Some(truth) = self.decide(&scope, &guard) {
                    let branch = if truth { yes } else { no };
                    return self
                        .unfold_ranked_branch(source, arguments, scope, call, branch, split);
                }
                if !split {
                    return Err(OUTSIDE.into());
                }
                let mut paths = Vec::new();
                for (truth, branch) in [(true, yes), (false, no)] {
                    for path in self.when(&scope, &guard, truth)? {
                        paths.extend(
                            self.unfold_ranked_branch(
                                source, arguments, path, call, branch, split,
                            )?,
                        );
                    }
                }
                Ok(paths)
            }
        }
    }

    pub(super) fn defined_word(
        &mut self,
        scope: &Scope,
        operator: WordOperation,
        width: u8,
        left: Value,
        right: Value,
    ) -> Check<Value> {
        self.step()?;
        let left = self.model_word(scope, left, width)?;
        let right = self.model_word(scope, right, width)?;
        if operator == WordOperation::Remainder {
            self.require(
                scope,
                &compare(Comparison::Less, Value::Integer(0), right.clone()),
            )?;
        }
        Ok(Value::Word(
            operator,
            width,
            Box::new(left),
            Box::new(right),
        ))
    }
}

impl Checker<'_, '_> {
    fn same_view(&mut self, scope: &Scope, a: &View, b: &View) -> bool {
        if a == b {
            return true;
        }
        let width = |view: &View| {
            let mut origin = view;
            while let View::Slice(view, ..) = origin {
                origin = view;
            }
            let View::Argument(slot) = origin else {
                return Err(OUTSIDE.into());
            };
            let crate::ir::Ty::Slice {
                element,
                mutable: false,
            } = self.source.argument(*slot)?
            else {
                return Err(OUTSIDE.into());
            };
            unsigned(element.ty())
        };
        let (Ok(wa), Ok(wb)) = (width(a), width(b)) else {
            return false;
        };
        if wa != wb {
            return false;
        }
        let left = Value::Length(Box::new(a.clone()));
        let right = Value::Length(Box::new(b.clone()));
        let read =
            |view: &View| Value::Read(Box::new(view.clone()), Box::new(Value::Bound(0)), None, wa);
        let all_points = [left.clone(), right.clone()].into_iter().any(|extent| {
            [(a, b), (b, a)].into_iter().any(|(a, b)| {
                scope.knows(&Formula::Bounded {
                    existential: false,
                    extent: extent.clone(),
                    body: Box::new(compare(Comparison::Equal, read(a), read(b))),
                })
            })
        });
        all_points && self.direct_affine(scope, Comparison::Equal, &left, &right)
    }

    fn equal_inputs(&mut self, scope: &Scope, a: &Value, b: &Value) -> bool {
        if a == b {
            return true;
        }
        if self.source.ranked_imports.is_some()
            && [(a, b), (b, a)].into_iter().any(|(left, right)| {
                scope.knows(&compare(Comparison::Equal, left.clone(), right.clone()))
            })
        {
            return true;
        }
        if self.step().is_err() {
            return false;
        }
        match (a, b) {
            (Value::Model(a), Value::Model(b))
                if a.binding == b.binding
                    && a.name == b.name
                    && a.width == b.width
                    && a.actuals.len() == b.actuals.len() =>
            {
                a.actuals.iter().zip(&b.actuals).all(|(a, b)| match (a, b) {
                    (Actual::Sequence(a), Actual::Sequence(b)) => self.same_view(scope, a, b),
                    (Actual::Word(a), Actual::Word(b)) => self.equal_inputs(scope, a, b),
                    _ => false,
                })
            }
            (Value::Word(op, width, a, b), Value::Word(other, bits, c, d))
                if op == other && width == bits =>
            {
                self.equal_inputs(scope, a, c) && self.equal_inputs(scope, b, d)
            }
            (Value::Narrow(a, _), Value::Narrow(b, _)) => self.equal_inputs(scope, a, b),
            _ => {
                self.direct_affine(scope, Comparison::Equal, a, b)
                    || self.equal_observation(scope, a, b)
            }
        }
    }

    pub(super) fn equal_defined_model_values(
        &mut self,
        scope: &Scope,
        left: &Value,
        right: &Value,
    ) -> bool {
        let computed = |value: &Value| matches!(value, Value::Model(_) | Value::Word(..));
        if !computed(left) && !computed(right)
            && !scope.formulas.iter().any(|fact| {
                matches!(fact, Formula::Compare(Comparison::Equal, a, b) if computed(a) || computed(b))
            })
        {
            return false;
        }
        if self.equal_inputs(scope, left, right) {
            return true;
        }
        // The local equality relation only adds edges from proven facts.
        // Congruence can connect an, as yet, unreached calculation to such
        // an edge without giving an uninterpreted result an arithmetic value.
        let equalities = scope
            .formulas
            .iter()
            .filter_map(|fact| match scope.rewrite(fact) {
                Formula::Compare(Comparison::Equal, a, b) => Some((a, b)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut visited = std::collections::BTreeSet::new();
        let mut pending = vec![left.clone()];
        while let Some(term) = pending.pop() {
            if !visited.insert(term.clone()) {
                continue;
            }
            if self.equal_inputs(scope, &term, right) {
                return true;
            }
            for (a, b) in &equalities {
                if !visited.contains(b) && self.equal_inputs(scope, &term, a) {
                    pending.push(b.clone());
                }
                if !visited.contains(a) && self.equal_inputs(scope, &term, b) {
                    pending.push(a.clone());
                }
            }
        }
        false
    }
}

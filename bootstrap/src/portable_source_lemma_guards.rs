// Copyright Bret Taylor

//! Scoped, short-circuit predicates over immutable views.

use super::{Check, Checker, Comparison, Formula, OUTSIDE, Scope, Value, View, opposite};

pub(super) fn needs_guarded_proof(formula: &Formula) -> bool {
    fn quantified(formula: &Formula) -> bool {
        match formula {
            Formula::Bounded { .. } => true,
            Formula::And(a, b) | Formula::Or(a, b) => quantified(a) || quantified(b),
            Formula::If(guard, a, b) => quantified(guard) || quantified(a) || quantified(b),
            _ => false,
        }
    }
    fn term(value: &Value) -> bool {
        match value {
            Value::Model(_) | Value::Word(..) => true,
            Value::Length(view) | Value::Read(view, ..) => matches!(view.as_ref(), View::Slice(..)),
            Value::Add(a, b) | Value::Subtract(a, b) => term(a) || term(b),
            Value::Narrow(value, _) | Value::Scale(value, _) | Value::LexRank(_, value) => {
                term(value)
            }
            _ => false,
        }
    }
    match formula {
        Formula::And(a, b) | Formula::Or(a, b) => needs_guarded_proof(a) || needs_guarded_proof(b),
        Formula::If(guard, a, b) => {
            quantified(guard)
                || matches!(
                    guard.as_ref(),
                    Formula::Compare(_, Value::Read(..), _)
                        | Formula::Compare(_, _, Value::Read(..))
                )
                || needs_guarded_proof(guard)
                || needs_guarded_proof(a)
                || needs_guarded_proof(b)
        }
        Formula::Compare(_, a, b) => term(a) || term(b),
        Formula::Bounded { extent, body, .. } => term(extent) || needs_guarded_proof(body),
        _ => false,
    }
}

pub(super) fn negate(formula: &Formula) -> Formula {
    match formula {
        Formula::Truth(truth) => Formula::Truth(!truth),
        Formula::Compare(op, a, b) => opposite(*op, a.clone(), b.clone()),
        Formula::If(guard, a, b) => {
            Formula::If(guard.clone(), Box::new(negate(a)), Box::new(negate(b)))
        }
        Formula::And(a, b) => Formula::Or(Box::new(negate(a)), Box::new(negate(b))),
        Formula::Or(a, b) => Formula::And(Box::new(negate(a)), Box::new(negate(b))),
        Formula::Bounded {
            existential,
            extent,
            body,
        } => Formula::Bounded {
            existential: !existential,
            extent: extent.clone(),
            body: Box::new(negate(body)),
        },
        other => Formula::If(
            Box::new(other.clone()),
            Box::new(Formula::Truth(false)),
            Box::new(Formula::Truth(true)),
        ),
    }
}

impl Checker<'_, '_> {
    pub(super) fn direct_affine(
        &mut self,
        scope: &Scope,
        operation: Comparison,
        a: &Value,
        b: &Value,
    ) -> bool {
        if operation == Comparison::NotEqual
            && matches!(self.source.records, super::Records::Runtime(_))
        {
            return self.direct_affine(scope, Comparison::Less, a, b)
                || self.direct_affine(scope, Comparison::Less, b, a);
        }
        let Ok(goals) = self.comparison(operation, a, b) else {
            return false;
        };
        let premises: Vec<_> = scope
            .formulas
            .iter()
            .map(|premise| scope.rewrite(premise))
            .flat_map(|premise| {
                let Formula::Compare(op, a, b) = premise else {
                    return Vec::new();
                };
                self.comparison(op, &a, &b).unwrap_or_default()
            })
            .collect();
        goals.iter().all(|goal| {
            goal.constant >= 0
                && goal.terms.iter().all(|(symbol, coefficient)| {
                    *coefficient >= 0
                        && self
                            .symbols
                            .iter()
                            .any(|(value, id)| id == symbol && matches!(value, Value::Arbitrary(_)))
                })
                || premises
                    .iter()
                    .any(|known| known.terms == goal.terms && known.constant <= goal.constant)
        })
    }

    fn known_operand(value: &Value) -> Value {
        fn origin(view: &View) -> Option<(usize, Value)> {
            match view {
                View::Argument(slot) => Some((*slot, Value::Integer(0))),
                View::Written(..) => None,
                View::Slice(parent, start, _) => {
                    let (slot, prior) = origin(parent)?;
                    let next = if prior == Value::Integer(0) {
                        *start.clone()
                    } else {
                        Value::Add(Box::new(prior), start.clone())
                    };
                    Some((slot, next))
                }
            }
        }
        match value {
            Value::Read(view, at, field, bits) => {
                let Some((slot, start)) = origin(view) else {
                    return value.clone();
                };
                let point = if start == Value::Integer(0) {
                    at.clone()
                } else {
                    Box::new(Value::Add(Box::new(start), at.clone()))
                };
                Value::Read(Box::new(View::Argument(slot)), point, *field, *bits)
            }
            Value::Narrow(value, _) => Self::known_operand(value),
            _ => value.clone(),
        }
    }

    fn same_read(&mut self, scope: &Scope, requested: &Value, available: &Value) -> bool {
        if requested == available {
            return true;
        }
        let (Value::Read(root, index, field, width), Value::Read(other, at, projection, bits)) =
            (requested, available)
        else {
            return false;
        };
        root == other
            && field == projection
            && width == bits
            && (self.direct_affine(scope, Comparison::Equal, index, at)
                || self.equal_lengths_imply(
                    scope,
                    &super::compare(Comparison::Equal, *index.clone(), *at.clone()),
                ))
    }

    fn observation_chain(&mut self, scope: &Scope, left: &Value, right: &Value) -> bool {
        if self.same_read(scope, left, right) {
            return true;
        }
        let equalities: Vec<_> = scope
            .formulas
            .iter()
            .filter_map(|fact| match scope.rewrite(fact) {
                Formula::Compare(Comparison::Equal, a, b) => {
                    Some((Self::known_operand(&a), Self::known_operand(&b)))
                }
                _ => None,
            })
            .collect();
        let mut pending = vec![left.clone()];
        let mut visited = std::collections::BTreeSet::new();
        while let Some(value) = pending.pop() {
            if !visited.insert(value.clone()) {
                continue;
            }
            if self.same_read(scope, &value, right) {
                return true;
            }
            for (a, b) in &equalities {
                if !visited.contains(b) && self.same_read(scope, &value, a) {
                    pending.push(b.clone());
                }
                if !visited.contains(a) && self.same_read(scope, &value, b) {
                    pending.push(a.clone());
                }
            }
        }
        false
    }

    pub(super) fn transports_observation(
        &mut self,
        scope: &Scope,
        operation: Comparison,
        left: &Value,
        right: &Value,
    ) -> bool {
        if !matches!(left, Value::Read(..)) && !matches!(right, Value::Read(..)) {
            return false;
        }
        if operation == Comparison::Equal {
            return self.observation_chain(scope, left, right);
        }
        scope.formulas.iter().any(|fact| {
            let Formula::Compare(kind, a, b) = scope.rewrite(fact) else {
                return false;
            };
            let a = Self::known_operand(&a);
            let b = Self::known_operand(&b);
            operation == kind
                && (self.observation_chain(scope, left, &a)
                    && self.observation_chain(scope, right, &b)
                    || matches!(self.source.records, super::Records::Provider(_))
                        && kind == Comparison::NotEqual
                        && self.observation_chain(scope, left, &b)
                        && self.observation_chain(scope, right, &a))
        })
    }

    fn derives_guard(&mut self, scope: &Scope, formula: &Formula) -> Check<bool> {
        self.step()?;
        let wanted = scope.rewrite(formula);
        if scope.knows(&wanted) {
            return Ok(true);
        }
        match &wanted {
            Formula::Truth(truth) => Ok(*truth),
            Formula::And(a, b) => {
                Ok(self.derives_guard(scope, a)? && self.derives_guard(scope, b)?)
            }
            Formula::Or(a, b) => Ok(self.derives_guard(scope, a)?
                || self.derives_guard(scope, &negate(a))? && self.derives_guard(scope, b)?),
            Formula::If(guard, then_arm, else_arm) => {
                if self.derives_guard(scope, guard)? {
                    self.derives_guard(scope, then_arm)
                } else if self.derives_guard(scope, &negate(guard))? {
                    self.derives_guard(scope, else_arm)
                } else {
                    Ok(false)
                }
            }
            Formula::Compare(op, a, b) => {
                if self.direct_affine(scope, *op, a, b)
                    || self.equal_lengths_imply(scope, &wanted)
                    || self.transports_observation(
                        scope,
                        *op,
                        &Self::known_operand(a),
                        &Self::known_operand(b),
                    )
                {
                    // Affine matching may cancel partial terms. Check that
                    // both observations are defined before selecting an arm.
                    self.defined_scalar(scope, a.clone())?;
                    self.defined_scalar(scope, b.clone())?;
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        }
    }

    fn equal_lengths_imply(&mut self, scope: &Scope, wanted: &Formula) -> bool {
        let entry = |value: &Value| matches!(value, Value::Length(view) if matches!(view.as_ref(), View::Argument(_)));
        for fact in &scope.formulas {
            let Formula::Compare(Comparison::Equal, left, right) = fact else {
                continue;
            };
            if !entry(left) || !entry(right) {
                continue;
            }
            for (prior, replacement) in [(left, right), (right, left)] {
                let substituting =
                    wanted.map(0, &|term, _| (term == prior).then(|| replacement.clone()));
                let Formula::Compare(op, a, b) = &substituting else {
                    continue;
                };
                if &substituting != wanted && self.direct_affine(scope, *op, a, b) {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn expose_guards(&mut self, scope: &mut Scope) -> Check<()> {
        loop {
            self.step()?;
            let mut added = false;
            let previous = scope.formulas.clone();
            for formula in previous {
                let Formula::If(guard, yes, no) = scope.rewrite(&formula) else {
                    continue;
                };
                let deductions = if matches!(no.as_ref(), Formula::Truth(false)) {
                    vec![*guard, *yes]
                } else if self.derives_guard(scope, &guard)? {
                    vec![*yes]
                } else if self.derives_guard(scope, &negate(&guard))? {
                    vec![*no]
                } else {
                    continue;
                };
                for fact in deductions {
                    let mut pending = Scope::default();
                    pending.remember(fact);
                    for item in pending.formulas {
                        if !scope.knows(&item) {
                            scope.remember(item);
                            added = true;
                        }
                    }
                }
            }
            if !added {
                return Ok(());
            }
            if scope.formulas.len() > 128 {
                return Err(OUTSIDE.into());
            }
        }
    }

    fn structural_conflict(&self, scope: &Scope) -> bool {
        scope.formulas.iter().any(|formula| {
            let original = scope.rewrite(formula);
            matches!(original, Formula::Truth(false)) || scope.knows(&negate(&original))
        })
    }

    pub(super) fn require_guarded(&mut self, scope: &Scope, formula: &Formula) -> Check<()> {
        self.step()?;
        let mut exposed = scope.clone();
        self.expose_guards(&mut exposed)?;
        let formula = exposed.rewrite(formula);
        if exposed.knows(&formula) || self.structural_conflict(&exposed) {
            return Ok(());
        }
        if matches!(self.source.records, super::Records::Provider(_)) {
            for premise in &exposed.formulas {
                let Formula::Compare(Comparison::NotEqual, a, b) = exposed.rewrite(premise) else {
                    continue;
                };
                let left = Self::known_operand(&a);
                let right = Self::known_operand(&b);
                if self.transports_observation(&exposed, Comparison::Equal, &left, &right) {
                    self.defined_scalar(&exposed, a)?;
                    self.defined_scalar(&exposed, b)?;
                    return Ok(());
                }
            }
        }
        if let Formula::Bounded {
            existential: false,
            extent,
            body,
        } = &formula
            && self.window_proves_contents(&exposed, extent, body)?
        {
            return Ok(());
        }
        match formula {
            Formula::Bounded {
                existential: false,
                extent,
                body,
            } if matches!(body.as_ref(), Formula::Compare(Comparison::Equal, a, b) if a == b && matches!(a, Value::Read(view, ..) if matches!(view.as_ref(), View::Slice(..)))) =>
            {
                let (under, point) = self.open(&exposed, usize::MAX - self.next, &extent)?;
                self.require(&under, &body.open(&point))
            }
            Formula::Bounded {
                existential: true, ..
            } => {
                if self.prove_by_shared_guard(&exposed, &formula)? {
                    return Ok(());
                }
                match self.require(&exposed, &formula) {
                    Err(_) if matches!(self.source.records, super::Records::Runtime(_)) => {
                        self.contradiction(exposed)
                    }
                    result => result,
                }
            }
            Formula::Compare(Comparison::NotEqual, ..) if exposed.word_write.is_some() => {
                self.require_forward(&exposed, &formula)
            }
            Formula::Compare(op, ref a, ref b)
                if matches!(a, Value::Read(..)) || matches!(b, Value::Read(..)) =>
            {
                let left = Self::known_operand(a);
                let right = Self::known_operand(b);
                if !self.direct_affine(&exposed, op, &left, &right)
                    && !self.transports_observation(&exposed, op, &left, &right)
                    && self.prove_by_shared_guard(&exposed, &formula)?
                {
                    return Ok(());
                }
                self.require(&exposed, &formula)
            }
            Formula::Truth(false) => self.contradiction(exposed),
            Formula::And(a, b) => {
                self.require_guarded(&exposed, &a)?;
                self.require_guarded(&exposed, &b)
            }
            Formula::If(guard, a, b) => {
                for (truth, conclusion) in [(true, a), (false, b)] {
                    for branch in self.guard_cases(&exposed, &guard, truth)? {
                        self.require_guarded(&branch, &conclusion)?;
                    }
                }
                Ok(())
            }
            _ => self.require(&exposed, &formula),
        }
    }

    fn prove_by_shared_guard(&mut self, scope: &Scope, goal: &Formula) -> Check<bool> {
        let mut earlier = Vec::new();
        for candidate in &scope.formulas {
            let candidate = scope.rewrite(candidate);
            let Formula::If(guard, yes, no) = candidate else {
                continue;
            };
            if earlier
                .iter()
                .any(|(g, a, b)| g == &guard && (a != &yes || b != &no))
                && !self.derives_guard(scope, &guard)?
                && !self.derives_guard(scope, &negate(&guard))?
            {
                for take in [true, false] {
                    for case in self.guard_cases(scope, &guard, take)? {
                        self.require_guarded(&case, goal)?;
                    }
                }
                return Ok(true);
            }
            earlier.push((guard, yes, no));
        }
        Ok(false)
    }

    pub(super) fn guard_cases(
        &mut self,
        scope: &Scope,
        formula: &Formula,
        truth: bool,
    ) -> Check<Vec<Scope>> {
        self.step()?;
        let mut scope = scope.clone();
        self.expose_guards(&mut scope)?;
        if self.structural_conflict(&scope) {
            return Ok(Vec::new());
        }
        let formula = scope.rewrite(formula);
        let selected = if truth {
            formula.clone()
        } else {
            negate(&formula)
        };
        if self.derives_guard(&scope, &selected)? {
            return Ok(vec![scope]);
        }
        if self.derives_guard(&scope, &negate(&selected))? {
            return Ok(Vec::new());
        }
        let mut paths = match &formula {
            Formula::If(guard, yes, no) => {
                let mut paths = Vec::new();
                for (choice, consequent) in [(true, yes), (false, no)] {
                    for branch in self.guard_cases(&scope, guard, choice)? {
                        paths.extend(self.guard_cases(&branch, consequent, truth)?);
                    }
                }
                paths
            }
            Formula::And(a, b) | Formula::Or(a, b) => {
                let both = matches!(&formula, Formula::And(..));
                let mut paths = if truth == both {
                    Vec::new()
                } else {
                    self.guard_cases(&scope, a, truth)?
                };
                for branch in self.guard_cases(&scope, a, both)? {
                    paths.extend(self.guard_cases(&branch, b, truth)?);
                }
                paths
            }
            Formula::Compare(..) | Formula::Truth(_) => self.when(&scope, &formula, truth)?,
            Formula::Bounded { extent, body, .. } => {
                // Evaluate the predicate only at an arbitrary in-range point.
                // These temporary facts do not escape the definition check.
                let (under, point) = self.open(&scope, usize::MAX - self.next, extent)?;
                let body = body.open(&point);
                self.guard_cases(&under, &body, true)?;
                self.guard_cases(&under, &body, false)?;
                vec![scope]
            }
            _ => return Err(OUTSIDE.into()),
        };
        if paths.len() > 128 {
            return Err(OUTSIDE.into());
        }
        for branch in &mut paths {
            branch.remember(selected.clone());
        }
        Ok(paths)
    }
}

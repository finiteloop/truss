// Copyright Bret Taylor

//! Forward proof-only control and well-founded induction over immutable scalar locals.
use super::{
    Check, Checker, Formula, OUTSIDE, Predicate, QuantifiedAction, Scope, Value, compare, opposite,
    unsigned,
};
use crate::{
    ir::{Binary, Block, Expr, ExprKind, ScopeCheck, Stmt, Ty},
    linear::Linear,
    proof::Comparison,
};

const PATHS: usize = 128;

pub(super) fn validate(block: &Block, parameters: usize) -> bool {
    validate_block(block, parameters, &mut std::collections::BTreeSet::new())
}

fn validate_block(
    block: &Block,
    parameters: usize,
    written: &mut std::collections::BTreeSet<usize>,
) -> bool {
    let branch = |expr: &Expr, written: &mut std::collections::BTreeSet<usize>| {
        matches!(&expr.kind, ExprKind::If { condition, then_body, else_body }
            if valid_guard(condition)
                && validate_block(then_body, parameters, written)
                && else_body.as_ref().is_none_or(|body| validate_block(body, parameters, written)))
    };
    block.statements.iter().all(|statement| match statement {
        Stmt::Set(slot, value) => {
            *slot >= parameters && written.insert(*slot) && valid_scalar(value)
        }
        Stmt::Assert(assertion) => valid_assertion(assertion),
        Stmt::ApplyLemma {
            requirements,
            guarantee,
            recursive_rank: Some(_),
            ..
        } => requirements.iter().all(valid_assertion) && valid_assertion(guarantee),
        Stmt::ScopeCheck(ScopeCheck::EndLoans) => true,
        Stmt::Eval(value) => branch(value, written),
        _ => false,
    }) && block
        .tail
        .as_ref()
        .is_none_or(|tail| matches!(tail.kind, ExprKind::Unit) || branch(tail, written))
}

fn valid_assertion(assertion: &Predicate) -> bool {
    match assertion {
        Predicate::And(left, right) => valid_assertion(left) && valid_assertion(right),
        Predicate::Quantified(quantifier)
            if matches!(quantifier.action, QuantifiedAction::Instantiate(_)) =>
        {
            true
        }
        _ => !super::has_directive(assertion),
    }
}

pub(super) fn valid_scalar(expr: &Expr) -> bool {
    unsigned(expr.ty).is_ok()
        && match &expr.kind {
            ExprKind::Number(_) | ExprKind::Local(_) => true,
            ExprKind::Len(base) => matches!(base.kind, ExprKind::Local(_)),
            ExprKind::Binary {
                op: Binary::Add | Binary::Subtract,
                left,
                right,
                ..
            } => valid_scalar(left) && valid_scalar(right),
            ExprKind::Binary {
                op: Binary::Multiply,
                left,
                right,
                ..
            } => {
                (matches!(left.kind, ExprKind::Number(_))
                    || matches!(right.kind, ExprKind::Number(_)))
                    && valid_scalar(left)
                    && valid_scalar(right)
            }
            ExprKind::Binary {
                op: Binary::Divide,
                left,
                right,
                ..
            } => {
                matches!(right.kind, ExprKind::Number(divisor) if divisor > 0) && valid_scalar(left)
            }
            _ => false,
        }
}

pub(super) fn valid_guard(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: Binary::And | Binary::Or,
            left,
            right,
            ..
        } => valid_guard(left) && valid_guard(right),
        ExprKind::Binary {
            op:
                Binary::Equal
                | Binary::NotEqual
                | Binary::Less
                | Binary::LessEqual
                | Binary::Greater
                | Binary::GreaterEqual,
            left,
            right,
            ..
        } => valid_scalar(left) && valid_scalar(right),
        ExprKind::Local(_) | ExprKind::Number(_) => expr.ty == Ty::Bool,
        _ => false,
    }
}

impl Checker<'_, '_> {
    pub(super) fn control_block(&mut self, body: &Block, scope: Scope) -> Check<Vec<Scope>> {
        let mut paths = vec![scope];
        for statement in &body.statements {
            let mut next = Vec::new();
            for mut path in paths {
                self.step()?;
                match statement {
                    Stmt::Set(slot, value) => {
                        if *slot < self.source.lemma.parameters || path.locals.contains_key(slot) {
                            return Err(OUTSIDE.into());
                        }
                        let exposed = self.expose(&path)?;
                        let value = self.executable_value(&exposed, value)?;
                        path.locals.insert(*slot, value);
                        next.push(path);
                    }
                    Stmt::Assert(assertion) => {
                        if self.branch_requirements {
                            path = self.expose(&path)?;
                        }
                        self.assert(&mut path, assertion)?;
                        next.push(path);
                    }
                    Stmt::ApplyLemma {
                        theorem,
                        requirements,
                        guarantee,
                        recursive_rank: Some(rank),
                    } => {
                        if self.source.lemma.proof.lemma_binding != Some(theorem.binding)
                            || self.source.lemma.name.strip_prefix("model lemma ")
                                != Some(theorem.name.as_str())
                        {
                            return Err(OUTSIDE.into());
                        }
                        self.induction(&mut path, rank, requirements, guarantee)?;
                        next.push(path);
                    }
                    Stmt::ScopeCheck(ScopeCheck::EndLoans) => next.push(path),
                    Stmt::Eval(branch) => next.extend(self.control_branch(branch, path)?),
                    _ => return Err(OUTSIDE.into()),
                }
            }
            paths = bounded(next)?;
        }
        if let Some(tail) = &body.tail
            && !matches!(tail.kind, ExprKind::Unit)
        {
            let mut exits = Vec::new();
            for path in paths {
                exits.extend(self.control_branch(tail, path)?);
            }
            return bounded(exits);
        }
        Ok(paths)
    }

    fn induction(
        &mut self,
        scope: &mut Scope,
        next: &crate::proof::Term,
        requirements: &[Predicate],
        guarantee: &Predicate,
    ) -> Check<()> {
        let entry = self.source.lemma.proof.lemma_rank.as_ref().ok_or(OUTSIDE)?;
        // Parameter slots are immutable throughout a ranked proof. Read the
        // entry rank without the body aliases used by the recursive argument.
        let entry = self.source.value(entry, &Scope::default())?;
        let next = self.source.value(next, scope)?;
        self.require_forward(
            scope,
            &compare(Comparison::LessEqual, Value::Integer(0), next.clone()),
        )?;
        self.require_forward(scope, &compare(Comparison::Less, next, entry))?;
        for requirement in requirements {
            let premise = self.source.formula(requirement, scope)?;
            self.require_forward(scope, &premise)?;
        }
        let conclusion = self.source.formula(guarantee, scope)?;
        scope.remember(conclusion);
        Ok(())
    }

    fn control_branch(&mut self, branch: &Expr, scope: Scope) -> Check<Vec<Scope>> {
        let ExprKind::If {
            condition,
            then_body,
            else_body,
        } = &branch.kind
        else {
            return Err(OUTSIDE.into());
        };
        let scope = self.expose(&scope)?;
        let mut paths = Vec::new();
        for path in self.executable_paths(&scope, condition, true)? {
            paths.extend(self.control_block(then_body, path)?);
        }
        for path in self.executable_paths(&scope, condition, false)? {
            if let Some(body) = else_body {
                paths.extend(self.control_block(body, path)?);
            } else {
                paths.push(path);
            }
        }
        bounded(paths)
    }

    pub(super) fn executable_paths(
        &mut self,
        scope: &Scope,
        expression: &Expr,
        wanted: bool,
    ) -> Check<Vec<Scope>> {
        self.step()?;
        if let ExprKind::Binary {
            op: op @ (Binary::And | Binary::Or),
            left,
            right,
            ..
        } = &expression.kind
        {
            let continue_when = *op == Binary::And;
            let mut paths = if wanted == continue_when {
                Vec::new()
            } else {
                self.executable_paths(scope, left, wanted)?
            };
            for branch in self.executable_paths(scope, left, continue_when)? {
                paths.extend(self.executable_paths(&branch, right, wanted)?);
            }
            return bounded(paths);
        }
        let scope = self.expose(scope)?;
        let condition = self.executable_condition(&scope, expression)?;
        self.when(&scope, &condition, wanted)
    }

    fn executable_condition(&mut self, scope: &Scope, value: &Expr) -> Check<Formula> {
        if value.ty != Ty::Bool {
            return Err(OUTSIDE.into());
        }
        match &value.kind {
            ExprKind::Number(value) if *value <= 1 => Ok(Formula::Truth(*value == 1)),
            ExprKind::Binary {
                op, left, right, ..
            } => {
                let op = match op {
                    Binary::Equal => Comparison::Equal,
                    Binary::NotEqual => Comparison::NotEqual,
                    Binary::Less => Comparison::Less,
                    Binary::LessEqual => Comparison::LessEqual,
                    Binary::Greater => Comparison::Greater,
                    Binary::GreaterEqual => Comparison::GreaterEqual,
                    _ => return Err(OUTSIDE.into()),
                };
                Ok(compare(
                    op,
                    self.executable_value(scope, left)?,
                    self.executable_value(scope, right)?,
                ))
            }
            ExprKind::Local(_) => Ok(compare(
                Comparison::Equal,
                self.executable_value(scope, value)?,
                Value::Integer(1),
            )),
            _ => Err(OUTSIDE.into()),
        }
    }

    pub(super) fn executable_value(&mut self, scope: &Scope, value: &Expr) -> Check<Value> {
        if value.ty != Ty::Bool {
            unsigned(value.ty)?;
        }
        match &value.kind {
            ExprKind::Number(value) => Ok(Value::Integer(i128::from(*value))),
            ExprKind::Local(slot) => {
                if let Some(value) = scope.locals.get(slot) {
                    return Ok(value.clone());
                }
                if self.source.argument(*slot)? != value.ty {
                    return Err(OUTSIDE.into());
                }
                Ok(Value::Argument(*slot))
            }
            ExprKind::Project { base, offset }
                if matches!(self.source.records, super::Records::Runtime(_)) =>
            {
                if let Some(place) = super::runtime::runtime_local_projection(value)
                    && let Some((ty, field)) = scope.tagged_fields.get(&place)
                {
                    if *ty != value.ty {
                        return Err(OUTSIDE.into());
                    }
                    return Ok(field.clone());
                }
                self.runtime_record(scope, base)?
                    .field(&self.source, *offset, value.ty)
            }
            ExprKind::Index { base, index, .. }
                if matches!(self.source.records, super::Records::Runtime(_)) =>
            {
                let (view, point) = self.runtime_index(scope, base, index, value.ty)?;
                Ok(Value::Read(
                    Box::new(view),
                    Box::new(point),
                    None,
                    unsigned(value.ty)?,
                ))
            }
            ExprKind::Len(base) => {
                let ExprKind::Local(slot) = base.kind else {
                    return Err(OUTSIDE.into());
                };
                Ok(Value::Length(Box::new(
                    self.source.view_at(slot, scope, true)?,
                )))
            }
            ExprKind::Cast {
                value: operand,
                checked: false,
            } if self.source.ranked_imports.is_some()
                && unsigned(operand.ty)? <= unsigned(value.ty)? =>
            {
                self.executable_value(scope, operand)
            }
            ExprKind::Binary {
                op: Binary::BitXor | Binary::Modulo,
                left,
                right,
                ..
            }
            | ExprKind::WrappingInteger {
                op: Binary::Multiply,
                left,
                right,
            } if self.source.ranked_imports.is_some() => {
                let operation = match value.kind {
                    ExprKind::Binary {
                        op: Binary::Modulo, ..
                    } => super::models::WordOperation::Remainder,
                    ExprKind::Binary { .. } => super::models::WordOperation::Xor,
                    _ => super::models::WordOperation::Multiply,
                };
                let bits = unsigned(value.ty)?;
                if left.ty != value.ty || right.ty != value.ty {
                    return Err(OUTSIDE.into());
                }
                let left = self.executable_value(scope, left)?;
                let right = self.executable_value(scope, right)?;
                self.defined_word(scope, operation, bits, left, right)
            }
            ExprKind::Binary {
                op: op @ (Binary::Add | Binary::Subtract),
                left,
                right,
                ..
            } => {
                let width = unsigned(value.ty)?;
                let left = self.executable_value(scope, left)?;
                let right = self.executable_value(scope, right)?;
                let value = if *op == Binary::Add {
                    add(left, right)
                } else {
                    subtract(left, right)
                };
                self.defined_scalar(scope, Value::Narrow(Box::new(value), width))
            }
            ExprKind::Binary {
                op: Binary::Multiply,
                left,
                right,
                ..
            } => {
                let (constant, operand) = match (&left.kind, &right.kind) {
                    (ExprKind::Number(scale), _) => (*scale, right.as_ref()),
                    (_, ExprKind::Number(scale)) => (*scale, left.as_ref()),
                    _ => return Err(OUTSIDE.into()),
                };
                let operand = self.executable_value(scope, operand)?;
                let scaled = Value::Scale(Box::new(operand), constant);
                self.defined_scalar(scope, Value::Narrow(Box::new(scaled), unsigned(value.ty)?))
            }
            ExprKind::Binary {
                op: Binary::Divide,
                left,
                right,
                ..
            } => {
                let ExprKind::Number(divisor) = right.kind else {
                    return Err(OUTSIDE.into());
                };
                let dividend = self.executable_value(scope, left)?;
                if divisor == 0
                    || !total_with_budget(&dividend, &mut 256)
                    || contains_quotient(&dividend)
                {
                    return Err(OUTSIDE.into());
                }
                Ok(Value::Quotient(
                    Box::new(dividend),
                    divisor,
                    unsigned(value.ty)?,
                ))
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    pub(super) fn when(
        &mut self,
        scope: &Scope,
        condition: &Formula,
        wanted: bool,
    ) -> Check<Vec<Scope>> {
        self.step()?;
        if let Some(sure) = self.decide(scope, condition) {
            return Ok(if sure == wanted {
                vec![scope.clone()]
            } else {
                Vec::new()
            });
        }
        match condition {
            Formula::Compare(op, left, right) => {
                let left = self.defined_scalar(scope, left.clone())?;
                let right = self.defined_scalar(scope, right.clone())?;
                let selected = if wanted {
                    compare(*op, left, right)
                } else {
                    opposite(*op, left, right)
                };
                // The operands have already been checked on this immutable
                // path; a normalized comparison can rule out its opposite.
                if scope.next_call != 0
                    && let Formula::Compare(operator, first, second) = &selected
                    && let Formula::Compare(denied, a, b) =
                        opposite(*operator, first.clone(), second.clone())
                    && self.direct_affine(scope, denied, &a, &b)
                {
                    return Ok(Vec::new());
                }
                if let Formula::Compare(Comparison::NotEqual, left, right) = selected {
                    return self.when_either(
                        scope,
                        &compare(Comparison::Less, left.clone(), right.clone()),
                        &compare(Comparison::Less, right, left),
                        true,
                    );
                }
                let mut under = scope.clone();
                under.remember(selected);
                Ok(vec![under])
            }
            Formula::And(left, right) if wanted => self.when_both(scope, left, right, wanted),
            Formula::And(left, right) => self.when_either(scope, left, right, wanted),
            Formula::Or(left, right) if wanted => self.when_either(scope, left, right, wanted),
            Formula::Or(left, right) => self.when_both(scope, left, right, wanted),
            Formula::If(guard, yes, no) => {
                let mut paths = Vec::new();
                for (choice, branch) in [(true, yes), (false, no)] {
                    for path in self.when(scope, guard, choice)? {
                        paths.extend(self.when(&path, branch, wanted)?);
                    }
                }
                bounded(paths)
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn when_both(
        &mut self,
        scope: &Scope,
        left: &Formula,
        right: &Formula,
        wanted: bool,
    ) -> Check<Vec<Scope>> {
        let mut paths = Vec::new();
        for path in self.when(scope, left, wanted)? {
            paths.extend(self.when(&path, right, wanted)?);
        }
        bounded(paths)
    }

    fn when_either(
        &mut self,
        scope: &Scope,
        left: &Formula,
        right: &Formula,
        wanted: bool,
    ) -> Check<Vec<Scope>> {
        let mut paths = self.when(scope, left, wanted)?;
        for other in self.when(scope, left, !wanted)? {
            paths.extend(self.when(&other, right, wanted)?);
        }
        bounded(paths)
    }

    pub(super) fn decide(&mut self, scope: &Scope, formula: &Formula) -> Option<bool> {
        let rewritten = scope.rewrite(formula);
        if scope.knows(&rewritten) || scope.known_remainder_bound(&rewritten) {
            return Some(true);
        }
        match formula {
            Formula::Truth(truth) => Some(*truth),
            Formula::Compare(op, left, right) => {
                let complement = opposite(*op, left.clone(), right.clone());
                let rewritten = scope.rewrite(&complement);
                if scope.knows(&rewritten) || scope.known_remainder_bound(&rewritten) {
                    return Some(false);
                }
                let true_if = |checker: &mut Self, op, left: &Value, right: &Value| {
                    if op == Comparison::NotEqual {
                        return checker.direct_implies(scope, Comparison::Less, left, right)
                            || checker.direct_implies(scope, Comparison::Less, right, left);
                    }
                    checker.direct_implies(scope, op, left, right)
                };
                let Formula::Compare(no, first, second) = complement else {
                    return None;
                };
                if true_if(self, *op, left, right) {
                    Some(true)
                } else if true_if(self, no, &first, &second) {
                    Some(false)
                } else {
                    None
                }
            }
            Formula::And(left, right) => {
                if self.decide(scope, left)? {
                    self.decide(scope, right)
                } else {
                    Some(false)
                }
            }
            Formula::Or(left, right) => {
                if self.decide(scope, left)? {
                    Some(true)
                } else {
                    self.decide(scope, right)
                }
            }
            Formula::If(guard, yes, no) => match self.decide(scope, guard)? {
                true => self.decide(scope, yes),
                false => self.decide(scope, no),
            },
            _ => None,
        }
    }

    pub(super) fn equal_observation(&mut self, scope: &Scope, left: &Value, right: &Value) -> bool {
        let (left, right) = match (left, right) {
            (Value::LexRank(left, first), Value::LexRank(right, second)) if left == right => {
                (first, second)
            }
            (Value::Read(left, first, a, w), Value::Read(right, second, b, v))
                if left == right && a == b && w == v =>
            {
                (first, second)
            }
            _ => return false,
        };
        self.direct_implies(scope, Comparison::Equal, left, right)
    }

    fn direct_implies(
        &mut self,
        scope: &Scope,
        op: Comparison,
        left: &Value,
        right: &Value,
    ) -> bool {
        if !total(left) || !total(right) {
            return false;
        }
        let Ok(goals) = self.comparison(op, left, right) else {
            return false;
        };
        let premises: Vec<_> = scope
            .formulas
            .iter()
            .filter_map(|fact| {
                let Formula::Compare(op, left, right) = fact else {
                    return None;
                };
                self.comparison(*op, left, right).ok()
            })
            .flatten()
            .collect();
        goals.iter().all(|goal| {
            goal.terms.is_empty() && goal.constant >= 0
                || premises
                    .iter()
                    .any(|row| row.terms == goal.terms && row.constant <= goal.constant)
        })
    }

    pub(super) fn expose(&mut self, scope: &Scope) -> Check<Scope> {
        let mut result = scope.clone();
        loop {
            self.step()?;
            let selected = result
                .formulas
                .iter()
                .enumerate()
                .find_map(|(index, formula)| {
                    let Formula::If(guard, yes, no) = formula else {
                        return None;
                    };
                    if self.branch_requirements && matches!(no.as_ref(), Formula::Truth(false)) {
                        let forced = Formula::And(guard.clone(), yes.clone());
                        return Some((index, forced));
                    }
                    let known = self.decide(&result, guard)?;
                    Some((
                        index,
                        if known {
                            yes.as_ref().clone()
                        } else {
                            no.as_ref().clone()
                        },
                    ))
                });
            let Some((index, formula)) = selected else {
                return Ok(result);
            };
            result.formulas.remove(index);
            result.remember(formula);
        }
    }

    fn join_windows(&mut self, scope: &Scope, goal: &Formula) -> Check<bool> {
        let Formula::Bytes {
            left,
            left_at,
            right,
            right_at,
            length,
        } = goal
        else {
            return Err(OUTSIDE.into());
        };
        let (left, right) = (*left, *right);
        let (left_at, right_at, length) = (
            self.window_term(left_at)?,
            self.window_term(right_at)?,
            self.window_term(length)?,
        );
        let mut segments = Vec::new();
        for fact in &scope.formulas {
            let Formula::Bytes {
                left: a,
                left_at: at,
                right: b,
                right_at: offset,
                length: count,
            } = fact
            else {
                continue;
            };
            let (first, second) = if (*a, *b) == (left, right) {
                (at, offset)
            } else if (*a, *b) == (right, left) {
                (offset, at)
            } else {
                continue;
            };
            segments.push((
                self.window_term(first)?,
                self.window_term(second)?,
                self.window_term(count)?,
            ));
        }
        let mut prefixes = vec![Linear::constant(0)];
        for _ in 0..segments.len() {
            let mut next = Vec::new();
            for prefix in prefixes {
                let at = left_at.clone().add(prefix.clone())?;
                let offset = right_at.clone().add(prefix.clone())?;
                for (a, b, extent) in &segments {
                    if a != &at || b != &offset {
                        continue;
                    }
                    let end = prefix.clone().add(extent.clone())?;
                    if end == length {
                        return Ok(true);
                    }
                    if end != prefix && !next.contains(&end) {
                        next.push(end);
                    }
                    if next.len() > PATHS {
                        return Err("byte window coverage exceeds capacity".into());
                    }
                }
            }
            if next.is_empty() {
                return Ok(false);
            }
            prefixes = next;
        }
        Ok(false)
    }

    fn window_term(&mut self, value: &Value) -> Check<Linear> {
        if !total(value) {
            return Err(OUTSIDE.into());
        }
        self.linear(value)
    }

    fn shifted_binder_body(body: &Formula) -> Option<Formula> {
        if !matches!(body, Formula::Compare(..)) {
            return None;
        }
        Some(body.open(&add(Value::Integer(1), Value::Bound(0))))
    }

    // The coefficient is computed from the whole typed symbolic expression.
    // The remaining terms must be total, with no reads or nested binders.
    fn binder_coefficient(point: &Value, mut capacity: usize) -> Option<i128> {
        capacity = capacity.checked_sub(1)?;
        match point {
            Value::Bound(0) => Some(1),
            Value::Add(a, b) => Self::binder_coefficient(a, capacity)?
                .checked_add(Self::binder_coefficient(b, capacity)?),
            Value::Subtract(a, b) => Self::binder_coefficient(a, capacity)?
                .checked_sub(Self::binder_coefficient(b, capacity)?),
            Value::Scale(value, factor) => {
                Self::binder_coefficient(value, capacity)?.checked_mul(i128::from(*factor))
            }
            other if total(other) => Some(0),
            _ => None,
        }
    }

    fn same_binder_observation(&mut self, scope: &Scope, left: &Value, right: &Value) -> bool {
        if left == right {
            return true;
        }
        let (left, right) = match (left, right) {
            (Value::LexRank(first, left), Value::LexRank(second, right)) if first == second => {
                (left, right)
            }
            (Value::Read(first, left, a, w), Value::Read(second, right, b, v))
                if first == second && a == b && w == v =>
            {
                (left, right)
            }
            _ => return false,
        };
        let Some(coefficient) = Self::binder_coefficient(left, 64) else {
            return false;
        };
        if Self::binder_coefficient(right, 64) != Some(coefficient) {
            return false;
        }
        let offset = |value: &Value| {
            value.map(0, &|value, _| {
                matches!(value, Value::Bound(0)).then_some(Value::Integer(0))
            })
        };
        self.direct_implies(scope, Comparison::Equal, &offset(left), &offset(right))
    }

    fn same_binder_body(&mut self, scope: &Scope, left: &Formula, right: &Formula) -> bool {
        left == right
            || matches!((left, right),
            (Formula::Compare(a, x, y), Formula::Compare(b, u, v))
                if (a == b || (*b == Comparison::LessEqual && matches!(a, Comparison::Equal | Comparison::Less)))
                    && self.same_binder_observation(scope, x, u) && self.same_binder_observation(scope, y, v))
    }

    fn starts_with_displaced_read(body: &Formula) -> bool {
        let Formula::Compare(_, left, right) = body else {
            return false;
        };
        [left, right].iter().any(|value| {
            matches!(value, Value::Read(_, index, ..) | Value::LexRank(_, index)
                if matches!(index.as_ref(), Value::Add(start, relative)
                    if **relative == Value::Bound(0) && total_with_budget(start, &mut 256)))
        })
    }

    fn static_binder_guard(guard: &Formula) -> bool {
        match guard {
            Formula::Compare(_, left, right) => {
                Self::binder_coefficient(left, 64).is_some()
                    && Self::binder_coefficient(right, 64).is_some()
            }
            Formula::And(left, right) => {
                Self::static_binder_guard(left) && Self::static_binder_guard(right)
            }
            _ => false,
        }
    }

    fn guarded_binder_body(body: &Formula) -> Option<&Formula> {
        let Formula::If(guard, selected, otherwise) = body else {
            return None;
        };
        (matches!(otherwise.as_ref(), Formula::Truth(true)) && Self::static_binder_guard(guard))
            .then_some(selected.as_ref())
    }

    // Close a quantified prefix, or a prefix and its adjacent suffix.
    // Compare the same binder at an exact shared cut before joining bounds.
    fn cover_bounded_range(
        &mut self,
        scope: &Scope,
        extent: &Value,
        body: &Formula,
    ) -> Check<bool> {
        if !self.logical_views
            || !matches!(body, Formula::Compare(..))
            || !total_with_budget(extent, &mut 256)
        {
            return Ok(false);
        }
        for fact in &scope.formulas {
            let Formula::Bounded {
                existential: false,
                extent: cut,
                body: prefix,
            } = fact
            else {
                continue;
            };
            if !total_with_budget(cut, &mut 256) || !self.same_binder_body(scope, prefix, body) {
                continue;
            }
            if self.direct_implies(scope, Comparison::LessEqual, extent, cut) {
                return Ok(true);
            }
            let shifted = body.open(&add(cut.clone(), Value::Bound(0)));
            for fact in &scope.formulas {
                let Formula::Bounded {
                    existential: false,
                    extent: rest,
                    body: suffix,
                } = fact
                else {
                    continue;
                };
                if !total_with_budget(rest, &mut 256)
                    || !self.same_binder_body(scope, suffix, &shifted)
                    || !self.direct_implies(
                        scope,
                        Comparison::LessEqual,
                        extent,
                        &add(cut.clone(), rest.clone()),
                    )
                {
                    continue;
                }
                self.require(
                    scope,
                    &compare(Comparison::LessEqual, Value::Integer(0), cut.clone()),
                )?;
                self.require(
                    scope,
                    &compare(Comparison::LessEqual, Value::Integer(0), rest.clone()),
                )?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    // A checked prefix or one-position shifted suffix covers all but one
    // position. Verify that remaining endpoint under its interval guard.
    fn extend_bounded_prefix(
        &mut self,
        scope: &Scope,
        extent: &Value,
        body: &Formula,
    ) -> Check<()> {
        if !total_with_budget(extent, &mut 256) {
            return Err(OUTSIDE.into());
        }
        if let Some(guarded) = Self::guarded_binder_body(body) {
            for fact in &scope.formulas {
                let Formula::Bounded {
                    existential: false,
                    extent: covered,
                    body: checked,
                } = fact
                else {
                    continue;
                };
                if total_with_budget(covered, &mut 256)
                    && self.same_binder_body(scope, checked, guarded)
                {
                    return self.require(
                        scope,
                        &compare(Comparison::LessEqual, extent.clone(), covered.clone()),
                    );
                }
            }
        }
        let one = Value::Integer(1);
        let shorter = subtract(extent.clone(), one.clone());
        let prior = scope.formulas.iter().find_map(|fact| {
            let Formula::Bounded {
                existential: false,
                extent: old_bound,
                body: old_body,
            } = fact
            else {
                return None;
            };
            if old_body.as_ref() == body
                && (*old_bound == shorter || add(old_bound.clone(), one.clone()) == *extent)
            {
                Some(old_bound.clone())
            } else {
                None
            }
        });
        let suffix_cut = if prior.is_none()
            && let Some(shifted) = Self::shifted_binder_body(body)
            && shifted != *body
        {
            scope.formulas.iter().find_map(|fact| {
                let Formula::Bounded {
                    existential: false,
                    extent: bound,
                    body: was,
                } = fact
                else {
                    return None;
                };
                (self.same_binder_body(scope, was, &shifted)
                    && self.direct_implies(scope, Comparison::Equal, bound, &shorter))
                .then_some(bound.clone())
            })
        } else {
            None
        };
        if let Some(bound) = suffix_cut.as_ref() {
            self.require(
                scope,
                &compare(Comparison::LessEqual, Value::Integer(0), bound.clone()),
            )?;
        }
        let point = prior.clone().unwrap_or(Value::Integer(0));
        self.require(
            scope,
            &compare(Comparison::LessEqual, Value::Integer(0), point.clone()),
        )?;
        let remaining = compare(Comparison::Less, point.clone(), extent.clone());
        let capacity = compare(
            Comparison::LessEqual,
            extent.clone(),
            add(suffix_cut.clone().unwrap_or(point.clone()), one),
        );
        let endpoint = prior.unwrap_or_else(|| {
            if suffix_cut.is_some() || Self::starts_with_displaced_read(body) {
                Value::Integer(0)
            } else {
                shorter
            }
        });
        let at_endpoint = body.open(&endpoint);
        for path in self.when(scope, &remaining, true)? {
            self.require(&path, &capacity)?;
            self.require_forward(&path, &at_endpoint)?;
        }
        Ok(())
    }

    pub(super) fn require_forward(&mut self, scope: &Scope, formula: &Formula) -> Check<()> {
        self.step()?;
        let scope = self.expose(scope)?;
        if self.decide(&scope, formula) == Some(true)
            || matches!(formula, Formula::Compare(..))
                && scope
                    .formulas
                    .iter()
                    .any(|fact| self.same_binder_body(&scope, fact, formula))
        {
            return Ok(());
        }
        if self.branch_requirements
            && let Some((index, Formula::If(guard, yes, no))) = scope
                .formulas
                .iter()
                .enumerate()
                .find(|(_, f)| matches!(f, Formula::If(..)))
        {
            let (guard, yes, no) = (
                guard.as_ref().clone(),
                yes.as_ref().clone(),
                no.as_ref().clone(),
            );
            let mut base = scope;
            base.formulas.remove(index);
            for (truth, consequence) in [(true, yes), (false, no)] {
                for mut case in self.when(&base, &guard, truth)? {
                    case.remember(consequence.clone());
                    self.require_forward(&case, formula)?;
                }
            }
            return Ok(());
        }
        if self.branch_requirements
            && let Some((index, Formula::Or(left, right))) = scope
                .formulas
                .iter()
                .enumerate()
                .find(|(_, f)| matches!(f, Formula::Or(_, _)))
        {
            let branches = [left.as_ref().clone(), right.as_ref().clone()];
            let mut base = scope;
            base.formulas.remove(index);
            for premise in branches {
                let mut case = base.clone();
                case.remember(premise);
                self.require_forward(&case, formula)?;
            }
            return Ok(());
        }
        if let Some((index, left, right)) =
            scope.formulas.iter().enumerate().find_map(|(index, fact)| {
                let Formula::Compare(Comparison::NotEqual, left, right) = fact else {
                    return None;
                };
                Some((index, left.clone(), right.clone()))
            })
        {
            let mut base = scope;
            base.formulas.remove(index);
            for (low, high) in [(left.clone(), right.clone()), (right, left)] {
                let strict = compare(Comparison::Less, low, high);
                if self.decide(&base, &strict) != Some(false) {
                    let mut path = base.clone();
                    path.remember(strict);
                    self.require_forward(&path, formula)?;
                }
            }
            return Ok(());
        }
        match formula {
            Formula::If(guard, yes, no) => {
                for (choice, branch) in [(true, yes), (false, no)] {
                    for path in self.when(&scope, guard, choice)? {
                        self.require_forward(&path, branch)?;
                    }
                }
                Ok(())
            }
            Formula::And(left, right) => {
                self.require_forward(&scope, left)?;
                self.require_forward(&scope, right)
            }
            Formula::Compare(Comparison::NotEqual, left, right) => {
                for forbidden in self.when(
                    &scope,
                    &compare(Comparison::Equal, left.clone(), right.clone()),
                    true,
                )? {
                    self.contradiction(forbidden)?;
                }
                Ok(())
            }
            Formula::Bytes { .. } => {
                if self.join_windows(&scope, formula)?
                    || self.compose_windows(&scope, formula)?
                    || self.reflexive_window(&scope, formula)?
                {
                    Ok(())
                } else {
                    Err("the immutable byte windows do not cover the asserted equality".into())
                }
            }
            Formula::Truth(false) => self.contradiction(scope),
            Formula::Bounded {
                existential: false,
                extent,
                body,
            } => {
                if self.window_proves_contents(&scope, extent, body)?
                    || self.cover_bounded_range(&scope, extent, body)?
                {
                    Ok(())
                } else {
                    self.extend_bounded_prefix(&scope, extent, body)
                }
            }
            _ => self.require(&scope, formula),
        }
    }
}

fn contains_quotient(term: &Value) -> bool {
    match term {
        Value::Quotient(..) => true,
        Value::Add(a, b) | Value::Subtract(a, b) => contains_quotient(a) || contains_quotient(b),
        Value::Scale(a, _) => contains_quotient(a),
        _ => false,
    }
}

fn total(term: &Value) -> bool {
    match term {
        Value::Integer(_) | Value::Argument(_) | Value::Arbitrary(_) => true,
        Value::Length(sequence) => matches!(sequence.as_ref(), super::View::Argument(_)),
        Value::Add(left, right) | Value::Subtract(left, right) => total(left) && total(right),
        Value::Scale(value, _) | Value::Quotient(value, ..) => total(value),
        _ => false,
    }
}

pub(super) fn total_with_budget(term: &Value, budget: &mut usize) -> bool {
    let Some(left) = budget.checked_sub(1) else {
        return false;
    };
    *budget = left;
    match term {
        Value::Add(left, right) | Value::Subtract(left, right) => {
            total_with_budget(left, budget) && total_with_budget(right, budget)
        }
        Value::Scale(value, _) | Value::Quotient(value, ..) => total_with_budget(value, budget),
        other => total(other),
    }
}

fn bounded(paths: Vec<Scope>) -> Check<Vec<Scope>> {
    if paths.len() > PATHS {
        Err("scoped lemma exceeds branch capacity".into())
    } else {
        Ok(paths)
    }
}

#[path = "portable_source_lemma_windows.rs"]
mod windows;

fn add(left: Value, right: Value) -> Value {
    Value::Add(Box::new(left), Box::new(right))
}

fn subtract(left: Value, right: Value) -> Value {
    Value::Subtract(Box::new(left), Box::new(right))
}

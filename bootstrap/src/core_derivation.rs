// Copyright Bret Taylor

//! Reconstruct the versioned projection checked by the Lean fill theorem.

mod byte_order;
pub(crate) mod portable_subject;
mod sequential;
mod sha256_rounds;
mod typed_projection;

pub(crate) use sequential::{check_fingerprint_model, check_publication_model};

use std::{ffi::OsString, fmt::Write as _, io::Write as _, path::PathBuf, process::ExitCode};

use truss::digest::{Digest, sha256};

use crate::{
    core_validate,
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, Program, Stmt, Ty},
    package::{Inputs, TARGET},
    proof::{Comparison, Predicate, Term},
};

const MODEL: &str = include_str!("../../verification/clear-words.model");
const WORD: Ty = Ty::Unsigned(64);
const SLICE: Ty = Ty::Slice {
    element: Element::Unsigned(64),
    mutable: true,
};
const UNSUPPORTED: &str = "typed core is outside the clear-words derivation fragment";

type Checked<T> = Result<T, String>;

pub(crate) fn export_portable_judgment(args: Vec<OsString>) -> Checked<ExitCode> {
    let [package, function] = args.as_slice() else {
        return Err("expected a package path and a portable judgment function".into());
    };
    execute(vec![
        package.clone(),
        "--function".into(),
        function.clone(),
        "--portable-judgment".into(),
    ])
}

pub fn execute(args: Vec<OsString>) -> Checked<ExitCode> {
    let mut package = None;
    let mut function = None;
    let mut package_derivation: Option<fn(&Inputs) -> Checked<ExitCode>> = None;
    let mut sequential = false;
    let mut model_plan = false;
    let mut no_probe_rules = false;
    let mut portable_judgment = false;
    let mut replay_only = false;
    let mut expected_contract = None;
    let mut args = args.into_iter();
    while let Some(argument) = args.next() {
        match argument.to_str() {
            Some("--sequential") if !sequential => sequential = true,
            Some("--model-plan") if !model_plan => model_plan = true,
            Some("--no-probe-rules") if !no_probe_rules => no_probe_rules = true,
            Some("--portable-judgment") if !portable_judgment => portable_judgment = true,
            Some("--replay-only") if !replay_only => replay_only = true,
            Some("--expect-contract") if expected_contract.is_none() => {
                expected_contract = Some(
                    args.next()
                        .and_then(|value| value.into_string().ok())
                        .filter(|value| {
                            value.len() == 64
                                && value.bytes().all(|byte| {
                                    byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)
                                })
                        })
                        .ok_or("--expect-contract requires a lowercase SHA-256 digest")?,
                );
            }
            Some("--byte-order") if package_derivation.is_none() => {
                package_derivation = Some(byte_order::execute);
            }
            Some("--sha256-rounds") if package_derivation.is_none() => {
                package_derivation = Some(sha256_rounds::execute);
            }
            Some("--sha256-block") if package_derivation.is_none() => {
                package_derivation = Some(sha256_rounds::execute_block);
            }
            Some("--sha256-finish") if package_derivation.is_none() => {
                package_derivation = Some(sha256_rounds::execute_finish);
            }
            Some("--sha256-stream") if package_derivation.is_none() => {
                package_derivation = Some(sha256_rounds::execute_stream);
            }
            Some("--function") if function.is_none() => {
                function = Some(
                    args.next()
                        .and_then(|name| name.into_string().ok())
                        .filter(|name| !name.is_empty() && !name.starts_with('-'))
                        .ok_or("--function requires a Truss function name")?,
                );
            }
            Some(flag) if flag.starts_with('-') => {
                return Err(format!("unknown verify-core option {flag}"));
            }
            _ if package.is_none() => package = Some(PathBuf::from(argument)),
            _ => return Err("verify-core accepts one package directory".into()),
        }
    }
    let inputs = Inputs::resolve(&package.unwrap_or_else(|| PathBuf::from(".")))?;
    if let Some(derive) = package_derivation {
        if function.is_some()
            || sequential
            || model_plan
            || no_probe_rules
            || portable_judgment
            || replay_only
            || expected_contract.is_some()
        {
            return Err("verify-core accepts only one derivation".into());
        }
        return derive(&inputs);
    }
    if expected_contract.is_some() && !sequential {
        return Err("--expect-contract requires --sequential".into());
    }
    if model_plan && !sequential {
        return Err("--model-plan requires --sequential".into());
    }
    if replay_only && !sequential && !no_probe_rules {
        return Err("--replay-only requires --sequential or --no-probe-rules".into());
    }
    if [sequential, portable_judgment, no_probe_rules]
        .into_iter()
        .filter(|selected| *selected)
        .count()
        > 1
    {
        return Err("verify-core accepts only one derivation".into());
    }
    let name = function
        .ok_or("verify-core requires a derivation such as --function or --sha256-stream")?;
    let loaded = inputs.load_checked_lock()?;
    let program = loaded.elaborate()?;
    core_validate::validate(&program).map_err(|err| format!("invalid typed core: {err}"))?;
    let (scope, operation) = if no_probe_rules || model_plan {
        match name.split_once('.') {
            Some((contract, operation)) => {
                let binding = loaded
                    .bindings
                    .iter()
                    .position(|binding| {
                        binding.declaring.is_none() && binding.contract.name == contract
                    })
                    .ok_or(if no_probe_rules {
                        "no required contract for the selected probe closure"
                    } else {
                        "no required contract for the selected model closure"
                    })?;
                (Some(binding), operation)
            }
            None => (None, name.as_str()),
        }
    } else {
        (None, name.as_str())
    };
    let mut candidates = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.representation_scope == scope && f.name == operation);
    let (id, root) = candidates.next().ok_or_else(|| {
        if scope.is_none() {
            format!("no approved application function named {name}")
        } else {
            format!("no approved provider function named {name}")
        }
    })?;
    if (sequential || portable_judgment || no_probe_rules) && candidates.next().is_some() {
        return Err(if scope.is_none() {
            format!("ambiguous application function {name}")
        } else {
            format!("ambiguous provider function {name}")
        });
    }
    if portable_judgment {
        let bytes = portable_subject::encode(root)?;
        crate::proof::verify_diagnostic(&program, &mut crate::proof_cache::Cache::default())
            .map_err(|error| format!("source verification failed: {error}"))?;
        std::io::stdout()
            .lock()
            .write_all(&bytes)
            .map_err(|error| error.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }
    if sequential || no_probe_rules {
        let cache = if replay_only {
            crate::load_proof_cache(
                &inputs.root.join("build").join(TARGET).join(".proof-cache"),
                true,
                false,
            )
            .map_err(|error| error.to_string())?
        } else {
            crate::proof_cache::Cache::default()
        };
        if sequential {
            return sequential::execute(
                &loaded,
                &program,
                id,
                expected_contract.as_deref(),
                cache,
                model_plan,
            );
        }
        return verify_probe_independence(&loaded, &program, id, &name, cache);
    }
    let (callee, model) = check_fill_model(&program, id)?;
    println!(
        "verified truss-core-model-v1 for {} using {}\n\
         target {TARGET}\n\
         scope one initialized exclusive UInt64 slice of any admitted extent\n\
         claim termination, no language trap, zero-filled extent, unchanged outside frame, and returned extent\n\
         source-sha256 {}\nlock-sha256 {}\ncore-model-sha256 {model}",
        root.name, program.functions[callee].name, loaded.source_id, loaded.lock_id,
    );
    Ok(ExitCode::SUCCESS)
}

fn verify_probe_independence(
    loaded: &crate::package::Loaded,
    program: &Program,
    root: usize,
    name: &str,
    mut cache: crate::proof_cache::Cache,
) -> Checked<ExitCode> {
    if program.functions[root].proof.ensures.is_none() {
        return Err("the selected function needs a source postcondition".into());
    }
    let mut closure = std::collections::BTreeSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if closure.insert(id) {
            pending.extend(program.functions[id].calls.iter().copied());
            pending.extend(program.functions[id].proof.computed_reference);
        }
    }
    crate::proof::verify_source_closure(program, &mut cache, &closure)
        .map_err(|error| format!("source verification failed: {error}"))?;
    println!(
        "verified source without specialized probe or FNV-1a rules for {name}\n\
         checked-functions {}\nchecked-model-declarations {}\n\
         scope source call closure and named model declarations\n\
         source-sha256 {}\nlock-sha256 {}",
        closure.len(),
        program.proof_lemmas.len(),
        loaded.source_id,
        loaded.lock_id,
    );
    Ok(ExitCode::SUCCESS)
}

pub(crate) fn check_fill_model(program: &Program, root: usize) -> Checked<(usize, Digest)> {
    let root = program.functions.get(root).ok_or(UNSUPPORTED)?;
    let &[callee] = root.calls.as_slice() else {
        return Err(UNSUPPORTED.into());
    };
    let helper = program.functions.get(callee).ok_or(UNSUPPORTED)?;
    check_signature(root, &[SLICE])?;
    check_signature(helper, &[SLICE, WORD])?;
    if !helper.calls.is_empty() {
        return Err(UNSUPPORTED.into());
    }
    crate::proof_budget::function_depth(&root.body)?;
    crate::proof_budget::function_depth(&helper.body)?;

    let helper_body = Projection::new(result_slot(helper)?, None).block(&helper.body, true)?;
    let mut projection = Projection::new(result_slot(root)?, Some((callee, &helper_body)));
    let body = projection.block(&root.body, true)?;
    let model = format!(
        "truss-core-model-v1\nroot {}\nhelper {}\n{}command {body}\n",
        contract(root)?,
        contract(helper)?,
        projection.loop_clauses,
    );
    if model != MODEL {
        let mismatch = model.lines().zip(MODEL.lines()).position(|(a, b)| a != b);
        return Err(match mismatch {
            Some(1) => "root contract differs from the mechanized derivation".into(),
            Some(2) => "helper contract differs from the mechanized derivation".into(),
            Some(3) => "loop obligations differ from the mechanized derivation".into(),
            _ => "program differs from the mechanized derivation".into(),
        });
    }

    Ok((callee, sha256(model.as_bytes())))
}

fn check_signature(function: &Function, parameters: &[Ty]) -> Checked<()> {
    if function.representation_scope.is_some()
        || function.parameters != parameters.len()
        || function.locals.get(..function.parameters) != Some(parameters)
        || !function.locals[1..].iter().all(|ty| *ty == WORD)
        || function.result != WORD
        || function.host_io
        || function.borrowed_result.is_some()
        || function.reads != [0]
        || function.proof.writes != [0]
        || !function.proof.no_trap
        || !function.proof.terminates
    {
        return Err(UNSUPPORTED.into());
    }
    Ok(())
}

struct Projection<'a> {
    result_slot: usize,
    helper: Option<(usize, &'a str)>,
    loops: usize,
    loop_clauses: String,
}

impl<'a> Projection<'a> {
    fn new(result_slot: usize, helper: Option<(usize, &'a str)>) -> Self {
        Self {
            result_slot,
            helper,
            loops: 0,
            loop_clauses: String::new(),
        }
    }

    fn block(&mut self, block: &Block, returns: bool) -> Checked<String> {
        if block.statements.len() > MODEL.len() {
            return Err(UNSUPPORTED.into());
        }
        let mut commands = block
            .statements
            .iter()
            .map(|stmt| self.statement(stmt))
            .collect::<Checked<Vec<_>>>()?;
        match (&block.tail, returns) {
            (Some(value), true) => {
                commands.push(format!("(return {})", word(value, self.result_slot)?))
            }
            (None, false) => {}
            _ => return Err(UNSUPPORTED.into()),
        }
        let mut commands = commands.into_iter().rev();
        let tail = commands.next().unwrap_or_else(|| "skip".into());
        Ok(commands.fold(tail, |tail, before| format!("(seq {before} {tail})")))
    }

    fn statement(&mut self, stmt: &Stmt) -> Checked<String> {
        let slot = self.result_slot;
        let word = |expr| word(expr, slot);
        Ok(match stmt {
            Stmt::Set(
                slot,
                Expr {
                    kind:
                        ExprKind::Call {
                            callee: Callee::Function(id),
                            args,
                        },
                    ty: WORD,
                    ..
                },
            ) => {
                let Some((target, body)) = self.helper else {
                    return Err(UNSUPPORTED.into());
                };
                let [view, index] = args.as_slice() else {
                    return Err(UNSUPPORTED.into());
                };
                if *id != target || !is_slice(view) {
                    return Err(UNSUPPORTED.into());
                }
                format!(
                    "(call {} ({}) {body})",
                    local(*slot, self.result_slot)?,
                    word(index)?
                )
            }
            Stmt::Set(local_slot, value) => {
                format!("(assign {} {})", local(*local_slot, slot)?, word(value)?)
            }
            Stmt::Store { base, index, value } if is_slice(base) => {
                format!("(store {} {})", word(index)?, word(value)?)
            }
            Stmt::While {
                condition,
                body,
                proof,
            } => {
                let id = self.loops;
                self.loops += 1;
                let [invariant] = proof.invariants.as_slice() else {
                    return Err("loop requires the verified invariant".into());
                };
                let decreases = proof
                    .decreases
                    .as_ref()
                    .ok_or("loop requires the verified decreases measure")?;
                writeln!(
                    self.loop_clauses,
                    "loop {id} (invariant {}) (decreases {})",
                    predicate(invariant, slot, false)?,
                    term(decreases, slot, false)?
                )
                .unwrap();
                let ExprKind::Binary {
                    op: Binary::Less,
                    left,
                    right,
                    ..
                } = &condition.kind
                else {
                    return Err(UNSUPPORTED.into());
                };
                format!(
                    "(loop {id} (< {} {}) {})",
                    word(left)?,
                    word(right)?,
                    self.block(body, false)?
                )
            }
            _ => return Err(UNSUPPORTED.into()),
        })
    }
}

fn contract(function: &Function) -> Checked<String> {
    let mut contract = "(requires".to_owned();
    let slot = result_slot(function)?;
    for requirement in &function.proof.requires {
        write!(contract, " {}", predicate(requirement, slot, false)?).unwrap();
    }
    let (_, postcondition) = function
        .proof
        .ensures
        .as_ref()
        .ok_or("missing postcondition in the mechanized fragment")?;
    write!(
        contract,
        ") (ensures {})",
        predicate(postcondition, slot, true)?
    )
    .unwrap();
    Ok(contract)
}

fn result_slot(function: &Function) -> Checked<usize> {
    function
        .proof
        .ensures
        .as_ref()
        .map(|(slot, _)| *slot)
        .ok_or_else(|| "missing postcondition in the mechanized fragment".into())
}

fn predicate(value: &Predicate, result_slot: usize, postcondition: bool) -> Checked<String> {
    let term = |value| term(value, result_slot, postcondition);
    Ok(match value {
        Predicate::Truth(value) => value.to_string(),
        Predicate::And(left, right) => format!(
            "(and {} {})",
            predicate(left, result_slot, postcondition)?,
            predicate(right, result_slot, postcondition)?
        ),
        Predicate::Compare(comparison, left, right) => {
            let symbol = match comparison {
                Comparison::Equal => "=",
                Comparison::Less => "<",
                Comparison::LessEqual => "<=",
                _ => return Err(UNSUPPORTED.into()),
            };
            format!("({symbol} {} {})", term(left)?, term(right)?)
        }
        _ => return Err(UNSUPPORTED.into()),
    })
}

fn term(value: &Term, result_slot: usize, postcondition: bool) -> Checked<String> {
    let render = |value| term(value, result_slot, postcondition);
    Ok(match value {
        Term::Constant(value) => u64::try_from(*value).map_err(|_| UNSUPPORTED)?.to_string(),
        Term::Local(slot) if postcondition && *slot == result_slot => "result".into(),
        Term::Local(slot) => format!("(local {})", local(*slot, result_slot)?),
        Term::Length(0) => "length".into(),
        Term::Index {
            local: 0,
            index,
            ty: WORD,
        } => format!("(load {})", render(index)?),
        Term::Old(value) => format!("(old {})", render(value)?),
        Term::Subtract(left, right) => {
            format!("(- {} {})", render(left)?, render(right)?)
        }
        _ => return Err(UNSUPPORTED.into()),
    })
}

fn word(value: &Expr, result_slot: usize) -> Checked<String> {
    if value.ty != WORD {
        return Err(UNSUPPORTED.into());
    }
    Ok(match &value.kind {
        ExprKind::Number(value) => value.to_string(),
        ExprKind::Local(slot) => format!("(local {})", local(*slot, result_slot)?),
        ExprKind::Len(slice) if is_slice(slice) => "length".into(),
        ExprKind::Index {
            base,
            index,
            checked: true,
        } if is_slice(base) => format!("(load {})", word(index, result_slot)?),
        ExprKind::Binary {
            op: Binary::Add,
            left,
            right,
            checked: true,
        } => {
            format!(
                "(+ {} {})",
                word(left, result_slot)?,
                word(right, result_slot)?
            )
        }
        _ => return Err(UNSUPPORTED.into()),
    })
}

fn is_slice(value: &Expr) -> bool {
    value.ty == SLICE && matches!(value.kind, ExprKind::Local(0))
}

fn local(slot: usize, result_slot: usize) -> Checked<usize> {
    if slot == 0 || slot == result_slot {
        return Err(UNSUPPORTED.into());
    }
    // The slice is represented directly in the model's state. The compiler's
    // synthetic postcondition local is erased from the executable locals.
    Ok(slot - 1 - usize::from(slot > result_slot))
}

// Copyright Bret Taylor

use crate::ir::{Element, Program, Ty};

use super::block_digest::{BlockDigest, DigestMessage};
use super::readonly::deterministic_local_closure;
use super::sequence::{RangeKind, SequencePoint, SequenceSpan};
use super::{
    ByteParts, ByteWindow, Check, Checker, Comparison, Linear, Predicate, RangeEquality, State,
    Term, Value,
};

#[derive(Debug)]
pub(crate) struct ComputedBytesSpec {
    pub callee: usize,
    pub summary: Option<usize>,
    pub output: ByteWindow,
    pub input: ByteParts,
}

#[derive(Clone)]
pub(super) struct ComputedBytes {
    callee: usize,
    output: SequenceSpan,
    input: DigestMessage,
}

pub(super) fn eligible(program: &Program, callee: usize) -> bool {
    let function = &program.functions[callee];
    let bytes = Element::Unsigned(8);
    function.locals[..function.parameters]
        == [
            Ty::Slice {
                element: bytes,
                mutable: true,
            },
            Ty::Slice {
                element: bytes,
                mutable: false,
            },
        ]
        && function.result == Ty::Unit
        && function.proof.writes == [0]
        && !function.reads.contains(&0)
        && deterministic_local_closure(program, callee)
}

pub(super) fn verify_computed_declarations(program: &Program) -> Check<()> {
    for (callee, function) in program.functions.iter().enumerate() {
        if function.proof.computed_reference.is_some() && !eligible(program, callee) {
            return Err(
                "computed_bytes operation must be a closed write-only byte producer".into(),
            );
        }
    }
    Ok(())
}

pub(crate) fn validated_summary(
    program: &Program,
    reference: usize,
    proof_source: usize,
) -> Option<&super::BlockDigestSpec> {
    let summary = program.functions.get(proof_source)?;
    let (_, predicate) = summary.proof.ensures.as_ref()?;
    let Predicate::BlockDigest(spec) = predicate else {
        return None;
    };
    let width = i128::from(spec.config.bits / 8) * spec.config.seed.len() as i128;
    if spec.output.sequence.local != 0
        || spec.input.sequence.local != 1
        || spec.output.sequence.old
        || spec.input.sequence.old
        || spec.output.sequence.region_offset.is_some()
        || spec.input.sequence.region_offset.is_some()
        || !matches!(spec.output.start, Term::Constant(0))
        || !matches!(spec.input.start, Term::Constant(0))
        || !matches!(spec.output.length, Term::Length(0) | Term::Constant(_))
        || matches!(spec.output.length, Term::Constant(length) if length != width)
        || !matches!(spec.input.length, Term::Length(1))
        || !eligible(program, proof_source)
        || !eligible(program, reference)
        || !super::runtime_identity::equal(program, reference, proof_source)
    {
        return None;
    }
    Some(spec)
}

impl Checker<'_> {
    fn computed_output_matches(
        &mut self,
        state: &State,
        source: &ComputedBytes,
        destination: &SequencePoint,
        count: &Linear,
    ) -> Check<bool> {
        if !self.equal_index(state, &source.output.count, count)? {
            return Ok(false);
        }
        self.range_holds(
            state,
            &RangeEquality::bytes(
                source.output.start.clone(),
                destination.clone(),
                count.clone(),
            ),
        )
    }

    // Two accepted calls of the same reference on equal input windows,
    // equal output extents and all-zero entry bytes have equal outputs.
    // Use ordinary byte equality for the premises to avoid circular search.
    pub(super) fn computed_results_equal(
        &mut self,
        state: &State,
        query: &RangeEquality,
    ) -> Check<bool> {
        if query.kind != RangeKind::Bytes {
            return Ok(false);
        }
        for left in &state.computed_bytes {
            if !self.computed_output_matches(state, left, &query.destination, &query.count)? {
                continue;
            }
            for right in &state.computed_bytes {
                if left.callee != right.callee
                    || !self.computed_output_matches(state, right, &query.source, &query.count)?
                {
                    continue;
                }
                if self.same_digest_message(state, &left.input, &right.input)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn computed_family(&self, callee: usize) -> Option<usize> {
        self.program.functions[callee]
            .proof
            .computed_reference
            .filter(|_| eligible(self.program, callee))
    }

    pub(super) fn remember_computed_bytes(
        &mut self,
        callee: usize,
        state: &mut State,
    ) -> Check<()> {
        let Some(family) = self.computed_family(callee) else {
            return Ok(());
        };
        if state.computed_bytes.len() >= 32 {
            return Ok(());
        }
        let (Value::Sequence(output), Value::Sequence(input)) = (state.local(0)?, state.local(1)?)
        else {
            return Ok(());
        };
        let zero = Linear::constant(0);
        let Some(entry) = state.sequence_point(&output, zero.clone(), true)? else {
            return Ok(());
        };
        let Some((extent, value)) = self.byte_repeats.get(&entry.version).cloned() else {
            return Ok(());
        };
        let remainder = extent
            .sub(entry.index.clone())?
            .sub(output.length.clone())?;
        if value != zero
            || !self.cache.search_implication(&state.facts, &entry.index)?
            || !self.cache.search_implication(&state.facts, &remainder)?
        {
            return Ok(());
        }
        let Some(output_point) = state.sequence_point(&output, zero.clone(), false)? else {
            return Ok(());
        };
        let Some(input_point) = state.sequence_point(&input, zero, true)? else {
            return Ok(());
        };
        state.computed_bytes.push(ComputedBytes {
            callee: family,
            output: SequenceSpan {
                start: output_point,
                count: output.length,
            },
            input: DigestMessage::single(SequenceSpan {
                start: input_point,
                count: input.length,
            }),
        });
        Ok(())
    }

    fn computed_summary_requirement(
        &mut self,
        state: &State,
        predicate: &Predicate,
        output: &Linear,
        input: &Linear,
    ) -> Check<bool> {
        let extent = |term: &Term| match term {
            Term::Constant(value) => Some(Linear::constant(*value)),
            Term::Length(0) => Some(output.clone()),
            Term::Length(1) => Some(input.clone()),
            _ => None,
        };
        match predicate {
            Predicate::Truth(answer) => Ok(*answer),
            Predicate::And(a, b) => Ok(self
                .computed_summary_requirement(state, a, output, input)?
                && self.computed_summary_requirement(state, b, output, input)?),
            Predicate::Compare(comparison, a, b) => {
                let (Some(a), Some(b)) = (extent(a), extent(b)) else {
                    return Ok(false);
                };
                match comparison {
                    Comparison::Equal => self.equal_index(state, &a, &b),
                    Comparison::Less | Comparison::LessEqual => {
                        let difference = b.sub(a)?;
                        let bound = if *comparison == Comparison::Less {
                            difference.sub(Linear::constant(1))?
                        } else {
                            difference
                        };
                        self.cache.search_implication(&state.facts, &bound)
                    }
                    Comparison::Greater | Comparison::GreaterEqual => {
                        let difference = a.sub(b)?;
                        let bound = if *comparison == Comparison::Greater {
                            difference.sub(Linear::constant(1))?
                        } else {
                            difference
                        };
                        self.cache.search_implication(&state.facts, &bound)
                    }
                    Comparison::NotEqual => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    fn checked_computed_summary(
        &mut self,
        state: &State,
        reference: usize,
        proof_source: usize,
        output: &SequenceSpan,
        input: &DigestMessage,
    ) -> Check<bool> {
        let reference_fn = &self.program.functions[reference];
        let summary_fn = &self.program.functions[proof_source];
        let Some(spec) = validated_summary(self.program, reference, proof_source) else {
            return Ok(false);
        };
        let width = i128::from(spec.config.bits / 8) * spec.config.seed.len() as i128;
        if !self.equal_index(state, &output.count, &Linear::constant(width))? {
            return Ok(false);
        }
        for predicate in reference_fn
            .proof
            .requires
            .iter()
            .chain(&summary_fn.proof.requires)
        {
            if !self.computed_summary_requirement(state, predicate, &output.count, &input.count)? {
                return Ok(false);
            }
        }
        self.block_digest_holds(
            state,
            &BlockDigest {
                config: spec.config.clone(),
                output: output.clone(),
                input: input.clone(),
            },
        )
    }

    pub(super) fn apply_computed_bytes(
        &mut self,
        mut state: State,
        spec: &ComputedBytesSpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        if self.computed_family(spec.callee) != Some(spec.callee) {
            return Err(
                "computed_bytes operation must be a closed write-only byte producer".into(),
            );
        }
        let Some(output) = self.history_transcript_window(&mut state, &spec.output, assume, old)?
        else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        let Some(input) = self.digest_message(&mut state, &spec.input, assume, old)? else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        if assume {
            if state.computed_bytes.len() >= 32 {
                return Err("computed bytes fact budget exhausted".into());
            }
            state.computed_bytes.push(ComputedBytes {
                callee: spec.callee,
                output,
                input,
            });
            return Ok(vec![state]);
        }
        if let Some(proof_source) = spec.summary
            && self.checked_computed_summary(&state, spec.callee, proof_source, &output, &input)?
        {
            return Ok(vec![]);
        }
        for known in &state.computed_bytes {
            if known.callee != spec.callee
                || !self.equal_index(&state, &known.output.count, &output.count)?
            {
                continue;
            }
            let same_output = RangeEquality::bytes(
                known.output.start.clone(),
                output.start.clone(),
                output.count.clone(),
            );
            if self.same_digest_message(&state, &known.input, &input)?
                && self.range_holds(&state, &same_output)?
            {
                return Ok(vec![]);
            }
        }
        Ok(vec![state])
    }
}

// Copyright Bret Taylor

//! Functional summaries of closed, padded block recurrences.

use crate::ir::{Element, Ty};

use super::block_history::HistoryMessage;
use super::sequence::SequenceSpan;
use super::{ByteParts, ByteWindow, Check, Checker, Linear, RangeEquality, State};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BlockDigestOperation {
    Local(usize),
    Declaration(String),
}

impl BlockDigestOperation {
    pub(super) fn local(&self) -> Option<usize> {
        match self {
            Self::Local(id) => Some(*id),
            Self::Declaration(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BlockDigestConfig {
    pub(crate) operation: BlockDigestOperation,
    pub(crate) width: u64,
    pub(crate) bits: u8,
    pub(crate) seed: Vec<u64>,
    pub(crate) delimiter: u8,
    pub(crate) trailer: u8,
    pub(crate) scale: u64,
}

#[derive(Debug)]
pub(crate) struct BlockDigestSpec {
    pub(crate) config: BlockDigestConfig,
    pub(crate) output: ByteWindow,
    pub(crate) input: ByteWindow,
}

#[derive(Clone)]
pub(super) struct BlockDigest {
    pub(super) config: BlockDigestConfig,
    pub(super) output: SequenceSpan,
    pub(super) input: DigestMessage,
}

#[derive(Clone)]
pub(super) struct DigestMessage {
    history: HistoryMessage,
    pub(super) count: Linear,
}

impl DigestMessage {
    pub(super) fn single(window: SequenceSpan) -> Self {
        Self {
            history: HistoryMessage::single(window.start),
            count: window.count,
        }
    }
}

impl Checker<'_> {
    pub(super) fn digest_message(
        &mut self,
        state: &mut State,
        parts: &ByteParts,
        assume: bool,
        old: bool,
    ) -> Check<Option<DigestMessage>> {
        let Some(first) = self.history_transcript_window(state, &parts.first, assume, old)? else {
            return Ok(None);
        };
        let Some(last) = &parts.last else {
            return Ok(Some(DigestMessage::single(first)));
        };
        let Some(last) = self.history_transcript_window(state, last, assume, old)? else {
            return Ok(None);
        };
        Ok(Some(DigestMessage {
            count: first.count.clone().add(last.count)?,
            history: HistoryMessage {
                start: first.start,
                suffix: Some((first.count, last.start)),
            },
        }))
    }

    pub(super) fn same_digest_message(
        &mut self,
        state: &State,
        left: &DigestMessage,
        right: &DigestMessage,
    ) -> Check<bool> {
        let zero = Linear::constant(0);
        Ok(self.equal_index(state, &left.count, &right.count)?
            && self.history_windows_equal(
                state,
                (&left.history, &zero),
                (&right.history, &zero),
                left.count.clone(),
            )?)
    }

    pub(super) fn apply_block_digest(
        &mut self,
        mut state: State,
        spec: &BlockDigestSpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let callee = spec
            .config
            .operation
            .local()
            .ok_or("unresolved block digest declaration")?;
        let operation = &self.program.functions[callee];
        if operation.locals[..operation.parameters] != expected_block_signature(spec.config.bits)
            || operation.result != Ty::Unit
            || operation.proof.writes != [0]
            || !super::readonly::deterministic_local_closure(self.program, callee)
        {
            return Err("block_digest requires a deterministic local operation".into());
        }
        let Some(output) = self.history_transcript_window(&mut state, &spec.output, assume, old)?
        else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        let Some(input) = self.history_transcript_window(&mut state, &spec.input, assume, old)?
        else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        let wanted = BlockDigest {
            config: spec.config.clone(),
            output,
            input: DigestMessage::single(input),
        };
        let expected_length =
            Linear::constant(i128::from(wanted.config.bits / 8) * wanted.config.seed.len() as i128);
        let max_trailer = (1_i128 << (wanted.config.trailer * 8)) - 1;
        let trailer_range = Linear::constant(max_trailer).sub(
            wanted
                .input
                .count
                .clone()
                .scale(i128::from(wanted.config.scale))?,
        )?;
        if assume {
            for bound in [
                wanted.output.count.clone().sub(expected_length.clone())?,
                expected_length.sub(wanted.output.count.clone())?,
                trailer_range,
            ] {
                let Some(next) = state.add_fact(bound) else {
                    return Ok(vec![]);
                };
                state = next;
            }
            if state.block_digests.len() >= 32 {
                return Err("block digest fact budget exhausted".into());
            }
            state.block_digests.push(wanted);
            return Ok(vec![state]);
        }
        Ok(
            if self
                .cache
                .search_implication(&state.facts, &trailer_range)?
                && self.equal_index(&state, &wanted.output.count, &expected_length)?
                && self.block_digest_holds(&state, &wanted)?
            {
                vec![]
            } else {
                vec![state]
            },
        )
    }

    fn compatible_digest_configs(&self, a: &BlockDigestConfig, b: &BlockDigestConfig) -> bool {
        let (Some(left), Some(right)) = (a.operation.local(), b.operation.local()) else {
            return false;
        };
        a.width == b.width
            && a.bits == b.bits
            && a.seed == b.seed
            && a.trailer == b.trailer
            && a.delimiter == b.delimiter
            && a.scale == b.scale
            && (left == right || super::runtime_identity::equal(self.program, left, right))
    }

    pub(super) fn block_digest_holds(
        &mut self,
        state: &State,
        wanted: &BlockDigest,
    ) -> Check<bool> {
        for known in &state.block_digests {
            if self.compatible_digest_configs(&known.config, &wanted.config)
                && self.same_digest_message(state, &known.input, &wanted.input)?
                && self.same_digest_window(state, &known.output, &wanted.output)?
            {
                return Ok(true);
            }
        }
        self.block_digest_has_history(state, wanted)
    }

    pub(super) fn same_digest_window(
        &mut self,
        state: &State,
        left: &SequenceSpan,
        right: &SequenceSpan,
    ) -> Check<bool> {
        Ok(self.equal_index(state, &left.count, &right.count)?
            && self.frame_range_holds(
                state,
                RangeEquality::bytes(left.start.clone(), right.start.clone(), left.count.clone()),
            )?)
    }
}

pub(super) fn expected_block_signature(bits: u8) -> [Ty; 2] {
    [
        Ty::Slice {
            element: Element::Unsigned(bits),
            mutable: true,
        },
        Ty::Slice {
            element: Element::Unsigned(8),
            mutable: false,
        },
    ]
}

// Copyright Bret Taylor

//! Ordered applications of a local mutable function to immutable block windows.

use std::collections::VecDeque;

use crate::ir::{Element, Ty};

use super::fold::{FoldAlphabet, FoldEvidence};
use super::sequence::{EAGER_LITERAL_READS, RangeKind, SequencePoint, SequenceSpan};
use super::{ByteParts, ByteWindow, Check, Checker, Linear, RangeEquality, Sequence, State, Term};

#[derive(Debug)]
pub(crate) struct BlockHistorySpec {
    pub callee: usize,
    pub output: usize,
    pub output_inline: Option<(usize, usize)>,
    pub seed: HistorySeed,
    pub transcript: HistoryTranscript,
    pub element: Element,
    pub count: Term,
    pub width: i128,
    pub packing: Option<i128>,
}

#[derive(Debug)]
pub(crate) enum HistorySeed {
    Local(usize),
    Literal(Vec<u64>),
}

#[derive(Debug)]
pub(crate) enum HistoryTranscript {
    Whole(usize),
    Windows(Box<ByteParts>),
    Padded(Box<HistoryPaddingSpec>),
}

#[derive(Debug)]
pub(crate) struct HistoryPaddingSpec {
    pub message: ByteWindow,
    pub padded_length: Term,
    pub delimiter: u8,
    pub trailer_bytes: u8,
    pub value: Term,
}

#[derive(Clone)]
struct HistoryPadding {
    length: Linear,
    extent: Linear,
    delimiter: u8,
    trailer_bytes: u8,
    value: Linear,
}

#[derive(Clone)]
pub(super) struct BlockHistory {
    callee: usize,
    element: Element,
    output: SequenceSpan,
    seed: SequenceSpan,
    transcript: HistoryMessage,
    padding: Option<HistoryPadding>,
    width: i128,
    count: Linear,
    packed: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct HistoryMessage {
    pub(super) start: SequencePoint,
    pub(super) suffix: Option<(Linear, SequencePoint)>,
}

impl HistoryMessage {
    pub(super) fn single(start: SequencePoint) -> Self {
        Self {
            start,
            suffix: None,
        }
    }
}

impl Checker<'_> {
    pub(super) fn capture_byte_windows(
        &mut self,
        state: &mut State,
        parts: &ByteParts,
    ) -> Check<Sequence> {
        let first = self
            .history_transcript_window(state, &parts.first, false, false)?
            .ok_or("first captured byte window exceeds its source")?;
        if parts.last.is_none()
            && let Some(slot) = parts.first.sequence.capture
            && let Some(capture) = state.capture(slot)
            && self.equal_index(state, &first.start.index, &Linear::constant(0))?
            && self.equal_index(state, &first.count, &capture.length)?
        {
            return Ok(capture.clone());
        }
        let last = parts
            .last
            .as_ref()
            .map(|window| -> Check<SequenceSpan> {
                self.history_transcript_window(state, window, false, false)?
                    .ok_or_else(|| "second captured byte window exceeds its source".into())
            })
            .transpose()?;
        let length = if let Some(last) = &last {
            first.count.clone().add(last.count.clone())?
        } else {
            first.count.clone()
        };
        let view = self.fresh_sequence(length).sequence_view()?;
        let start = state
            .sequence_point(&view, Linear::constant(0), false)?
            .ok_or("byte capture lost its content identity")?;
        if let Some(last) = last {
            state.add_range(RangeEquality::captured(
                start.advance(&first.count)?,
                last.start,
                last.count,
            ))?;
        }
        state.add_range(RangeEquality::captured(start, first.start, first.count))?;
        Ok(view)
    }

    pub(super) fn apply_block_history(
        &mut self,
        mut state: State,
        spec: &BlockHistorySpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let callee = &self.program.functions[spec.callee];
        let expected = [
            Ty::Slice {
                element: spec.element,
                mutable: true,
            },
            Ty::Slice {
                element: Element::Unsigned(8),
                mutable: false,
            },
        ];
        if callee.representation_scope != self.function.representation_scope
            || callee.locals[..callee.parameters] != expected
            || callee.result != Ty::Unit
            || callee.proof.writes != [0]
            || !*self.readonly_callees.entry(spec.callee).or_insert_with(|| {
                super::readonly::deterministic_local_closure(self.program, spec.callee)
            })
        {
            return Err(
                "block_history requires an admitted deterministic mutable block operation".into(),
            );
        }
        let count = self.proof_term(&mut state, &spec.count, old)?;
        let seed = match &spec.seed {
            HistorySeed::Local(local) => state.local_at(*local, old)?.sequence_view()?,
            HistorySeed::Literal(values) => self.fixed_history_seed(spec.element, values)?,
        };
        let Some((message, transcript_extent, padding)) =
            self.history_transcript(&mut state, &spec.transcript, assume, old)?
        else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        let output = if let Some((offset, len)) = spec.output_inline {
            state.inline_bytes_view(spec.output, offset, len, old)?
        } else {
            state.local_at(spec.output, old)?.sequence_view()?
        };
        let packed = spec.packing.is_some();
        let offset = Linear::constant(spec.packing.unwrap_or_default());
        let output_count = if packed {
            seed.length
                .clone()
                .scale(i128::from(spec.element.ty().integer_bits().unwrap() / 8))?
        } else {
            seed.length.clone()
        };
        let byte_count = count.clone().scale(spec.width)?;
        let remaining = transcript_extent.sub(byte_count)?;
        let mut bounds = vec![
            count.clone(),
            remaining.clone(),
            output
                .length
                .clone()
                .sub(offset.clone())?
                .sub(output_count.clone())?,
        ];
        if let Some(padding) = &padding {
            bounds.push(remaining.scale(-1)?);
            bounds.push(
                padding
                    .extent
                    .clone()
                    .sub(padding.length.clone())?
                    .sub(Linear::constant(i128::from(padding.trailer_bytes) + 1))?,
            );
            bounds.push(padding.value.clone());
            bounds.push(
                Linear::constant((1_i128 << (8 * padding.trailer_bytes)) - 1)
                    .sub(padding.value.clone())?,
            );
        }
        for bound in bounds {
            if assume {
                let Some(next) = state.add_fact(bound) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.search_implication(&state.facts, &bound)? {
                return Ok(vec![state]);
            }
        }
        let history = BlockHistory {
            callee: spec.callee,
            element: spec.element,
            output: SequenceSpan {
                start: state
                    .sequence_point(&output, offset, old)?
                    .ok_or("history requires tracked output")?,
                count: output_count,
            },
            seed: SequenceSpan {
                start: state
                    .sequence_point(&seed, Linear::constant(0), old)?
                    .ok_or("history requires tracked seed")?,
                count: seed.length,
            },
            transcript: message,
            padding,
            width: spec.width,
            count,
            packed,
        };
        if assume {
            if state.block_histories.len() >= 64 {
                return Err("block history fact budget exhausted".into());
            }
            state.block_histories.push(history);
            return Ok(vec![state]);
        }
        Ok(if self.block_history_holds(&state, &history, true)? {
            vec![]
        } else {
            vec![state]
        })
    }

    fn fixed_history_seed(&mut self, element: Element, values: &[u64]) -> Check<Sequence> {
        let width = element
            .ty()
            .integer_bits()
            .ok_or("invalid literal history seed width")?;
        let key = (width, values.to_vec());
        if let Some(seed) = self.fixed_history_seeds.get(&key) {
            return Ok(seed.clone());
        }
        let seed = self
            .fresh_sequence(Linear::constant(values.len() as i128))
            .sequence_view()?;
        let version = seed
            .stable
            .as_ref()
            .ok_or("literal seed has no content version")?
            .0;
        self.sequence_reads.insert(
            version,
            values
                .iter()
                .enumerate()
                .map(|(index, value)| {
                    (
                        (Linear::constant(index as i128), width, false),
                        Linear::constant(i128::from(*value)),
                    )
                })
                .collect(),
        );
        self.fixed_history_seeds.insert(key, seed.clone());
        Ok(seed)
    }

    fn history_transcript(
        &mut self,
        state: &mut State,
        transcript: &HistoryTranscript,
        assume: bool,
        old: bool,
    ) -> Check<Option<(HistoryMessage, Linear, Option<HistoryPadding>)>> {
        match transcript {
            HistoryTranscript::Whole(local) => {
                let view = state.local_at(*local, old)?.sequence_view()?;
                let start = state
                    .sequence_point(&view, Linear::constant(0), old)?
                    .ok_or("history requires tracked transcript")?;
                Ok(Some((HistoryMessage::single(start), view.length, None)))
            }
            HistoryTranscript::Windows(parts) => {
                let Some(first) =
                    self.history_transcript_window(state, &parts.first, assume, old)?
                else {
                    return Ok(None);
                };
                let Some(last) = &parts.last else {
                    return Ok(Some((
                        HistoryMessage::single(first.start),
                        first.count,
                        None,
                    )));
                };
                let Some(last) = self.history_transcript_window(state, last, assume, old)? else {
                    return Ok(None);
                };
                let length = first.count.clone().add(last.count)?;
                let message = HistoryMessage {
                    start: first.start,
                    suffix: Some((first.count, last.start)),
                };
                Ok(Some((message, length, None)))
            }
            HistoryTranscript::Padded(padding) => {
                let Some(message) =
                    self.history_transcript_window(state, &padding.message, assume, old)?
                else {
                    return Ok(None);
                };
                let extent = self.proof_term(state, &padding.padded_length, old)?;
                let value = self.proof_term(state, &padding.value, old)?;
                let padding = HistoryPadding {
                    length: message.count,
                    extent: extent.clone(),
                    delimiter: padding.delimiter,
                    trailer_bytes: padding.trailer_bytes,
                    value,
                };
                Ok(Some((
                    HistoryMessage::single(message.start),
                    extent,
                    Some(padding),
                )))
            }
        }
    }

    pub(super) fn history_transcript_window(
        &mut self,
        state: &mut State,
        window: &ByteWindow,
        assume: bool,
        old: bool,
    ) -> Check<Option<SequenceSpan>> {
        let mut proof_sequence = window.sequence;
        proof_sequence.old |= old;
        let sequence = self.byte_sequence_view(state, proof_sequence)?;
        let start = self.proof_term(state, &window.start, old)?;
        let count = self.proof_term(state, &window.length, old)?;
        let remaining = sequence
            .length
            .clone()
            .sub(start.clone())?
            .sub(count.clone())?;
        for bound in [start.clone(), count.clone(), remaining] {
            if assume {
                let Some(next) = state.clone().add_fact(bound) else {
                    return Ok(None);
                };
                *state = next;
            } else if !self.cache.search_implication(&state.facts, &bound)? {
                return Ok(None);
            }
        }
        let start = state
            .sequence_point(&sequence, start, proof_sequence.old)?
            .ok_or("history requires a tracked byte window")?;
        Ok(Some(SequenceSpan { start, count }))
    }

    fn same_history_inputs(
        &mut self,
        state: &State,
        a: &BlockHistory,
        b: &BlockHistory,
    ) -> Check<bool> {
        if a.callee != b.callee
            && (a.padding.is_none()
                || b.padding.is_none()
                || !super::runtime_identity::equal(self.program, a.callee, b.callee))
            || a.width != b.width
            || a.element != b.element
            || a.seed.start != b.seed.start
        {
            return Ok(false);
        }
        if !self.equal_index(state, &a.seed.count, &b.seed.count)?
            || !self.equal_index(state, &a.count, &b.count)?
        {
            return Ok(false);
        }
        match (&a.padding, &b.padding) {
            (None, Some(padding)) => return self.history_matches_padding(state, a, b, padding),
            (Some(padding), None) => return self.history_matches_padding(state, b, a, padding),
            (Some(first), Some(second)) => {
                if first.delimiter != second.delimiter
                    || first.trailer_bytes != second.trailer_bytes
                    || !self.equal_index(state, &first.extent, &second.extent)?
                    || !self.equal_index(state, &first.length, &second.length)?
                    || !self.equal_index(state, &first.value, &second.value)?
                {
                    return Ok(false);
                }
                return self.frame_range_holds(
                    state,
                    RangeEquality::bytes(
                        a.transcript.start.clone(),
                        b.transcript.start.clone(),
                        first.length.clone(),
                    ),
                );
            }
            (None, None) => {}
        }
        let zero = Linear::constant(0);
        self.history_windows_equal(
            state,
            (&a.transcript, &zero),
            (&b.transcript, &zero),
            a.count.clone().scale(a.width)?,
        )
    }

    fn history_matches_padding(
        &mut self,
        state: &State,
        physical: &BlockHistory,
        logical: &BlockHistory,
        pad: &HistoryPadding,
    ) -> Check<bool> {
        let Some((cut, suffix)) = &physical.transcript.suffix else {
            return Ok(false);
        };
        let tail = pad.length.clone().sub(cut.clone())?;
        let after_delimiter = tail.clone().add(Linear::constant(1))?;
        let trailer = pad
            .extent
            .clone()
            .sub(cut.clone())?
            .sub(Linear::constant(i128::from(pad.trailer_bytes)))?;
        let zeros = trailer.clone().sub(after_delimiter.clone())?;
        if !self.history_order(state, &tail)?
            || !self.history_order(state, &zeros)?
            || !self.frame_range_holds(
                state,
                RangeEquality::bytes(
                    physical.transcript.start.clone(),
                    logical.transcript.start.clone(),
                    cut.clone(),
                ),
            )?
            || !self.frame_range_holds(
                state,
                RangeEquality::bytes(
                    suffix.clone(),
                    logical.transcript.start.advance(cut)?,
                    tail.clone(),
                ),
            )?
        {
            return Ok(false);
        }
        let mut observed = state.clone();
        let byte =
            self.read_versioned_point(&mut observed, suffix.advance(&tail)?, Ty::Unsigned(8))?;
        if !self.equal_index(
            &observed,
            &byte,
            &Linear::constant(i128::from(pad.delimiter)),
        )? || !self.byte_span_equals(state, suffix.advance(&after_delimiter)?, zeros, 0)?
        {
            return Ok(false);
        }
        self.fold_holds(
            state,
            &FoldEvidence {
                point: suffix.advance(&trailer)?,
                count: Linear::constant(i128::from(pad.trailer_bytes)),
                initial: Linear::constant(0),
                radix: 256,
                alphabet: FoldAlphabet::Consecutive(0),
                expected: pad.value.clone(),
            },
        )
    }

    fn history_order(&mut self, state: &State, distance: &Linear) -> Check<bool> {
        self.cache
            .search_implication(&state.facts, distance)
            .or_else(|error| {
                if error.is_budget() {
                    // An optional ordering guess may be expensive or false.
                    // Test the other cut direction using its own certificate.
                    Ok(false)
                } else {
                    Err(error)
                }
            })
    }

    // Resolve only the pieces used by this block or history prefix. The
    // transcript carries immutable content versions, not runtime backing.
    fn history_window(
        &mut self,
        state: &State,
        message: &HistoryMessage,
        offset: &Linear,
        count: Linear,
    ) -> Check<Option<VecDeque<SequenceSpan>>> {
        let mut result = VecDeque::new();
        let Some((cut, next)) = &message.suffix else {
            result.push_back(SequenceSpan {
                start: message.start.advance(offset)?,
                count,
            });
            return Ok(Some(result));
        };
        let end = offset.clone().add(count.clone())?;
        if self.history_order(state, &cut.clone().sub(end.clone())?)? {
            result.push_back(SequenceSpan {
                start: message.start.advance(offset)?,
                count,
            });
        } else if self.history_order(state, &offset.clone().sub(cut.clone())?)? {
            result.push_back(SequenceSpan {
                start: next.advance(&offset.clone().sub(cut.clone())?)?,
                count,
            });
        } else {
            let left = cut.clone().sub(offset.clone())?;
            let right = end.sub(cut.clone())?;
            if !self.history_order(state, &left)? || !self.history_order(state, &right)? {
                return Ok(None);
            }
            result.push_back(SequenceSpan {
                start: message.start.advance(offset)?,
                count: left,
            });
            result.push_back(SequenceSpan {
                start: next.clone(),
                count: right,
            });
        }
        Ok(Some(result))
    }

    pub(super) fn history_windows_equal(
        &mut self,
        state: &State,
        left: (&HistoryMessage, &Linear),
        right: (&HistoryMessage, &Linear),
        count: Linear,
    ) -> Check<bool> {
        if left.0 == right.0 && self.equal_index(state, left.1, right.1)? {
            return Ok(true);
        }
        if left.0.suffix.is_none() && right.0.suffix.is_none() {
            return self.frame_range_holds(
                state,
                RangeEquality::bytes(
                    left.0.start.advance(left.1)?,
                    right.0.start.advance(right.1)?,
                    count,
                ),
            );
        }
        let (Some(mut left), Some(mut right)) = (
            self.history_window(state, left.0, left.1, count.clone())?,
            self.history_window(state, right.0, right.1, count)?,
        ) else {
            return Ok(false);
        };
        while !left.is_empty() && !right.is_empty() {
            let x = left.pop_front().unwrap();
            let y = right.pop_front().unwrap();
            let delta = y.count.clone().sub(x.count.clone())?;
            let left_first = self.history_order(state, &delta)?;
            let prefix = if left_first {
                x.count.clone()
            } else {
                y.count.clone()
            };
            let suffix = if left_first { delta } else { delta.scale(-1)? };
            if !self.history_order(state, &suffix)?
                || !self.frame_range_holds(
                    state,
                    RangeEquality::bytes(x.start.clone(), y.start.clone(), prefix.clone()),
                )?
            {
                return Ok(false);
            }
            if !self.equal_index(state, &suffix, &Linear::constant(0))? {
                let start = if left_first { y.start } else { x.start }.advance(&prefix)?;
                let remaining = if left_first { &mut right } else { &mut left };
                remaining.push_front(SequenceSpan {
                    start,
                    count: suffix,
                });
            }
        }
        // The windows have equal requested length. Only empty final pieces
        // can remain once either sequence has been consumed.
        for part in left.into_iter().chain(right) {
            if !self.equal_index(state, &part.count, &Linear::constant(0))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn block_seed_cells_equal(&mut self, state: &State, history: &BlockHistory) -> Check<bool> {
        // A short typed seed can be initialized using individual stores.
        // Inspect both exact versions within the shared literal read budget.
        let mut cells = None;
        for count in 1..=(EAGER_LITERAL_READS / 2) as i128 {
            if self.equal_index(state, &history.seed.count, &Linear::constant(count))? {
                cells = Some(count);
                break;
            }
        }
        let Some(cells) = cells else { return Ok(false) };
        let mut observed = state.clone();
        for index in 0..cells {
            let at = Linear::constant(index);
            let ty = history.element.ty();
            let output =
                self.read_versioned_point(&mut observed, history.output.start.advance(&at)?, ty)?;
            let seed =
                self.read_versioned_point(&mut observed, history.seed.start.advance(&at)?, ty)?;
            if !self.equal_index(&observed, &output, &seed)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn block_history_holds(
        &mut self,
        state: &State,
        history: &BlockHistory,
        step: bool,
    ) -> Check<bool> {
        for known in &state.block_histories {
            if !self.same_history_inputs(state, known, history)? {
                continue;
            }
            let matches = match (history.packed, known.packed) {
                (true, true) => self.frame_range_holds(
                    state,
                    RangeEquality::bytes(
                        history.output.start.clone(),
                        known.output.start.clone(),
                        history.output.count.clone(),
                    ),
                )?,
                (false, false) => self.pair_frame_holds(
                    state,
                    history.output.start.clone(),
                    known.output.start.clone(),
                    history.output.count.clone(),
                    history.element,
                )?,
                (false, true) => self.packed_history_link(
                    state,
                    &history.output,
                    &known.output,
                    history.element,
                )?,
                (true, false) => self.packed_history_link(
                    state,
                    &known.output,
                    &history.output,
                    history.element,
                )?,
            };
            if matches {
                return Ok(true);
            }
        }
        if self.equal_index(state, &history.count, &Linear::constant(0))? {
            if history.packed {
                return self.packed_history_link(
                    state,
                    &history.seed,
                    &history.output,
                    history.element,
                );
            }
            if self.pair_frame_holds(
                state,
                history.output.start.clone(),
                history.seed.start.clone(),
                history.seed.count.clone(),
                history.element,
            )? {
                return Ok(true);
            }
            return self.block_seed_cells_equal(state, history);
        }
        if !step || history.packed || history.padding.is_some() {
            return Ok(false);
        }
        let Some(call) = self
            .mutable_sequence_calls
            .get(&history.output.start.version)
            .cloned()
        else {
            return Ok(false);
        };
        let last = history.count.clone().sub(Linear::constant(1))?;
        if call.callee != history.callee
            || call.element != history.element
            || !self.equal_index(state, &call.output.index, &history.output.start.index)?
            || !self.equal_index(state, &call.entry.count, &history.output.count)?
            || !self.equal_index(state, &call.input.count, &Linear::constant(history.width))?
            || !self.cache.search_implication(&state.facts, &last)?
        {
            return Ok(false);
        }
        let previous_bytes = last.clone().scale(history.width)?;
        if !self.history_windows_equal(
            state,
            (
                &HistoryMessage::single(call.input.start),
                &Linear::constant(0),
            ),
            (&history.transcript, &previous_bytes),
            call.input.count,
        )? {
            return Ok(false);
        }
        let mut previous = history.clone();
        previous.output = call.entry;
        previous.count = last;
        self.block_history_holds(state, &previous, false)
    }

    pub(super) fn block_digest_has_history(
        &mut self,
        state: &State,
        wanted: &super::BlockDigest,
    ) -> Check<bool> {
        let config = &wanted.config;
        let callee = config
            .operation
            .local()
            .ok_or("unresolved block digest declaration")?;
        let message_length = wanted.input.count.clone();
        let minimum = message_length
            .clone()
            .add(Linear::constant(i128::from(config.trailer) + 1))?;
        let maximum = minimum
            .clone()
            .add(Linear::constant(i128::from(config.width) - 1))?;
        let value = message_length.clone().scale(i128::from(config.scale))?;
        for known in &state.block_histories {
            let Some(pad) = &known.padding else { continue };
            if !known.packed
                || known.element != Element::Unsigned(config.bits)
                || known.width != i128::from(config.width)
                || pad.delimiter != config.delimiter
                || pad.trailer_bytes != config.trailer
                || known.callee != callee
                    && !super::runtime_identity::equal(self.program, known.callee, callee)
                || !self.equal_index(state, &pad.value, &value)?
                || !self.history_order(state, &pad.extent.clone().sub(minimum.clone())?)?
                || !self.history_order(state, &maximum.clone().sub(pad.extent.clone())?)?
                || !self.same_digest_message(
                    state,
                    &super::block_digest::DigestMessage::single(SequenceSpan {
                        start: known.transcript.start.clone(),
                        count: pad.length.clone(),
                    }),
                    &wanted.input,
                )?
                || !self.same_digest_window(state, &known.output, &wanted.output)?
                || !self.equal_index(
                    state,
                    &known.seed.count,
                    &Linear::constant(config.seed.len() as i128),
                )?
            {
                continue;
            }
            let mut observed = state.clone();
            let mut matches = true;
            for (index, expected) in config.seed.iter().enumerate() {
                let at = known.seed.start.advance(&Linear::constant(index as i128))?;
                let actual = self.read_versioned_point(&mut observed, at, known.element.ty())?;
                if !self.equal_index(
                    &observed,
                    &actual,
                    &Linear::constant(i128::from(*expected)),
                )? {
                    matches = false;
                    break;
                }
            }
            if matches {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn block_histories_equal(
        &mut self,
        state: &State,
        query: &RangeEquality,
    ) -> Check<bool> {
        for a in &state.block_histories {
            if a.output.start != query.destination {
                continue;
            }
            let kind = if a.packed {
                RangeKind::Bytes
            } else {
                RangeKind::PreservedElements(a.element)
            };
            if kind != query.kind {
                continue;
            }
            for b in &state.block_histories {
                if b.output.start == query.source
                    && a.packed == b.packed
                    && self.same_history_inputs(state, a, b)?
                    && self.cache.search_implication(
                        &state.facts,
                        &a.output.count.clone().sub(query.count.clone())?,
                    )?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

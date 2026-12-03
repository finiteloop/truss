// Copyright Bret Taylor

//! Replay exact congruence between observations of one checked byte producer.

use crate::{
    ir::{self, Element, Stmt, Ty},
    proof::{ByteParts, ByteWindow, Predicate, ProofSequence, Term},
};

fn scalar_same(first: &Term, second: &Term) -> bool {
    match (first, second) {
        (Term::Constant(a), Term::Constant(b)) => a == b,
        (Term::Local(a), Term::Local(b)) | (Term::Length(a), Term::Length(b)) => a == b,
        (Term::Add(a, b), Term::Add(c, d))
        | (Term::Subtract(a, b), Term::Subtract(c, d))
        | (Term::Multiply(a, b), Term::Multiply(c, d)) => scalar_same(a, c) && scalar_same(b, d),
        _ => false,
    }
}

fn byte_argument(function: &ir::Function, sequence: &ProofSequence) -> bool {
    sequence.capture.is_none()
        && sequence.region_offset.is_none()
        && sequence.inline_bytes.is_none()
        && !sequence.file_image
        && !sequence.storage
        && !sequence.old
        && sequence.local < function.parameters
        && function.locals[sequence.local]
            == (Ty::Slice {
                element: Element::Unsigned(8),
                mutable: false,
            })
}

fn span_equals(window: &ByteWindow, sequence: &ProofSequence, start: &Term, count: &Term) -> bool {
    window.sequence.local == sequence.local
        && scalar_same(&window.start, start)
        && scalar_same(&window.length, count)
}

fn same_inputs(function: &ir::Function, first: &ByteParts, second: &ByteParts) -> bool {
    let same_window = |a: &ByteWindow, b: &ByteWindow| {
        byte_argument(function, &a.sequence)
            && byte_argument(function, &b.sequence)
            && span_equals(a, &b.sequence, &b.start, &b.length)
    };
    same_window(&first.first, &second.first)
        && match (&first.last, &second.last) {
            (None, None) => true,
            (Some(a), Some(b)) => same_window(a, b),
            _ => false,
        }
}

fn same_outputs(
    function: &ir::Function,
    first: &ByteWindow,
    second: &ByteWindow,
    goal: &Predicate,
) -> bool {
    let Predicate::SameBytes {
        destination,
        at,
        source,
        offset,
        count,
    } = goal
    else {
        return false;
    };
    byte_argument(function, destination)
        && byte_argument(function, source)
        && (span_equals(first, destination, at, count)
            && span_equals(second, source, offset, count)
            || span_equals(first, source, offset, count)
                && span_equals(second, destination, at, count))
}

pub(super) fn agrees(function: &ir::Function) -> bool {
    let [
        Predicate::ComputedBytes(first),
        Predicate::ComputedBytes(second),
    ] = function.proof.requires.as_slice()
    else {
        return false;
    };
    let [Stmt::Assert(asserted)] = function.body.statements.as_slice() else {
        return false;
    };
    let Some((_, goal)) = &function.proof.ensures else {
        return false;
    };
    function.body.tail.is_none()
        && function.proof.lemma_rank.is_none()
        && first.callee == second.callee
        && byte_argument(function, &first.output.sequence)
        && byte_argument(function, &second.output.sequence)
        && same_inputs(function, &first.input, &second.input)
        && same_outputs(function, &first.output, &second.output, asserted)
        && same_outputs(function, &first.output, &second.output, goal)
}

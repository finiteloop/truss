// Copyright Bret Taylor

//! Discharge affine proof obligations over the typed executable core. Runtime
//! values without a model are treated as arbitrary values of their core type.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use truss::digest::{Digest, sha256};

use crate::{
    diagnostic::{Code, Diagnostic, LoopLocations, LoopSite, SourceSpan},
    ir::{
        AllocationError, ArithmeticError, Binary, Block, Callee, ChannelOperation,
        CheckedOperation, Element, Expr, ExprKind, Function, Program, Stmt, Ty, borrows,
    },
    linear::Linear,
    proof_cache::Cache,
};

#[path = "proof_readonly.rs"]
mod readonly;
pub(crate) use readonly::deterministic_byte_layout;
pub(crate) use readonly::verify_deterministic_byte_operation;
#[path = "proof_sequence.rs"]
mod sequence;
use readonly::{MutableSequenceCall, ReadonlyCall};
use sequence::{RangeEquality, SequencePoint, SequenceSpan, SequenceVersions};
#[path = "proof_stored_element.rs"]
mod stored_element;
use stored_element::{ElementValueEquality, StoredElement};
#[path = "proof_map.rs"]
mod mapped;
pub(crate) use mapped::MapSpec;
use mapped::{MapOperation, ScalarCall};

#[path = "proof_row_prefix.rs"]
mod row_prefix;
use row_prefix::RowPrefixEvidence;
pub(crate) use row_prefix::{RowFieldSpec, RowPrefixSpec, RowRelationSpec, RowWindowSpec};
#[path = "proof_prefix.rs"]
mod prefix;
use prefix::PrefixEvidence;
#[path = "proof_quantified.rs"]
mod quantified;
#[path = "proof_quantified_scope.rs"]
mod quantified_scope;
use quantified::QuantifiedFact;
pub(crate) use quantified::ranked::{
    RankedDefinition, RankedExpression, historical_fingerprint_model,
};
use quantified::ranked::{RankedScope, RankedSymbol};
pub(crate) use quantified::{
    LemmaReference, QuantifiedAction, QuantifiedArgument, QuantifiedBody, QuantifiedClaim,
    QuantifiedPlace, QuantifiedSequence, QuantifiedTerm, congruent_formula,
};
pub(crate) use quantified_scope::{QuantifiedScope, ResolvedSequence};
#[path = "proof_chain_index.rs"]
mod chain_index;
#[path = "proof_probe_index.rs"]
mod probe_index;
use chain_index::ChainFact;
pub(crate) use chain_index::{ChainClaim, ChainLayout, ChainSpec};
pub(crate) use probe_index::{
    ProbeIndexSpec, ProbeOperand, ProbePlacement, ProbeQueryKind, ProbeRejection, ProbeVacancy,
    UniqueKeysProof,
};
#[path = "proof_fold.rs"]
mod fold;
use fold::FoldEvidence;
#[path = "proof_fold_pair.rs"]
mod fold_pair;
#[path = "proof_fold_prefix.rs"]
mod fold_prefix;
pub use fold::{FoldAlphabet, FoldSpec};
pub use fold_pair::FoldPairSpec;
#[path = "proof_block_digest.rs"]
mod block_digest;
#[path = "proof_block_history.rs"]
mod block_history;
pub(crate) use block_history::HistorySeed;
#[path = "proof_runtime_identity.rs"]
mod runtime_identity;
use block_digest::BlockDigest;
pub(crate) use block_digest::{BlockDigestConfig, BlockDigestOperation, BlockDigestSpec};
#[path = "proof_computed_bytes.rs"]
mod computed_bytes;
use block_history::BlockHistory;
pub(crate) use block_history::{BlockHistorySpec, HistoryPaddingSpec, HistoryTranscript};

pub(crate) fn deterministic_block_operation(program: &crate::ir::Program, id: usize) -> bool {
    readonly::deterministic_local_closure(program, id)
}
use computed_bytes::ComputedBytes;
pub(crate) use computed_bytes::{
    ComputedBytesSpec, validated_summary as validated_computed_summary,
};
pub(crate) use runtime_identity::equal as proof_runtime_equal;
#[path = "proof_byte_pattern.rs"]
mod byte_pattern;
#[path = "proof_escaped_prefix.rs"]
mod escaped_prefix;
use byte_pattern::BytePatternFact;
pub(crate) use byte_pattern::{BytePatternSpec, BytePatternWitness};
use escaped_prefix::EscapedPrefixFact;
pub(crate) use escaped_prefix::EscapedPrefixSpec;
use fold_prefix::FoldPrefixEvidence;
pub(crate) use fold_prefix::FoldPrefixSpec;
#[path = "proof_lex_rank.rs"]
mod lex_rank;
#[path = "proof_radix_fits.rs"]
mod radix_fits;
use lex_rank::LexRankValue;
pub(crate) use lex_rank::{LexRankSpec, LexWitnessSpec, exact_lex_bool};
pub(crate) use prefix::{PrefixMaskSpec, PrefixProjection, PrefixRhs, PrefixSpec};
use radix_fits::RadixFitEvidence;
pub use radix_fits::RadixFitSpec;
pub(crate) use radix_fits::concrete_cutoff as radix_cutoff;

#[path = "proof_pairs.rs"]
mod pairs;
use pairs::PairChange;
pub(crate) use pairs::{PairSpec, PairSumSpec};

type Check<T> = Result<T, Diagnostic>;
const MAX_STEPS: usize = 32_768;
const MAX_COMPOSITIONAL_STEPS: usize = 262_144;
const MAX_PATHS: usize = 128;

#[derive(Debug, Clone)]
pub enum Term {
    Constant(i128),
    CallCount,
    CallReturnSum,
    CallCaptureSum,
    Local(usize),
    Length(usize),
    CaptureLength(usize),
    CaptureQuotient {
        slot: usize,
        divisor: u64,
    },
    FileExtent(usize),
    StorageCapacity(usize),
    Index {
        local: usize,
        index: Box<Term>,
        ty: Ty,
    },
    StorageIndex {
        local: usize,
        storage_offset: usize,
        index: Box<Term>,
        element: Element,
    },
    RecordIndex {
        local: usize,
        storage_offset: Option<usize>,
        index: Box<Term>,
        record: Ty,
        offset: usize,
        ty: Ty,
    },
    LexRank {
        view: LexRankSpec,
        index: Box<Term>,
    },
    EntryIndex {
        local: usize,
        storage: Option<(usize, Element)>,
        index: Box<Term>,
        projection: PrefixProjection,
    },
    Field {
        local: usize,
        offset: usize,
        ty: Ty,
    },
    Old(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Subtract(Box<Term>, Box<Term>),
    Multiply(Box<Term>, Box<Term>),
}

impl Term {
    pub(crate) fn is_lex_rank(&self) -> bool {
        match self {
            Self::LexRank { .. } => true,
            Self::Old(term) => term.is_lex_rank(),
            _ => false,
        }
    }

    pub(crate) fn contains_index(&self) -> bool {
        match self {
            Self::Index { .. }
            | Self::StorageIndex { .. }
            | Self::RecordIndex { .. }
            | Self::LexRank { .. }
            | Self::EntryIndex { .. } => true,
            Self::Old(term) => term.contains_index(),
            Self::Add(left, right) | Self::Subtract(left, right) | Self::Multiply(left, right) => {
                left.contains_index() || right.contains_index()
            }
            _ => false,
        }
    }

    pub(crate) fn contains_record_index(&self) -> bool {
        match self {
            Self::RecordIndex { .. } | Self::LexRank { .. } => true,
            Self::EntryIndex { projection, .. } => projection.is_record(),
            Self::Index { index, .. } | Self::StorageIndex { index, .. } => {
                index.contains_record_index()
            }
            Self::Old(term) => term.contains_record_index(),
            Self::Add(left, right) | Self::Subtract(left, right) | Self::Multiply(left, right) => {
                left.contains_record_index() || right.contains_record_index()
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Comparison {
    fn negate(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::Less => Self::GreaterEqual,
            Self::LessEqual => Self::Greater,
            Self::Greater => Self::LessEqual,
            Self::GreaterEqual => Self::Less,
        }
    }
}

#[derive(Debug)]
pub enum Predicate {
    Truth(bool),
    Boolean(usize),
    BooleanField {
        local: usize,
        offset: usize,
    },
    BooleanTerm(Box<Term>),
    Unchanged(usize),
    StableFile(usize),
    CaptureBytes {
        slot: usize,
        source: Box<ByteCapture>,
    },
    CaptureExtent {
        slot: usize,
        length: Term,
    },
    CaptureArgument {
        slot: usize,
        length: Option<Term>,
        divisor: Option<u64>,
    },
    CaptureResult {
        slot: usize,
        length: Option<Term>,
        divisor: Option<u64>,
    },
    CaptureProjection {
        slot: usize,
        divisor: u64,
    },
    SameBytes {
        destination: ProofSequence,
        at: Term,
        source: ProofSequence,
        offset: Term,
        count: Term,
    },
    SameElements {
        destination: ProofStorage,
        source: ProofStorage,
        element: Element,
    },
    SameElementsRange {
        destination: ProofStorage,
        source: ProofStorage,
        start: Term,
        count: Term,
        element: Element,
    },
    StoredElement {
        storage: ProofStorage,
        index: Term,
        value: ProofStorage,
        element: Element,
    },
    SameElementValue {
        left: ProofStorage,
        right: ProofStorage,
        element: Element,
    },
    MappedElements(MapSpec),
    SameAllocation {
        destination: ProofStorage,
        source: ProofStorage,
        element: Element,
    },
    SameElementsExcept {
        local: usize,
        index: Term,
        second: Option<Term>,
        element: Element,
    },
    SequencePrefix(Box<PrefixSpec>),
    RowPrefix(Box<RowPrefixSpec>),
    Quantified(Box<QuantifiedClaim>),
    Pairs(Box<PairSpec>),
    PairSum(Box<PairSumSpec>),
    LexWitness(Box<LexWitnessSpec>),
    RadixFoldPair(Box<FoldPairSpec>),
    RadixFold(Box<FoldSpec>),
    FoldPrefix(Box<FoldPrefixSpec>),
    BlockHistory(Box<BlockHistorySpec>),
    ComputedBytes(Box<ComputedBytesSpec>),
    BlockDigest(Box<BlockDigestSpec>),
    OpaqueModel(Box<OpaqueModelSpec>),
    EscapedPrefix(Box<EscapedPrefixSpec>),
    BytePatternAbsent(Box<BytePatternSpec>),
    ProbeIndex(Box<ProbeIndexSpec>),
    AllocationRejected {
        local: usize,
        offset: usize,
        bytes: Option<Term>,
    },
    ChainIndex(Box<ChainSpec>),
    ProbeVacancy(Box<ProbeVacancy>),
    RadixFits(Box<RadixFitSpec>),
    Old(Box<Predicate>),
    Compare(Comparison, Term, Term),
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
    EqualBool(Box<Predicate>, Box<Predicate>, bool),
    ResultMatch {
        local: usize,
        offset: usize,
        check_tag: bool,
        arms: Vec<(u64, Predicate)>,
    },
    Conditional {
        condition: Box<Predicate>,
        then_predicate: Box<Predicate>,
        else_predicate: Box<Predicate>,
    },
}

impl Predicate {
    pub(crate) fn contains_ranked_call(&self) -> bool {
        match self {
            Self::Quantified(claim) => claim.contains_ranked_call(),
            Self::Old(inner) => inner.contains_ranked_call(),
            Self::And(left, right) | Self::Or(left, right) | Self::EqualBool(left, right, _) => {
                left.contains_ranked_call() || right.contains_ranked_call()
            }
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                condition.contains_ranked_call()
                    || then_predicate.contains_ranked_call()
                    || else_predicate.contains_ranked_call()
            }
            Self::ResultMatch { arms, .. } => {
                arms.iter().any(|(_, body)| body.contains_ranked_call())
            }
            Self::OpaqueModel(model) => model
                .concrete
                .as_ref()
                .is_some_and(|body| body.contains_ranked_call()),
            _ => false,
        }
    }
}

#[derive(Debug)]
pub(crate) struct OpaqueModelSpec {
    pub(crate) binding: usize,
    pub(crate) name: String,
    pub(crate) arguments: Vec<OpaqueModelOperand>,
    pub(crate) concrete: Option<Box<Predicate>>,
}

#[derive(Debug)]
pub(crate) enum OpaqueModelOperand {
    Owner {
        local: usize,
        offset: usize,
        words: usize,
        entry: bool,
    },
    Scalar(usize, Option<usize>, Ty),
    Sequence(usize),
    Capture(usize),
}

#[derive(Clone, PartialEq, Eq)]
enum OpaqueModelArgument {
    Owner(Vec<usize>),
    Scalar(Linear),
    Sequence(SequencePoint, Linear),
}

#[derive(Clone, PartialEq, Eq)]
struct OpaqueModelFact {
    binding: usize,
    name: String,
    arguments: Vec<OpaqueModelArgument>,
}

#[derive(Debug)]
pub(crate) struct ByteWindow {
    pub(crate) sequence: ProofSequence,
    pub(crate) start: Term,
    pub(crate) length: Term,
}

#[derive(Debug)]
// CaptureBytes already boxes its source, so the windows need no second allocation.
#[allow(clippy::large_enum_variant)]
pub(crate) enum ByteCapture {
    Alias(usize),
    Arbitrary(Term),
    Windows(ByteParts),
}

#[derive(Debug)]
pub(crate) struct ByteParts {
    pub(crate) first: ByteWindow,
    pub(crate) last: Option<ByteWindow>,
}

#[derive(Debug, Clone, Copy)]
pub struct ProofSequence {
    pub(crate) capture: Option<usize>,
    pub file_image: bool,
    pub local: usize,
    pub region_offset: Option<usize>,
    pub inline_bytes: Option<usize>,
    pub storage: bool,
    pub old: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ProofStorage {
    pub local: usize,
    pub offset: Option<usize>,
    pub old: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RangePlacement {
    Full,
    Requirement,
    None,
}

impl Predicate {
    pub(crate) fn contains_record_index(&self) -> bool {
        match self {
            Self::SameBytes {
                at, offset, count, ..
            } => [at, offset, count]
                .into_iter()
                .any(Term::contains_record_index),
            Self::Compare(_, left, right) => {
                left.contains_record_index() || right.contains_record_index()
            }
            Self::BooleanTerm(term) => term.contains_record_index(),
            Self::CaptureExtent { length, .. } => length.contains_record_index(),
            Self::CaptureArgument { length, .. } | Self::CaptureResult { length, .. } => {
                length.as_ref().is_some_and(Term::contains_record_index)
            }
            Self::CaptureBytes { source, .. } => match source.as_ref() {
                ByteCapture::Alias(_) => false,
                ByteCapture::Arbitrary(length) => length.contains_record_index(),
                ByteCapture::Windows(parts) => std::iter::once(&parts.first)
                    .chain(parts.last.as_ref())
                    .any(|window| {
                        window.start.contains_record_index()
                            || window.length.contains_record_index()
                    }),
            },
            Self::AllocationRejected { bytes, .. } => {
                bytes.as_ref().is_some_and(Term::contains_record_index)
            }
            Self::RadixFits(spec) => {
                spec.value.contains_record_index() || spec.exponent.contains_record_index()
            }
            Self::RadixFoldPair(spec) => {
                spec.start.iter().any(Term::contains_record_index)
                    || spec.expected.contains_record_index()
            }
            Self::PairSum(_)
            | Self::LexWitness(_)
            | Self::RowPrefix(_)
            | Self::FoldPrefix(_)
            | Self::ProbeIndex(_)
            | Self::ChainIndex(_)
            | Self::ProbeVacancy(_) => true,
            Self::Quantified(claim) => claim.contains_record_index(),
            Self::SequencePrefix(spec) => spec.projection.is_record(),
            Self::Pairs(spec) => {
                matches!(spec.value_element, Element::Record { .. })
                    || spec
                        .swap
                        .as_ref()
                        .is_some_and(|endpoints| endpoints.iter().any(Term::contains_record_index))
            }
            Self::SameElementsRange { element, .. } | Self::StoredElement { element, .. } => {
                matches!(element, Element::Record { .. })
            }
            Self::MappedElements(spec) => {
                spec.start.contains_record_index()
                    || spec.count.contains_record_index()
                    || spec.arguments.iter().any(Term::contains_record_index)
            }
            Self::SameElementsExcept {
                element,
                index,
                second,
                ..
            } => {
                matches!(element, Element::Record { .. })
                    || index.contains_record_index()
                    || second.as_ref().is_some_and(Term::contains_record_index)
            }
            Self::Old(predicate) => predicate.contains_record_index(),
            Self::And(left, right) | Self::Or(left, right) | Self::EqualBool(left, right, _) => {
                left.contains_record_index() || right.contains_record_index()
            }
            Self::ResultMatch { arms, .. } => arms
                .iter()
                .any(|(_, predicate)| predicate.contains_record_index()),
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                condition.contains_record_index()
                    || then_predicate.contains_record_index()
                    || else_predicate.contains_record_index()
            }
            _ => false,
        }
    }

    pub(crate) fn needs_path_evaluation(&self) -> bool {
        match self {
            Self::StableFile(_)
            | Self::SameBytes { .. }
            | Self::SameElements { .. }
            | Self::SameElementsRange { .. }
            | Self::StoredElement { .. }
            | Self::SameElementValue { .. }
            | Self::MappedElements(_)
            | Self::SameAllocation { .. }
            | Self::SameElementsExcept { .. }
            | Self::Pairs(_)
            | Self::PairSum(_)
            | Self::LexWitness(_)
            | Self::SequencePrefix(_)
            | Self::Quantified(_)
            | Self::RowPrefix(_)
            | Self::RadixFoldPair(_)
            | Self::RadixFold(_)
            | Self::FoldPrefix(_)
            | Self::ProbeIndex(_)
            | Self::ChainIndex(_)
            | Self::AllocationRejected { .. }
            | Self::ProbeVacancy(_)
            | Self::RadixFits(_)
            | Self::BlockHistory(_)
            | Self::BlockDigest(_)
            | Self::ComputedBytes(_)
            | Self::OpaqueModel(_)
            | Self::EscapedPrefix(_)
            | Self::BytePatternAbsent(_)
            | Self::ResultMatch { .. } => true,
            Self::Compare(_, left, right) => left.contains_index() || right.contains_index(),
            Self::BooleanTerm(term) => term.contains_index(),
            Self::Old(predicate) => predicate.needs_path_evaluation(),
            Self::And(left, right) | Self::Or(left, right) | Self::EqualBool(left, right, _) => {
                left.needs_path_evaluation() || right.needs_path_evaluation()
            }
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                condition.needs_path_evaluation()
                    || then_predicate.needs_path_evaluation()
                    || else_predicate.needs_path_evaluation()
            }
            _ => false,
        }
    }

    pub(crate) fn check_range_placement(&self, allowed: bool) -> Check<()> {
        let placement = if allowed {
            RangePlacement::Full
        } else {
            RangePlacement::None
        };
        self.check_positive_placement(placement, true)
    }

    pub(crate) fn check_requirement_placement(&self) -> Check<()> {
        if matches!(self, Self::StableFile(_)) {
            return Ok(());
        }
        self.check_positive_placement(RangePlacement::Requirement, true)
    }

    fn check_positive_placement(&self, placement: RangePlacement, prefix: bool) -> Check<()> {
        let windows = placement == RangePlacement::Full;
        match self {
            Self::StableFile(_) => {
                Err("stable_file must be the first standalone theorem requirement".into())
            }
            Self::SameBytes { .. } if placement == RangePlacement::None => Err(
                "same_bytes is supported as a positive conjunct in a requirement, postcondition, loop invariant, or proof assertion".into(),
            ),
            Self::SameAllocation { .. } if !windows => Err(
                "same_allocation is supported as a positive conjunct in a postcondition, loop invariant, or proof assertion".into(),
            ),
            Self::SameElements { .. } if !windows => Err(
                "same_elements is supported as a positive conjunct in a postcondition, loop invariant, or proof assertion".into(),
            ),
            Self::SameElementsRange { .. } if !windows => Err(
                "same_elements_range is supported as a positive conjunct in a postcondition, loop invariant, or proof assertion".into(),
            ),
            Self::StoredElement { .. } if !windows => Err(
                "stored_element requires a positive guarantee, invariant, or assertion".into(),
            ),
            Self::SameElementValue { .. } if !windows => Err(
                "same_element_value requires a positive guarantee, invariant, or assertion".into(),
            ),
            Self::MappedElements(_) if !windows => Err(
                "mapped_elements is supported as a positive postcondition, loop invariant, or proof assertion".into(),
            ),
            Self::SameElementsExcept { .. } if !windows => Err(
                "same_elements_except is supported as a positive conjunct in a postcondition or proof assertion".into(),
            ),
            Self::Pairs(_) if !windows || !prefix => Err(
                "paired permutations are supported as positive guarantees, invariants, and assertions".into(),
            ),
            Self::PairSum(_) if !prefix => Err("paired_sum requires a positive clause".into()),
            Self::LexWitness(_) if !windows || !prefix => Err(
                "lex_rank_witness requires a positive guarantee, invariant, or assertion".into(),
            ),
            Self::AllocationRejected { .. } if !windows || !prefix => Err(
                "allocation_rejected requires a positive guarantee or assertion".into(),
            ),
            Self::RadixFits(_) if !prefix => Err("radix_fits requires a positive clause".into()),
            Self::BlockDigest(_) if !prefix => Err("block_digest requires a positive clause".into()),
            Self::ComputedBytes(_) if !prefix => Err("computed_bytes requires a positive clause".into()),
            Self::OpaqueModel(spec) => {
                if !prefix {
                    return Err("opaque model requires a positive clause".into());
                }
                if let Some(concrete) = &spec.concrete {
                    concrete.check_positive_placement(placement, prefix)?;
                }
                Ok(())
            }
            Self::BlockHistory(_) if !prefix => Err("block_history requires a positive clause".into()),
            Self::BytePatternAbsent(_) if !prefix => Err("byte_pattern_absent requires a positive clause".into()),
            Self::EscapedPrefix(_) if !prefix => Err("escaped_prefix requires a positive clause".into()),
            Self::RadixFoldPair(_) if !prefix => Err("radix_fold_pair requires a positive clause".into()),
            Self::RadixFold(_) | Self::FoldPrefix(_) if !prefix => Err("radix_fold requires a positive clause".into()),
            Self::Quantified(claim)
                if !prefix && !matches!(claim.action, QuantifiedAction::Claim) =>
            {
                Err("a quantifier proof directive requires a positive clause".into())
            }
            Self::SequencePrefix(_) | Self::RowPrefix(_) | Self::ProbeIndex(_) | Self::ChainIndex(_) | Self::ProbeVacancy(_) if !prefix => Err(
                "a sequence universal is supported only as a positive clause".into(),
            ),
            Self::And(left, right) => {
                left.check_positive_placement(placement, prefix)?;
                right.check_positive_placement(placement, prefix)
            }
            Self::Or(left, right) | Self::EqualBool(left, right, _) => {
                left.check_positive_placement(RangePlacement::None, false)?;
                right.check_positive_placement(RangePlacement::None, false)
            }
            Self::Old(predicate) => predicate.check_positive_placement(RangePlacement::None, false),
            Self::ResultMatch { arms, .. } => {
                for (_, arm) in arms {
                    arm.check_positive_placement(placement, prefix)?;
                }
                Ok(())
            }
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                condition.check_positive_placement(RangePlacement::None, false)?;
                then_predicate.check_positive_placement(placement, prefix)?;
                else_predicate.check_positive_placement(placement, prefix)
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn refers_to_frame(&self, parameter: usize) -> bool {
        match self {
            Self::Unchanged(id) => *id == parameter,
            Self::And(left, right) | Self::Or(left, right) | Self::EqualBool(left, right, _) => {
                left.refers_to_frame(parameter) || right.refers_to_frame(parameter)
            }
            Self::ResultMatch { arms, .. } => arms
                .iter()
                .any(|(_, branch)| branch.refers_to_frame(parameter)),
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                condition.refers_to_frame(parameter)
                    || then_predicate.refers_to_frame(parameter)
                    || else_predicate.refers_to_frame(parameter)
            }
            _ => false,
        }
    }
}

#[derive(Debug, Default)]
pub struct LoopProof {
    pub invariants: Vec<Predicate>,
    pub decreases: Option<Term>,
    // Rendering metadata for the parsed source snapshot.
    pub locations: Option<Arc<LoopLocations>>,
}

#[derive(Debug, Default)]
pub struct FunctionProof {
    pub(crate) stream_io: bool,
    pub(crate) ranked_definition: Option<Arc<RankedDefinition>>,
    pub(crate) computed_reference: Option<usize>,
    pub(crate) deterministic_bytes: bool,
    pub requires: Vec<Predicate>,
    pub requirement_spans: Option<Arc<[SourceSpan]>>,
    pub ensures: Option<(usize, Predicate)>,
    pub(crate) ensures_locations: Option<Arc<crate::diagnostic::PostconditionLocations>>,
    pub(crate) body_end: Option<Arc<SourceSpan>>,
    pub terminates: bool,
    pub no_trap: bool,
    pub writes: Vec<usize>,
    pub frame_threshold: Option<u64>,
    pub tracks_storage_contents: bool,
    pub uses_stored_elements: bool,
    pub uses_mapped_elements: bool,
    pub(crate) counted_callee: Option<CallAggregate>,
    pub uses_indexed_reads: bool,
    pub exposes_indexed_reads: bool,
    pub uses_record_reads: bool,
    pub exposes_record_reads: bool,
    pub lemma_rank: Option<Term>,
    /// Package binding that declares this lemma. Compiler-defined models have none.
    pub lemma_binding: Option<usize>,
}

impl FunctionProof {
    fn capture_result(&self) -> Option<(usize, Option<&Term>, Option<u64>)> {
        let (_, Predicate::And(marker, _)) = self.ensures.as_ref()? else {
            return None;
        };
        if let Predicate::CaptureResult {
            slot,
            length,
            divisor,
        } = marker.as_ref()
        {
            Some((*slot, length.as_ref(), *divisor))
        } else {
            None
        }
    }
}

#[cfg(test)]
pub fn verify(program: &Program, cache: &mut Cache) -> Result<(), String> {
    verify_diagnostic(program, cache).map_err(Into::into)
}

pub fn verify_diagnostic(program: &Program, cache: &mut Cache) -> Check<()> {
    verify_functions(program, cache, |_, _| true, |_| true)
}

pub(crate) fn verify_with_published_claims(
    program: &Program,
    cache: &mut Cache,
    published: &crate::package_proof::PublishedClaims,
) -> Check<()> {
    verify_functions(
        program,
        cache,
        |_, function| {
            function
                .representation_scope
                .is_none_or(|scope| !published.providers.contains(&scope))
        },
        |lemma| !published.admits_lemma(lemma),
    )
}

/// Provider bodies checked under these exact source dependency closures
/// during the current process.
#[derive(Default)]
pub(crate) struct CheckedProviderBodies {
    subjects: Vec<Digest>,
    pub(crate) reused: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProviderBodyCheck {
    Required,
    Replayed,
    Retained,
}

pub(crate) fn provider_body_subject(binding: Digest, program: &Program, scope: usize) -> Digest {
    let mut instances: Vec<_> = program
        .functions
        .iter()
        .filter(|function| function.representation_scope == Some(scope))
        .filter_map(|function| function.provider_specialization.as_ref())
        .collect();
    instances
        .sort_unstable_by(|a, b| (&a.operation, &a.arguments).cmp(&(&b.operation, &b.arguments)));
    let mut subject = b"truss-provider-body-acceptance-v1\0".to_vec();
    subject.extend_from_slice(binding.as_bytes());
    subject.extend_from_slice(&(instances.len() as u64).to_le_bytes());
    for instance in instances {
        subject.extend_from_slice(&(instance.operation.len() as u64).to_le_bytes());
        subject.extend_from_slice(instance.operation.as_bytes());
        subject.extend_from_slice(&(instance.arguments.len() as u64).to_le_bytes());
        for argument in &instance.arguments {
            subject.extend_from_slice(argument);
        }
    }
    sha256(&subject)
}

pub(crate) fn verify_with_local_providers(
    program: &Program,
    cache: &mut Cache,
    subjects: &[Digest],
    published: &crate::package_proof::PublishedClaims,
    retained: &mut CheckedProviderBodies,
) -> Check<()> {
    verify_program_proof_constraints(program)?;
    let bound_lemmas = program
        .proof_lemmas
        .iter()
        .all(|lemma| lemma.proof.lemma_binding.is_some());
    let mut reusable = vec![bound_lemmas; subjects.len()];
    for function in &program.functions {
        if let Some(scope) = function.representation_scope
            && (function.proof.computed_reference.is_some()
                || function
                    .calls
                    .iter()
                    .any(|&id| program.functions[id].representation_scope.is_none()))
        {
            reusable[scope] = false;
        }
    }
    let mut checked = vec![ProviderBodyCheck::Required; subjects.len()];
    let mut verified = Vec::new();
    for (scope, &subject) in subjects.iter().enumerate() {
        if published.providers.contains(&scope) {
            checked[scope] = ProviderBodyCheck::Replayed;
        } else if reusable[scope] {
            if retained.subjects.contains(&subject) {
                checked[scope] = ProviderBodyCheck::Retained;
            }
            verified.push(subject);
        }
    }
    retained.reused = verify_functions_with_checked_bodies(
        program,
        cache,
        |_, _| true,
        |lemma| {
            !published.admits_lemma(lemma)
                && lemma
                    .proof
                    .lemma_binding
                    .is_none_or(|scope| checked[scope] == ProviderBodyCheck::Required)
        },
        &checked,
    )?;
    retained.subjects = verified;
    Ok(())
}

pub(crate) fn verify_source_closure(
    program: &Program,
    cache: &mut Cache,
    functions: &BTreeSet<usize>,
) -> Check<()> {
    verify_functions(program, cache, |id, _| functions.contains(&id), |_| true)
}

pub fn verify_caller(program: &Program, cache: &mut Cache) -> Result<(), String> {
    verify_functions(
        program,
        cache,
        |_, function| function.representation_scope.is_none(),
        |_| true,
    )
    .map_err(Into::into)
}

pub(crate) fn verify_portable_caller(
    program: &Program,
    cache: &mut Cache,
    public_binding: impl Fn(usize) -> bool,
) -> Result<(), String> {
    verify_functions(
        program,
        cache,
        |_, function| function.representation_scope.is_none(),
        |lemma| lemma.proof.lemma_binding.is_some_and(&public_binding),
    )
    .map_err(Into::into)
}

pub fn verify_providers(program: &Program, cache: &mut Cache) -> Result<(), String> {
    verify_provider_functions(program, cache, |_| true)
}

pub fn verify_provider_functions(
    program: &Program,
    cache: &mut Cache,
    selected: impl Fn(&Function) -> bool,
) -> Result<(), String> {
    verify_provider_functions_and_lemmas(program, cache, selected, |_| true)
}

pub(crate) fn verify_provider_functions_and_lemmas(
    program: &Program,
    cache: &mut Cache,
    selected: impl Fn(&Function) -> bool,
    selected_contract: impl Fn(Option<usize>) -> bool,
) -> Result<(), String> {
    verify_functions(
        program,
        cache,
        |_, function| function.representation_scope.is_some() && selected(function),
        |lemma| selected_contract(lemma.proof.lemma_binding),
    )
    .map_err(Into::into)
}

fn verify_functions(
    program: &Program,
    cache: &mut Cache,
    selected: impl Fn(usize, &Function) -> bool,
    selected_lemma: impl Fn(&Function) -> bool,
) -> Check<()> {
    verify_program_proof_constraints(program)?;
    verify_functions_with_checked_bodies(program, cache, selected, selected_lemma, &[]).map(|_| ())
}

pub(crate) fn accepts_computed_reference(program: &Program, callee: usize) -> bool {
    program.functions[callee].proof.terminates && computed_bytes::eligible(program, callee)
}

pub(crate) fn verify_program_proof_constraints(program: &Program) -> Check<()> {
    computed_bytes::verify_computed_declarations(program)?;
    readonly::verify_deterministic_byte_contracts(program)?;
    check_termination_graph(program)
}

pub(crate) fn function_needs_proof(program: &Program, function: &Function) -> bool {
    function.has_proof
        || function.calls.iter().any(|id| {
            let proof = &program.functions[*id].proof;
            proof.capture_result().is_some()
                || proof
                    .requires
                    .iter()
                    .any(|predicate| matches!(predicate, Predicate::CaptureArgument { .. }))
        })
}

fn verify_functions_with_checked_bodies(
    program: &Program,
    cache: &mut Cache,
    selected: impl Fn(usize, &Function) -> bool,
    selected_lemma: impl Fn(&Function) -> bool,
    checked_provider_scopes: &[ProviderBodyCheck],
) -> Check<usize> {
    let functions = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, function)| {
            (selected(id, function) && function_needs_proof(program, function)).then_some(function)
        });
    let lemmas = program
        .proof_lemmas
        .iter()
        .filter(|function| selected_lemma(function));
    let mut reused = 0;
    for function in lemmas.chain(functions) {
        match function
            .representation_scope
            .and_then(|scope| checked_provider_scopes.get(scope))
        {
            Some(ProviderBodyCheck::Retained) => {
                reused += 1;
                continue;
            }
            Some(ProviderBodyCheck::Replayed) => continue,
            _ => {}
        }
        crate::proof_budget::function_depth(&function.body)
            .map_err(|error| Diagnostic::new(Code::Budget, error).with_context(&function.name))?;
        cache.enter_scope(function.representation_scope);
        // Preserve the existing search paths for old receipts. The last
        // retry also retains just the strongest parallel affine bounds.
        for (prune_infeasible, resolve_compound_guards, prefer_strongest) in [
            (false, false, false),
            (true, false, false),
            (true, true, false),
            (true, true, true),
        ] {
            cache.use_direct_assumptions(false);
            let mut checker = Checker {
                prune_infeasible,
                resolve_compound_guards,
                prefer_strongest,
                saw_record_frame: false,
                function,
                program,
                cache,
                tracks_reads: function.proof.tracks_storage_contents
                    || function.proof.uses_indexed_reads
                    || function
                        .calls
                        .iter()
                        .any(|&id| program.functions[id].proof.exposes_indexed_reads),
                tracks_records: function.proof.uses_record_reads
                    || function
                        .calls
                        .iter()
                        .any(|&id| program.functions[id].proof.exposes_record_reads),
                quantified_reads: false,
                transporting_quantified: false,
                ranked_symbols: Vec::new(),
                next_symbol: 0,
                next_storage: 0,
                next_sequence_version: 0,
                sequence_reads: BTreeMap::new(),
                record_reads: BTreeMap::new(),
                lex_ranks: BTreeMap::new(),
                sequence_writes: BTreeMap::new(),
                sequence_origins: BTreeMap::new(),
                integer_operations: BTreeMap::new(),
                map_operations: Vec::new(),
                scalar_calls: BTreeMap::new(),
                byte_repeats: BTreeMap::new(),
                fixed_history_seeds: BTreeMap::new(),
                readonly_callees: BTreeMap::new(),
                readonly_calls: BTreeMap::new(),
                mutable_sequence_calls: BTreeMap::new(),
                remaining: MAX_STEPS,
            };
            match checker.verify_function() {
                Ok(()) => break,
                Err(error)
                    if (!prune_infeasible && checker.saw_record_frame && error.is_assertion())
                        || (!prefer_strongest
                            && (error.is_budget() || error.is_stale_evidence())) =>
                {
                    continue;
                }
                Err(error) => return Err(error.with_context(&function.name)),
            }
        }
    }
    for model in &program.buffer_models {
        let grow = program
            .functions
            .get(model.grow)
            .ok_or("invalid buffer model grow operation")?;
        if selected(model.grow, grow) {
            crate::native_validate::memory::verify_buffer_model(program, model)
                .map_err(|error| format!("buffer model: {error}"))?;
        }
    }
    Ok(reused)
}

fn check_termination_graph(program: &Program) -> Check<()> {
    let mut incoming = vec![0_usize; program.functions.len()];
    let mut expected = 0;
    for function in program.functions.iter().filter(|f| f.proof.terminates) {
        expected += 1;
        for &id in &function.calls {
            if program.functions[id].proof.terminates {
                incoming[id] += 1;
            }
        }
    }
    let mut ready: Vec<_> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, f)| (f.proof.terminates && incoming[id] == 0).then_some(id))
        .collect();
    while let Some(id) = ready.pop() {
        expected -= 1;
        for &callee in &program.functions[id].calls {
            if program.functions[callee].proof.terminates {
                incoming[callee] -= 1;
                if incoming[callee] == 0 {
                    ready.push(callee);
                }
            }
        }
    }
    if expected == 0 {
        Ok(())
    } else {
        Err("recursive termination claims require a checked recursion measure".into())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CallAggregate {
    pub(crate) target: usize,
    pub(crate) count_calls: bool,
    pub(crate) sum: Option<CallSum>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallSum {
    Returns,
    CapturedLengths,
}

#[derive(Clone)]
enum Value {
    Integer(Linear),
    Boolean(Prop),
    Sequence(Sequence),
    TypedStorage(InitializedStorage),
    FrameSuccess(Linear),
    FrameError,
    Aggregate(Vec<Word>),
    Owned(Place),
    Reference(Place),
    Other,
}

impl Value {
    fn integer(self) -> Check<Linear> {
        match self {
            Self::Integer(value) => Ok(value),
            _ => Err("proof expected an integer value".into()),
        }
    }

    fn boolean(self) -> Check<Prop> {
        match self {
            Self::Boolean(value) => Ok(value),
            _ => Err("proof expected a boolean value".into()),
        }
    }

    fn comparison_word(self) -> Check<Linear> {
        if let Self::Aggregate(words) = &self
            && let [Word::Integer(tag) | Word::Unknown(tag, _)] = words.as_slice()
        {
            return Ok(tag.clone());
        }
        self.integer()
    }

    fn sequence(self) -> Check<Linear> {
        Ok(self.sequence_view()?.length)
    }

    fn storage(self) -> Check<InitializedStorage> {
        match self {
            Self::TypedStorage(storage) => Ok(storage),
            _ => Err("proof expected typed storage".into()),
        }
    }

    fn sequence_view(self) -> Check<Sequence> {
        match self {
            Self::Sequence(view) => Ok(view),
            Self::TypedStorage(storage) => Ok(storage.initialized),
            _ => Err("proof expected a sequence".into()),
        }
    }
}

#[derive(Clone)]
struct InitializedStorage {
    initialized: Sequence,
    capacity: Linear,
    owned_elements: BTreeMap<Linear, Value>,
}

impl InitializedStorage {
    fn new(initialized: Sequence, capacity: Linear) -> Self {
        Self {
            initialized,
            capacity,
            owned_elements: BTreeMap::new(),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Sequence {
    length: Linear,
    stable: Option<(usize, Linear)>,
}

impl Sequence {
    fn untracked(length: Linear) -> Self {
        Self {
            length,
            stable: None,
        }
    }

    fn subview(&self, start: &Linear, length: Linear) -> Check<Self> {
        let stable = self
            .stable
            .as_ref()
            .map(|(owner, offset)| Ok::<_, String>((*owner, offset.clone().add(start.clone())?)))
            .transpose()?;
        Ok(Self { length, stable })
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Prop {
    Truth(bool),
    Unknown,
    Compare(Comparison, Linear),
    And(Box<Prop>, Box<Prop>),
    Or(Box<Prop>, Box<Prop>),
    EqualBool(Box<Prop>, Box<Prop>, bool),
    Conditional {
        condition: Box<Prop>,
        then_predicate: Box<Prop>,
        else_predicate: Box<Prop>,
    },
}

impl Prop {
    fn constant_value(&self) -> Option<bool> {
        match self {
            Self::Truth(value) => Some(*value),
            Self::Compare(op, value) if value.terms.is_empty() => Some(match op {
                Comparison::Equal => value.constant == 0,
                Comparison::NotEqual => value.constant != 0,
                Comparison::Less => value.constant < 0,
                Comparison::LessEqual => value.constant <= 0,
                Comparison::Greater => value.constant > 0,
                Comparison::GreaterEqual => value.constant >= 0,
            }),
            Self::And(left, right) => match (left.constant_value(), right.constant_value()) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), right) => right,
                _ => None,
            },
            Self::Or(left, right) => match (left.constant_value(), right.constant_value()) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), right) => right,
                _ => None,
            },
            Self::EqualBool(left, right, equal) => {
                Some((left.constant_value()? == right.constant_value()?) == *equal)
            }
            Self::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                if condition.constant_value()? {
                    then_predicate.constant_value()
                } else {
                    else_predicate.constant_value()
                }
            }
            _ => None,
        }
    }
}

/// A flattened aggregate word. Unknown storage keeps one stable symbol until
/// the word is overwritten. Typed reads add the bounds of their source type.
#[derive(Clone)]
enum Word {
    // A storage descriptor projected from an abstract aggregate needs a
    // backing identity that survives copying the abstract word.
    Unknown(Linear, usize),
    Integer(Linear),
    Boolean(Prop),
    Region(Sequence),
    TypedStorage(InitializedStorage),
    Moved,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Place {
    storage: usize,
    offset: usize,
    words: usize,
}

impl Place {
    fn field(self, offset: usize, words: usize) -> Check<Self> {
        if offset > self.words || words > self.words - offset {
            return Err("proof field exceeds its storage range".into());
        }
        Ok(Self {
            storage: self.storage,
            offset: self.offset + offset,
            words,
        })
    }
}

type Storage = BTreeMap<usize, Vec<Word>>;

#[derive(Clone)]
struct StableFile {
    capability: Place,
    image: Sequence,
}

#[derive(Clone)]
struct Snapshot {
    locals: Vec<Option<Value>>,
    storage: Storage,
    versions: SequenceVersions,
}

#[derive(Clone)]
struct State {
    stable_file: Option<StableFile>,
    prune_infeasible: bool,
    prefer_strongest: bool,
    locals: Vec<Option<Value>>,
    counted_calls: Option<Linear>,
    call_sum: Option<Linear>,
    storage: Storage,
    entry: Option<Arc<Snapshot>>,
    facts: Vec<Linear>,
    frames: BTreeMap<usize, Prop>,
    versions: SequenceVersions,
    ranges: Vec<RangeEquality>,
    stored_elements: Vec<StoredElement>,
    element_values: Vec<ElementValueEquality>,
    captured_bytes: BTreeMap<usize, Sequence>,
    capture_arguments: BTreeMap<usize, Sequence>,
    capture_quotients: BTreeMap<usize, (u64, Linear)>,
    pair_changes: Vec<PairChange>,
    pair_sums: Vec<pairs::PairSumFact>,
    prefixes: Vec<PrefixEvidence>,
    row_prefixes: Vec<RowPrefixEvidence>,
    quantified: Vec<QuantifiedFact>,
    quantified_locals: BTreeMap<usize, Linear>,
    ranked_scope: Option<RankedScope>,
    ranked_sequences: BTreeMap<usize, quantified::LogicalSequence>,
    observed_index_versions: BTreeSet<usize>,
    folds: Vec<FoldEvidence>,
    fold_prefixes: Vec<FoldPrefixEvidence>,
    block_histories: Vec<BlockHistory>,
    computed_bytes: Vec<ComputedBytes>,
    block_digests: Vec<BlockDigest>,
    opaque_models: Vec<OpaqueModelFact>,
    escaped_prefixes: Vec<EscapedPrefixFact>,
    byte_patterns: Vec<BytePatternFact>,
    chains: Vec<ChainFact>,
    allocation_rejections: BTreeMap<usize, Option<Linear>>,
    radix_fits: Vec<RadixFitEvidence>,
}

fn entry_frames(function: &Function) -> BTreeMap<usize, Prop> {
    function.locals[..function.parameters]
        .iter()
        .enumerate()
        .filter(|(_, ty)| ty.borrow_mutability().is_some())
        .map(|(id, _)| (id, Prop::Truth(true)))
        .collect()
}

fn local_value(locals: &[Option<Value>], id: usize) -> Check<&Value> {
    locals
        .get(id)
        .and_then(Option::as_ref)
        .ok_or_else(|| format!("proof references unavailable local {id}").into())
}

fn storage_words(storage: &Storage, place: Place) -> Check<&[Word]> {
    storage
        .get(&place.storage)
        .and_then(|words| words.get(place.offset..place.offset + place.words))
        .ok_or_else(|| "proof references unavailable record storage".into())
}

impl State {
    fn capture(&self, slot: usize) -> Option<&Sequence> {
        self.capture_arguments
            .get(&slot)
            .or_else(|| self.captured_bytes.get(&slot))
    }

    fn record_write(&mut self, local: usize, preserved: Prop) {
        if let Some(prior) = self.frames.get_mut(&local) {
            *prior = match (&*prior, preserved) {
                (Prop::Truth(true), preserved) => preserved,
                (_, Prop::Truth(true)) => return,
                (Prop::Truth(false), _) | (_, Prop::Truth(false)) => Prop::Truth(false),
                (Prop::Unknown, Prop::Unknown) => Prop::Unknown,
                (_, preserved) => Prop::And(Box::new(prior.clone()), Box::new(preserved)),
            };
        }
    }

    fn local(&self, id: usize) -> Check<Value> {
        self.local_at(id, false)
    }

    fn local_at(&self, id: usize, old: bool) -> Check<Value> {
        let (locals, storage) = self.context(old)?;
        Ok(match local_value(locals, id)? {
            Value::Owned(place) => Value::Aggregate(storage_words(storage, *place)?.to_vec()),
            value => value.clone(),
        })
    }

    fn context(&self, old: bool) -> Check<(&[Option<Value>], &Storage)> {
        if old {
            let entry = self
                .entry
                .as_ref()
                .ok_or("proof entry snapshot is unavailable")?;
            Ok((&entry.locals, &entry.storage))
        } else {
            Ok((&self.locals, &self.storage))
        }
    }

    fn remember_entry(&mut self) {
        self.entry = Some(Arc::new(Snapshot {
            locals: self.locals.clone(),
            storage: self.storage.clone(),
            versions: self.versions.clone(),
        }));
    }

    fn place(&self, id: usize) -> Check<Place> {
        match local_value(&self.locals, id)? {
            Value::Owned(place) | Value::Reference(place) => Ok(*place),
            _ => Err("proof expected a record place".into()),
        }
    }

    fn inline_bytes_view(
        &self,
        id: usize,
        offset: usize,
        len: usize,
        old: bool,
    ) -> Check<Sequence> {
        let length = Linear::constant(len as i128);
        Ok(match self.field_word(id, offset, old)? {
            Word::Region(view) if view.length == length => view,
            Word::Unknown(_, id) => Sequence {
                length,
                stable: Some((id, Linear::constant(0))),
            },
            _ => Sequence::untracked(length),
        })
    }

    fn field_word(&self, id: usize, offset: usize, old: bool) -> Check<Word> {
        let (locals, storage) = self.context(old)?;
        let words = match local_value(locals, id)? {
            Value::Owned(place) | Value::Reference(place) => storage_words(storage, *place)?,
            Value::Aggregate(words) => words,
            _ => return Err("proof expected an aggregate field".into()),
        };
        words
            .get(offset)
            .cloned()
            .ok_or_else(|| "proof field exceeds its storage range".into())
    }

    fn replace(&mut self, place: Place, replacement: Vec<Word>) -> Check<()> {
        if replacement.len() != place.words {
            return Err("proof record write has the wrong storage width".into());
        }
        let words = self
            .storage
            .get_mut(&place.storage)
            .and_then(|words| words.get_mut(place.offset..place.offset + place.words))
            .ok_or("proof references unavailable record storage")?;
        words.clone_from_slice(&replacement);
        Ok(())
    }

    fn unsigned_word(&mut self, word: Word, bits: u8) -> Check<Linear> {
        self.integer_word(word, Ty::Unsigned(bits))
    }

    fn integer_word(&mut self, word: Word, ty: Ty) -> Check<Linear> {
        let value = match word {
            Word::Integer(value) => value,
            Word::Unknown(value, _) if value.terms.is_empty() => value,
            Word::Unknown(value, _) => {
                let (min, max) = ty
                    .integer_range()
                    .ok_or("invalid proof integer field type")?;
                self.interval(&value, min, max)?;
                value
            }
            Word::Boolean(_) | Word::Region(_) | Word::TypedStorage(_) | Word::Moved => {
                return Err("proof field is not an integer word".into());
            }
        };
        Ok(value)
    }

    fn boolean_word(&mut self, word: Word) -> Check<Prop> {
        match word {
            Word::Boolean(value) => Ok(value),
            Word::Unknown(value, _) => {
                self.range(&value, 1)?;
                Ok(Prop::Compare(
                    Comparison::Equal,
                    value.sub(Linear::constant(1))?,
                ))
            }
            Word::Integer(_) | Word::Region(_) | Word::TypedStorage(_) | Word::Moved => {
                Err("proof field is not a boolean word".into())
            }
        }
    }

    fn unpack(&mut self, words: Vec<Word>, ty: Ty) -> Check<Value> {
        if words.iter().any(|word| matches!(word, Word::Moved)) {
            return Err("proof references a moved record field".into());
        }
        match ty {
            Ty::Unit => Ok(Value::Other),
            Ty::Unsigned(_) | Ty::Signed(_) => {
                let [word] = words
                    .try_into()
                    .map_err(|_| "invalid scalar record field width")?;
                Ok(Value::Integer(self.integer_word(word, ty)?))
            }
            Ty::Bool => {
                let [word] = words
                    .try_into()
                    .map_err(|_| "invalid boolean record field width")?;
                Ok(Value::Boolean(self.boolean_word(word)?))
            }
            Ty::ChannelEndpoint { .. } if words.len() == 2 => Ok(Value::Aggregate(words)),
            Ty::Aggregate { words: width, .. } if words.len() == usize::from(width) => {
                Ok(Value::Aggregate(words))
            }
            Ty::Storage { element } => match words.as_slice() {
                [base, length, capacity] => {
                    let length = self.unsigned_word(length.clone(), 64)?;
                    let capacity = self.unsigned_word(capacity.clone(), 64)?;
                    self.range(
                        &capacity,
                        i128::from(
                            element
                                .allocation_capacity()
                                .ok_or("invalid storage extent")?,
                        ),
                    )?;
                    self.facts.push(capacity.clone().sub(length.clone())?);
                    let mut storage = match base {
                        Word::TypedStorage(storage) => storage.clone(),
                        Word::Unknown(_, root) => InitializedStorage::new(
                            Sequence {
                                length: length.clone(),
                                stable: Some((*root, Linear::constant(0))),
                            },
                            capacity.clone(),
                        ),
                        _ => InitializedStorage::new(
                            Sequence::untracked(length.clone()),
                            capacity.clone(),
                        ),
                    };
                    storage.initialized.length = length;
                    storage.capacity = capacity;
                    Ok(Value::TypedStorage(storage))
                }
                _ => Err("invalid proof typed storage width".into()),
            },
            Ty::ByteRegion => match words.as_slice() {
                [Word::Region(view), _] => Ok(Value::Sequence(view.clone())),
                [Word::Unknown(_, root), length] => Ok(Value::Sequence(Sequence {
                    length: self.unsigned_word(length.clone(), 64)?,
                    stable: Some((*root, Linear::constant(0))),
                })),
                [_, length] => Ok(Value::Sequence(Sequence::untracked(
                    self.unsigned_word(length.clone(), 64)?,
                ))),
                _ => Err("invalid proof byte region width".into()),
            },
            Ty::Array { len, .. } => Ok(Value::Sequence(Sequence::untracked(Linear::constant(
                len as i128,
            )))),
            _ => Err("proof cannot read this field layout".into()),
        }
    }

    fn add_fact(mut self, fact: Linear) -> Option<Self> {
        if fact.terms.is_empty() {
            return (fact.constant >= 0).then_some(self);
        }
        if self.prune_infeasible
            && self.facts.iter().any(|previous| {
                fact.constant
                    .checked_add(previous.constant)
                    .is_some_and(|sum| sum < 0)
                    && fact.terms.len() == previous.terms.len()
                    && fact.terms.iter().zip(&previous.terms).all(
                        |((id, coefficient), (other_id, other_coefficient))| {
                            id == other_id && coefficient.checked_add(*other_coefficient) == Some(0)
                        },
                    )
            })
        {
            return None;
        }
        if self.prefer_strongest {
            if self
                .facts
                .iter()
                .any(|row| row.terms == fact.terms && row.constant <= fact.constant)
            {
                return Some(self);
            }
            self.facts.retain(|row| row.terms != fact.terms);
        }
        self.facts.push(fact);
        Some(self)
    }

    fn range(&mut self, value: &Linear, upper: i128) -> Check<()> {
        self.interval(value, 0, upper)
    }

    fn interval(&mut self, value: &Linear, lower: i128, upper: i128) -> Check<()> {
        let floor = value.clone().sub(Linear::constant(lower))?;
        let ceiling = Linear::constant(upper).sub(value.clone())?;
        for fact in [&floor, &ceiling] {
            if !self.facts.contains(fact) {
                self.facts.push(fact.clone());
            }
        }
        Ok(())
    }
}

type Flow = Vec<(State, Value)>;

struct Checker<'a> {
    prune_infeasible: bool,
    prefer_strongest: bool,
    resolve_compound_guards: bool,
    saw_record_frame: bool,
    function: &'a Function,
    program: &'a Program,
    cache: &'a mut Cache,
    tracks_reads: bool,
    tracks_records: bool,
    quantified_reads: bool,
    transporting_quantified: bool,
    ranked_symbols: Vec<RankedSymbol>,
    next_symbol: usize,
    next_storage: usize,
    next_sequence_version: usize,
    sequence_reads: BTreeMap<usize, BTreeMap<(Linear, u8, bool), Linear>>,
    lex_ranks: BTreeMap<LexRankValue, Linear>,
    record_reads: BTreeMap<usize, BTreeMap<Linear, Vec<Word>>>,
    sequence_writes: BTreeMap<usize, SequenceSpan>,
    sequence_origins: BTreeMap<Linear, SequencePoint>,
    integer_operations: BTreeMap<Linear, IntegerOperation>,
    map_operations: Vec<MapOperation>,
    scalar_calls: BTreeMap<Linear, ScalarCall>,
    byte_repeats: BTreeMap<usize, (Linear, Linear)>,
    fixed_history_seeds: BTreeMap<(u8, Vec<u64>), Sequence>,
    readonly_callees: BTreeMap<usize, bool>,
    readonly_calls: BTreeMap<Linear, ReadonlyCall>,
    mutable_sequence_calls: BTreeMap<usize, MutableSequenceCall>,
    remaining: usize,
}

#[derive(Clone)]
struct IntegerOperation {
    operator: Binary,
    width: u8,
    left: Linear,
    right: Linear,
}

impl Checker<'_> {
    fn symbolic_integer_operation(
        &mut self,
        state: &mut State,
        operator: Binary,
        width: u8,
        left: Linear,
        right: Linear,
    ) -> Check<Value> {
        if self.quantified_reads
            && let Some((value, _)) = self.integer_operations.iter().find(|(_, operation)| {
                operation.operator == operator
                    && operation.width == width
                    && operation.left == left
                    && operation.right == right
            })
        {
            state.range(value, limit(width))?;
            return Ok(Value::Integer(value.clone()));
        }
        let value = self.fresh_integer(state, Ty::Unsigned(width))?;
        self.integer_operations.insert(
            value.clone(),
            IntegerOperation {
                operator,
                width,
                left,
                right,
            },
        );
        Ok(Value::Integer(value))
    }

    fn integer_operations_equal(
        &mut self,
        state: &State,
        left: &Linear,
        right: &Linear,
    ) -> Check<bool> {
        let (Some(left), Some(right)) = (
            self.integer_operations.get(left),
            self.integer_operations.get(right),
        ) else {
            return Ok(false);
        };
        if left.operator != right.operator || left.width != right.width {
            return Ok(false);
        }
        let (left, right) = (left.clone(), right.clone());
        let mut equal = |left: &Linear, right: &Linear| -> Check<bool> {
            if self.equal_index(state, left, right)? {
                return Ok(true);
            }
            if !self.quantified_reads {
                return Ok(false);
            }
            self.step()?;
            self.integer_operations_equal(state, left, right)
        };
        Ok(equal(&left.left, &right.left)? && equal(&left.right, &right.right)?)
    }

    fn literal_remainder_equal(
        &mut self,
        state: &State,
        remainder: &Linear,
        candidate: &Linear,
    ) -> Check<bool> {
        let Some(operation) = self.integer_operations.get(remainder) else {
            return Ok(false);
        };
        if operation.operator != Binary::Modulo
            || !operation.right.terms.is_empty()
            || operation.right.constant <= 0
        {
            return Ok(false);
        }
        let divisor = operation.right.constant;
        let difference = operation.left.clone().sub(candidate.clone())?;
        // Each symbol is integral, so these exact multiples give a
        // divisible difference for every assignment on the current path.
        if difference.constant.rem_euclid(divisor) != 0
            || difference
                .terms
                .values()
                .any(|coefficient| coefficient.rem_euclid(divisor) != 0)
        {
            return Ok(false);
        }
        let upper = Linear::constant(divisor - 1).sub(candidate.clone())?;
        Ok((state.facts.contains(candidate)
            || self.cache.search_implication(&state.facts, candidate)?)
            && (state.facts.contains(&upper)
                || self.cache.search_implication(&state.facts, &upper)?))
    }

    fn scalar_read_congruence(&self) -> bool {
        // Ordinary code can apply the checked lemma after supplying its
        // current observations. Keep its existing proof search unchanged.
        self.quantified_reads
            || self.function.proof.lemma_binding.is_some()
                && self.function.proof.lemma_rank.is_none()
    }

    fn step(&mut self) -> Check<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| Diagnostic::new(Code::Budget, "proof evaluation budget exhausted"))?;
        Ok(())
    }

    fn enable_quantified_reads(&mut self) {
        if !self.quantified_reads {
            self.quantified_reads = true;
            self.cache.use_direct_assumptions(true);
            // A compositional clause can inspect several scoped observations
            // and proof paths for each emitted arithmetic obligation.
            self.remaining += MAX_COMPOSITIONAL_STEPS - MAX_STEPS;
        }
    }

    fn fresh(&mut self, state: &mut State, max: i128) -> Check<Linear> {
        let symbol = Linear::symbol(self.next_symbol);
        self.next_symbol += 1;
        state.range(&symbol, max)?;
        Ok(symbol)
    }

    fn fresh_call_count(&mut self, state: &mut State) -> Linear {
        let symbol = Linear::symbol(self.next_symbol);
        self.next_symbol += 1;
        state.facts.push(symbol.clone());
        symbol
    }

    fn fresh_integer(&mut self, state: &mut State, ty: Ty) -> Check<Linear> {
        let (lower, upper) = ty.integer_range().ok_or("invalid proof integer type")?;
        let value = self.fresh(state, upper - lower)?;
        value.add(Linear::constant(lower)).map_err(Into::into)
    }

    fn proof_term(&mut self, state: &mut State, term: &Term, old: bool) -> Check<Linear> {
        match term {
            Term::Constant(value) => Ok(Linear::constant(*value)),
            Term::CallCount | Term::CallReturnSum | Term::CallCaptureSum => {
                let tracked = if matches!(term, Term::CallCount) {
                    &state.counted_calls
                } else {
                    &state.call_sum
                };
                let value = tracked.as_ref().ok_or("call accounting is unavailable")?;
                Ok(if old {
                    Linear::constant(0)
                } else {
                    value.clone()
                })
            }
            Term::Local(id) => match state.quantified_locals.get(id) {
                Some(index) => Ok(index.clone()),
                None => state.local_at(*id, old)?.integer(),
            },
            Term::Length(id) => state.local_at(*id, old)?.sequence(),
            Term::CaptureQuotient { slot, divisor } => {
                if old {
                    return Err("old cannot project a mutable erased binding".into());
                }
                Ok(state
                    .capture_quotients
                    .get(slot)
                    .filter(|(d, _)| d == divisor)
                    .ok_or("missing checked byte sequence quotient")?
                    .1
                    .clone())
            }
            Term::CaptureLength(slot) => {
                if old {
                    return Err("old cannot project a mutable erased binding".into());
                }
                Ok(state
                    .capture(*slot)
                    .ok_or("erased byte extent requires a live capture")?
                    .length
                    .clone())
            }
            Term::FileExtent(id) => {
                let capability = state.place(*id)?;
                Ok(state
                    .stable_file
                    .as_ref()
                    .filter(|stable| stable.capability == capability)
                    .ok_or("file_extent requires evidence for the same live file")?
                    .image
                    .length
                    .clone())
            }
            Term::StorageCapacity(id) => Ok(state.local_at(*id, old)?.storage()?.capacity),
            Term::Field { local, offset, ty } => {
                state.integer_word(state.field_word(*local, *offset, old)?, *ty)
            }
            Term::Index { local, index, ty } => {
                let (view, index) = self.bounded_index(state, *local, index, old, old)?;
                self.read_sequence(state, &view, index, *ty, old)
            }
            Term::StorageIndex {
                local,
                storage_offset,
                index,
                element,
            } => {
                let place = ProofStorage {
                    local: *local,
                    offset: Some(*storage_offset),
                    old,
                };
                let view = state.storage_owner(place, *element)?.initialized;
                let index = self.bound_sequence_index(state, &view, index, old)?;
                self.read_projected_storage_point(state, &view, index, element.ty(), old)
            }
            Term::RecordIndex { ty, .. } => {
                let word = self.proof_indexed_field(state, term, old)?;
                state.integer_word(word, *ty)
            }
            Term::LexRank { view, index } => self.lex_rank_at(state, *view, index, old),
            Term::EntryIndex {
                local,
                storage,
                index,
                projection,
            } => {
                let (view, index) = if let Some((offset, element)) = storage {
                    let entry = ProofStorage {
                        local: *local,
                        offset: Some(*offset),
                        old: true,
                    };
                    let view = state.storage_owner(entry, *element)?.initialized;
                    let index = self.bound_sequence_index(state, &view, index, old)?;
                    (view, index)
                } else {
                    self.bounded_index(state, *local, index, true, old)?
                };
                self.prefix_point(state, &view, index, *projection, true)
            }
            Term::Old(term) => self.proof_term(state, term, true),
            Term::Add(left, right) => self
                .proof_term(state, left, old)?
                .add(self.proof_term(state, right, old)?)
                .map_err(Into::into),
            Term::Subtract(left, right) => self
                .proof_term(state, left, old)?
                .sub(self.proof_term(state, right, old)?)
                .map_err(Into::into),
            Term::Multiply(left, right) => product(
                self.proof_term(state, left, old)?,
                self.proof_term(state, right, old)?,
            )?
            .ok_or_else(|| "proof multiplication requires a constant factor".into()),
        }
    }

    fn proof_indexed_field(&mut self, state: &mut State, term: &Term, old: bool) -> Check<Word> {
        let (local, storage, index, record, lane, entry_view) = match term {
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ..
            } => {
                let Ty::Aggregate { id, words } = *record else {
                    return Err("invalid proof record element".into());
                };
                (
                    local,
                    storage_offset.map(|field| (field, Element::Record { id, words })),
                    index,
                    record,
                    offset,
                    old,
                )
            }
            Term::EntryIndex {
                local,
                storage,
                index,
                projection: PrefixProjection::Record { record, offset, .. },
            } => (local, *storage, index, record, offset, true),
            _ => return Err("expected a proof record index".into()),
        };
        let (view, index) = if let Some((field, element)) = storage {
            let place = ProofStorage {
                local: *local,
                offset: Some(field),
                old: entry_view,
            };
            let view = state.storage_owner(place, element)?.initialized;
            let index = self.bound_sequence_index(state, &view, index, old)?;
            (view, index)
        } else {
            self.bounded_index(state, *local, index, entry_view, old)?
        };
        let words = self.read_record_sequence(state, &view, index, *record, entry_view)?;
        words
            .get(*lane)
            .cloned()
            .ok_or_else(|| "proof field exceeds its record".into())
    }

    fn proof_boolean_term(&mut self, state: &mut State, term: &Term, old: bool) -> Check<Prop> {
        match term {
            Term::Constant(0) => Ok(Prop::Truth(false)),
            Term::Constant(1) => Ok(Prop::Truth(true)),
            Term::Local(local) => state.local_at(*local, old)?.boolean(),
            Term::Field {
                local,
                offset,
                ty: Ty::Bool,
            } => state.boolean_word(state.field_word(*local, *offset, old)?),
            Term::RecordIndex { ty: Ty::Bool, .. }
            | Term::EntryIndex {
                projection: PrefixProjection::Record { ty: Ty::Bool, .. },
                ..
            } => {
                let word = self.proof_indexed_field(state, term, old)?;
                state.boolean_word(word)
            }
            Term::Old(term) => self.proof_boolean_term(state, term, true),
            _ => Err("expected a typed boolean proof operand".into()),
        }
    }

    fn bounded_index(
        &mut self,
        state: &mut State,
        local: usize,
        index: &Term,
        entry_view: bool,
        entry_index: bool,
    ) -> Check<(Sequence, Linear)> {
        let view = state.local_at(local, entry_view)?.sequence_view()?;
        let index = self.bound_sequence_index(state, &view, index, entry_index)?;
        Ok((view, index))
    }

    fn bound_sequence_index(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: &Term,
        entry_index: bool,
    ) -> Check<Linear> {
        self.step()?;
        let index = self.proof_term(state, index, entry_index)?;
        let upper = view
            .length
            .clone()
            .sub(index.clone())?
            .sub(Linear::constant(1))?;
        self.prove_nonnegative(state, &index, "proof index can be negative")?;
        self.prove_nonnegative(state, &upper, "proof index may exceed the slice extent")?;
        Ok(index)
    }

    fn proposition_at(
        &mut self,
        state: &mut State,
        predicate: &Predicate,
        old: bool,
    ) -> Check<Prop> {
        Ok(match predicate {
            Predicate::Truth(value) => Prop::Truth(*value),
            Predicate::CaptureExtent { slot, length } => {
                self.capture_extent_at(state, *slot, Some(length), false, old)?
            }
            Predicate::CaptureArgument { slot, length, .. } => {
                self.capture_extent_at(state, *slot, length.as_ref(), true, old)?
            }
            Predicate::CaptureResult { slot, length, .. } => {
                self.capture_extent_at(state, *slot, length.as_ref(), false, old)?
            }

            Predicate::Boolean(id) => state.local_at(*id, old)?.boolean()?,
            Predicate::BooleanField { local, offset } => {
                state.boolean_word(state.field_word(*local, *offset, old)?)?
            }
            Predicate::BooleanTerm(term) => self.proof_boolean_term(state, term, old)?,
            Predicate::Unchanged(id) => {
                let frame = state
                    .frames
                    .get(id)
                    .ok_or("unchanged requires a borrowed parameter")?;
                if old {
                    Prop::Truth(true)
                } else {
                    frame.clone()
                }
            }
            Predicate::ResultMatch { .. } => {
                return Err("result match requires a proof path".into());
            }
            Predicate::StableFile(_)
            | Predicate::CaptureBytes { .. }
            | Predicate::CaptureProjection { .. }
            | Predicate::SameBytes { .. }
            | Predicate::SameElements { .. }
            | Predicate::SameElementsRange { .. }
            | Predicate::StoredElement { .. }
            | Predicate::SameElementValue { .. }
            | Predicate::MappedElements(_)
            | Predicate::SameAllocation { .. }
            | Predicate::SameElementsExcept { .. }
            | Predicate::Pairs(_)
            | Predicate::PairSum(_)
            | Predicate::LexWitness(_)
            | Predicate::SequencePrefix(_)
            | Predicate::Quantified(_)
            | Predicate::RowPrefix(_)
            | Predicate::RadixFoldPair(_)
            | Predicate::RadixFold(_)
            | Predicate::FoldPrefix(_)
            | Predicate::BlockHistory(_)
            | Predicate::BlockDigest(_)
            | Predicate::ComputedBytes(_)
            | Predicate::OpaqueModel(_)
            | Predicate::EscapedPrefix(_)
            | Predicate::BytePatternAbsent(_)
            | Predicate::ProbeIndex(_)
            | Predicate::ChainIndex(_)
            | Predicate::AllocationRejected { .. }
            | Predicate::ProbeVacancy(_)
            | Predicate::RadixFits(_) => {
                return Err("range predicate requires a proof path".into());
            }
            Predicate::Old(value) => self.proposition_at(state, value, true)?,
            Predicate::Compare(op, left, right) => {
                self.comparison_at(state, *op, left, right, old)?
            }
            Predicate::And(left, right) => Prop::And(
                Box::new(self.proposition_at(state, left, old)?),
                Box::new(self.proposition_at(state, right, old)?),
            ),
            Predicate::Or(left, right) => Prop::Or(
                Box::new(self.proposition_at(state, left, old)?),
                Box::new(self.proposition_at(state, right, old)?),
            ),
            Predicate::EqualBool(left, right, equal) => Prop::EqualBool(
                Box::new(self.proposition_at(state, left, old)?),
                Box::new(self.proposition_at(state, right, old)?),
                *equal,
            ),
            Predicate::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => Prop::Conditional {
                condition: Box::new(self.proposition_at(state, condition, old)?),
                then_predicate: Box::new(self.proposition_at(state, then_predicate, old)?),
                else_predicate: Box::new(self.proposition_at(state, else_predicate, old)?),
            },
        })
    }

    fn project_capture(&mut self, state: &mut State, slot: usize, divisor: u64) -> Check<()> {
        if state
            .capture_quotients
            .get(&slot)
            .is_some_and(|(d, _)| *d == divisor)
        {
            return Ok(());
        }
        let length = state
            .capture(slot)
            .ok_or("cannot project an unbound capture")?
            .length
            .clone();
        self.prove_nonnegative(state, &length, "projected length must be nonnegative")?;
        self.prove_nonnegative(
            state,
            &Linear::constant(limit(64)).sub(length.clone())?,
            "projected length must fit in a word",
        )?;
        let d = i128::from(divisor);
        let quotient = if length.terms.is_empty() {
            Linear::constant(length.constant / d)
        } else if divisor == 1 {
            length
        } else {
            let q = self.fresh(state, limit(64))?;
            let remainder = length.sub(q.clone().scale(d)?)?;
            state.interval(&remainder, 0, d - 1)?;
            q
        };
        state.capture_quotients.insert(slot, (divisor, quotient));
        Ok(())
    }

    fn capture_extent_at(
        &mut self,
        state: &mut State,
        slot: usize,
        length: Option<&Term>,
        argument: bool,
        old: bool,
    ) -> Check<Prop> {
        let captures = if argument {
            &state.capture_arguments
        } else {
            &state.captured_bytes
        };
        let captured = captures
            .get(&slot)
            .ok_or("erased byte capture is unbound")?
            .length
            .clone();
        if let Some(length) = length {
            let extent = self.proof_term(state, length, old)?;
            Ok(Prop::Compare(Comparison::Equal, captured.sub(extent)?))
        } else {
            integer_fits(&captured, 0, limit(64))
        }
    }

    fn comparison_at(
        &mut self,
        state: &mut State,
        operation: Comparison,
        left: &Term,
        right: &Term,
        old: bool,
    ) -> Check<Prop> {
        let left = self.proof_term(state, left, old)?;
        let right = self.proof_term(state, right, old)?;
        if matches!(operation, Comparison::Equal | Comparison::NotEqual)
            && left != right
            && (self.byte_values_equal(state, &left, &right)?
                || self.integer_operations_equal(state, &left, &right)?
                || self.fold_values_equal(state, &left, &right)?
                || self.ranked_values_equal(state, &left, &right)?
                || self.readonly_results_equal(state, &left, &right)?)
        {
            return Ok(Prop::Truth(operation == Comparison::Equal));
        }
        Ok(Prop::Compare(operation, left.sub(right)?))
    }

    fn assume_predicate(
        &mut self,
        mut state: State,
        predicate: &Predicate,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        if !predicate.needs_path_evaluation() {
            let prop = self.proposition_at(&mut state, predicate, old)?;
            return self.assume(state, &prop, truth);
        }
        // For an indexed comparison the signed assumption owns the
        // evaluation event. Its operands still have their own bound checks.
        if !self.prune_infeasible || !matches!(predicate, Predicate::Compare(..)) {
            self.step()?;
        }
        match predicate {
            Predicate::StableFile(local) => {
                let capability = state.place(*local)?;
                if let Some(witness) = &state.stable_file {
                    let same = witness.capability == capability;
                    if truth && !same {
                        return Err("different live stable-file scope".into());
                    }
                    return Ok(if truth == same { vec![state] } else { vec![] });
                }
                if truth {
                    let extent = self.fresh(&mut state, limit(63))?;
                    state.stable_file = Some(StableFile {
                        capability,
                        image: self.fresh_sequence(extent).sequence_view()?,
                    });
                }
                Ok(vec![state])
            }
            Predicate::SameBytes {
                destination,
                at,
                source,
                offset,
                count,
            } => {
                let range =
                    self.sequence_equality(&mut state, *destination, at, *source, offset, count)?;
                let equality = range.equality.clone();
                let mut paths =
                    self.apply_sequence_range(state, range.equality, range.bounds, truth)?;
                if !truth
                    && let (Some(path), Some(equality)) = (paths.first(), equality.as_ref())
                    && self.no_write_byte_window_holds(path, *destination, *source, equality)?
                {
                    paths.clear();
                }
                Ok(paths)
            }
            Predicate::SameAllocation {
                destination,
                source,
                element,
            } => self.apply_allocation_equality(state, *destination, *source, *element, truth),
            Predicate::SameElements {
                destination,
                source,
                element,
            } => {
                let range = self.storage_equality(&mut state, *destination, *source, *element)?;
                self.apply_sequence_range(state, range.equality, range.bounds, truth)
            }
            Predicate::SameElementsRange {
                destination,
                source,
                start,
                count,
                element,
            } => {
                let range =
                    self.storage_range(&mut state, *destination, *source, start, count, *element)?;
                self.apply_sequence_range(state, range.equality, range.bounds, truth)
            }
            Predicate::StoredElement {
                storage,
                index,
                value,
                element,
            } => self.apply_stored_element(state, *storage, index, *value, *element, truth),
            Predicate::SameElementValue {
                left,
                right,
                element,
            } => self.apply_element_value(state, *left, *right, *element, truth),
            Predicate::MappedElements(spec) => self.apply_mapped_elements(state, spec, truth),
            Predicate::Pairs(spec) => self.apply_pairs(state, spec, truth),
            Predicate::PairSum(spec) => self.apply_pair_sum(state, spec, truth),
            Predicate::LexWitness(spec) => self.apply_lex_witness(state, spec, truth, old),
            Predicate::SequencePrefix(spec) => self.apply_prefix(state, spec, truth, old),
            Predicate::RowPrefix(spec) => self.apply_row_prefix(state, spec, truth, old),
            Predicate::Quantified(claim) => self.apply_quantified_claim(state, claim, truth, old),
            Predicate::RadixFoldPair(spec) => self.apply_fold_pair(state, spec, truth, old),
            Predicate::RadixFold(spec) => self.apply_fold(state, spec, truth, old),
            Predicate::FoldPrefix(spec) => self.apply_fold_prefix(state, spec, truth, old),
            Predicate::BlockHistory(spec) => self.apply_block_history(state, spec, truth, old),
            Predicate::ComputedBytes(spec) => self.apply_computed_bytes(state, spec, truth, old),
            Predicate::BlockDigest(spec) => self.apply_block_digest(state, spec, truth, old),
            Predicate::OpaqueModel(spec) => self.apply_opaque_model(state, spec, truth, old),
            Predicate::BytePatternAbsent(spec) => self.apply_byte_pattern(state, spec, truth, old),
            Predicate::EscapedPrefix(spec) => self.apply_escaped_prefix(state, spec, truth, old),
            Predicate::ProbeIndex(spec) => self.apply_probe_index(state, spec, truth),
            Predicate::ChainIndex(spec) => self.apply_chain(state, spec, truth),
            Predicate::AllocationRejected {
                local,
                offset,
                bytes,
            } => self.apply_allocation_rejection(state, *local, *offset, bytes.as_ref(), truth),
            Predicate::ProbeVacancy(spec) => self.apply_probe_vacancy(state, spec, truth),
            Predicate::RadixFits(spec) => self.apply_radix_fit(state, spec, truth, old),
            Predicate::SameElementsExcept {
                local,
                index,
                second,
                element,
            } => self.apply_sequence_frame(state, *local, index, second.as_ref(), *element, truth),
            Predicate::ResultMatch {
                local,
                offset,
                check_tag,
                arms,
            } => {
                let tag = state.unsigned_word(state.field_word(*local, *offset, old)?, 64)?;
                let mut paths = if !truth && *check_tag {
                    // A bare nested payload retains its validity check.
                    // A record projection already selects a declared enum field.
                    let invalid = Prop::Compare(
                        Comparison::GreaterEqual,
                        tag.clone().sub(Linear::constant(arms.len() as i128))?,
                    );
                    self.assume(state.clone(), &invalid, true)?
                } else {
                    Vec::new()
                };
                for (expected, branch) in arms {
                    let equality = Prop::Compare(
                        Comparison::Equal,
                        tag.clone().sub(Linear::constant(i128::from(*expected)))?,
                    );
                    for next in self.assume(state.clone(), &equality, true)? {
                        paths.extend(self.assume_predicate(next, branch, truth, old)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            Predicate::Compare(op, left, right) => {
                let comparison = self.comparison_at(&mut state, *op, left, right, old)?;
                self.assume(state, &comparison, truth)
            }
            Predicate::BooleanTerm(term) => {
                let boolean = self.proof_boolean_term(&mut state, term, old)?;
                self.assume(state, &boolean, truth)
            }
            Predicate::Old(predicate) => self.assume_predicate(state, predicate, truth, true),
            Predicate::And(left, right) | Predicate::Or(left, right) => {
                let both = matches!(predicate, Predicate::And(..)) == truth;
                let mut paths = if both {
                    Vec::new()
                } else {
                    self.assume_predicate(state.clone(), left, truth, old)?
                };
                for next in self.assume_predicate(state, left, both == truth, old)? {
                    paths.extend(self.assume_predicate(next, right, truth, old)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            Predicate::EqualBool(left, right, equal) => {
                let mut paths = Vec::new();
                for answer in [false, true] {
                    for next in self.assume_predicate(state.clone(), left, answer, old)? {
                        paths.extend(self.assume_predicate(
                            next,
                            right,
                            if truth == *equal { answer } else { !answer },
                            old,
                        )?);
                        path_limit(&mut paths)?;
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
                // The constant arm cannot contribute to this signed assumption.
                // The other sign still checks the condition's indexed reads.
                let left_is_incompatible =
                    matches!(then_predicate.as_ref(), Predicate::Truth(value) if *value != truth);
                let right_is_incompatible =
                    matches!(else_predicate.as_ref(), Predicate::Truth(value) if *value != truth);
                for (answer, branch) in [(true, then_predicate), (false, else_predicate)] {
                    if self.prune_infeasible
                        && left_is_incompatible != right_is_incompatible
                        && (if answer {
                            left_is_incompatible
                        } else {
                            right_is_incompatible
                        })
                    {
                        continue;
                    }
                    for next in self.assume_predicate(state.clone(), condition, answer, old)? {
                        paths.extend(self.assume_predicate(next, branch, truth, old)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            _ => Err("unsupported indexed proof predicate".into()),
        }
    }

    fn apply_opaque_model(
        &mut self,
        mut state: State,
        spec: &OpaqueModelSpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        if self.function.representation_scope == Some(spec.binding) {
            let concrete = spec
                .concrete
                .as_ref()
                .ok_or("missing in-provider model refinement")?;
            return self.assume_predicate(state, concrete, assume, old);
        }

        let arguments = spec
            .arguments
            .iter()
            .map(|operand| {
                let view = match *operand {
                    OpaqueModelOperand::Owner {
                        local,
                        offset,
                        words,
                        entry,
                    } => {
                        let version = (offset..offset + words)
                            .map(
                                |index| match state.field_word(local, index, entry || old)? {
                                    Word::Unknown(_, generation) => Ok(generation),
                                    _ => Err(
                                        "opaque model owner has non-abstract representation words"
                                            .into(),
                                    ),
                                },
                            )
                            .collect::<Check<Vec<_>>>()?;
                        return Ok(OpaqueModelArgument::Owner(version));
                    }
                    OpaqueModelOperand::Scalar(slot, offset, ty) => {
                        let value = if let Some(offset) = offset {
                            state.integer_word(state.field_word(slot, offset, old)?, ty)?
                        } else {
                            state.local_at(slot, old)?.integer()?
                        };
                        return Ok(OpaqueModelArgument::Scalar(value));
                    }
                    OpaqueModelOperand::Sequence(slot) => {
                        state.local_at(slot, old)?.sequence_view()?
                    }
                    OpaqueModelOperand::Capture(slot) => {
                        if old {
                            return Err("old cannot capture a mutable ghost binding".into());
                        }
                        state
                            .capture(slot)
                            .ok_or("opaque model requires a live erased argument")?
                            .clone()
                    }
                };
                let point = state
                    .sequence_point(&view, Linear::constant(0), old)?
                    .ok_or("opaque model argument requires tracked sequence contents")?;
                Ok(OpaqueModelArgument::Sequence(point, view.length))
            })
            .collect::<Check<Vec<_>>>()?;
        let fact = OpaqueModelFact {
            binding: spec.binding,
            name: spec.name.clone(),
            arguments,
        };
        if state.opaque_models.contains(&fact) {
            return Ok(if assume { vec![state] } else { vec![] });
        }
        if assume {
            if state.opaque_models.len() == 64 {
                return Err("opaque model fact budget exhausted".into());
            }
            state.opaque_models.push(fact);
        }
        Ok(vec![state])
    }

    fn unknown_words(&mut self, count: usize) -> Vec<Word> {
        (0..count)
            .map(|_| {
                let word = Word::Unknown(Linear::symbol(self.next_symbol), self.sequence_version());
                self.next_symbol += 1;
                word
            })
            .collect()
    }

    fn allocate(&mut self, state: &mut State, words: Vec<Word>) -> Place {
        let place = Place {
            storage: self.next_storage,
            offset: 0,
            words: words.len(),
        };
        self.next_storage += 1;
        state.storage.insert(place.storage, words);
        place
    }

    fn put_local(&mut self, state: &mut State, id: usize, value: Value) -> Check<()> {
        let value = match value {
            Value::Aggregate(words) => match &state.locals[id] {
                Some(Value::Owned(place)) => {
                    let place = *place;
                    state.replace(place, words)?;
                    Value::Owned(place)
                }
                _ => Value::Owned(self.allocate(state, words)),
            },
            value => value,
        };
        state.locals[id] = Some(value);
        Ok(())
    }

    fn havoc(&mut self, state: &mut State, place: Place) -> Check<()> {
        state.replace(place, self.unknown_words(place.words))
    }

    fn pack_record_field(
        &mut self,
        state: &mut State,
        owner: Ty,
        value: Value,
        ty: Ty,
    ) -> Check<Vec<Word>> {
        if self.private_inline_owner(owner)
            && let Ty::Array {
                element: Element::Unsigned(8),
                len,
            } = ty
            && len != 0
        {
            let source = value.sequence_view()?;
            let length = Linear::constant(len as i128);
            let destination = self.fresh_sequence(length.clone()).sequence_view()?;
            let zero = Linear::constant(0);
            if let Some(source) = state.sequence_point(&source, zero.clone(), false)?
                && let Some(point) = state.sequence_point(&destination, zero, false)?
            {
                state.add_range(RangeEquality::bytes(point, source, length))?;
            }
            let width = ty
                .record_field_words()
                .ok_or("invalid proof inline field width")?;
            let mut words = self.unknown_words(width);
            words[0] = Word::Region(destination);
            return Ok(words);
        }
        self.pack_words(value, ty)
    }

    fn private_inline_owner(&self, ty: Ty) -> bool {
        let ty = ty.record_pointee().unwrap_or(ty);
        matches!(ty, Ty::Aggregate { id, .. }
            if self.program.opaque_types.get(&id).copied() == self.function.representation_scope
                && self.function.representation_scope.is_some()
                && !self.program.resource_types.contains(&id))
    }

    fn pack_words(&mut self, value: Value, ty: Ty) -> Check<Vec<Word>> {
        Ok(match (value, ty) {
            (Value::Other, Ty::Unit) => Vec::new(),
            (Value::Integer(value), Ty::Unsigned(_) | Ty::Signed(_)) => vec![Word::Integer(value)],
            (Value::Boolean(value), Ty::Bool) => vec![Word::Boolean(value)],
            (Value::Aggregate(words), Ty::Aggregate { words: width, .. })
                if words.len() == usize::from(width) =>
            {
                words
            }
            (Value::Aggregate(words), Ty::ChannelEndpoint { .. }) if words.len() == 2 => words,
            (Value::TypedStorage(storage), Ty::Storage { .. }) => {
                let length = storage.initialized.length.clone();
                let capacity = storage.capacity.clone();
                vec![
                    Word::TypedStorage(storage),
                    Word::Integer(length),
                    Word::Integer(capacity),
                ]
            }
            (Value::Sequence(region), Ty::ByteRegion) => {
                let length = region.length.clone();
                vec![Word::Region(region), Word::Integer(length)]
            }
            (Value::Sequence(_), Ty::Array { .. }) => self.unknown_words(
                ty.record_field_words()
                    .ok_or("invalid inline array layout")?,
            ),
            _ => return Err("proof cannot write this field layout".into()),
        })
    }

    fn unknown(&mut self, state: &mut State, ty: Ty) -> Check<Value> {
        Ok(match ty {
            Ty::Bool => Value::Boolean(Prop::Compare(
                Comparison::Equal,
                self.fresh(state, 1)?.sub(Linear::constant(1))?,
            )),
            Ty::Unsigned(_) | Ty::Signed(_) => Value::Integer(self.fresh_integer(state, ty)?),
            Ty::Array { len, .. } => self.fresh_sequence(Linear::constant(len as i128)),
            Ty::Storage { element } => {
                let maximum = i128::from(
                    element
                        .allocation_capacity()
                        .ok_or("invalid storage extent")?,
                );
                let length = self.fresh(state, maximum)?;
                let capacity = self.fresh(state, maximum)?;
                state.facts.push(capacity.clone().sub(length.clone())?);
                Value::TypedStorage(InitializedStorage::new(
                    self.fresh_sequence(length).sequence_view()?,
                    capacity,
                ))
            }
            Ty::Slice { .. } | Ty::ByteRegion => {
                let length = self.fresh(state, limit(64))?;
                self.fresh_sequence(length)
            }
            Ty::ChannelEndpoint { .. } => Value::Aggregate(self.unknown_words(2)),
            Ty::Aggregate { words, .. } => Value::Aggregate(self.unknown_words(usize::from(words))),
            Ty::RecordRef { words, .. } => {
                let words = self.unknown_words(usize::from(words));
                Value::Reference(self.allocate(state, words))
            }
            _ => Value::Other,
        })
    }

    fn verify_function(&mut self) -> Check<()> {
        let mut state = State {
            stable_file: None,
            prune_infeasible: self.prune_infeasible,
            prefer_strongest: self.prefer_strongest,
            locals: vec![None; self.function.locals.len()],
            counted_calls: self
                .function
                .proof
                .counted_callee
                .filter(|op| op.count_calls)
                .map(|_| Linear::constant(0)),
            call_sum: self
                .function
                .proof
                .counted_callee
                .filter(|op| op.sum.is_some())
                .map(|_| Linear::constant(0)),
            storage: BTreeMap::new(),
            entry: None,
            facts: vec![],
            frames: entry_frames(self.function),
            versions: SequenceVersions::new(),
            ranges: Vec::new(),
            stored_elements: Vec::new(),
            element_values: Vec::new(),
            captured_bytes: BTreeMap::new(),
            capture_arguments: BTreeMap::new(),
            capture_quotients: BTreeMap::new(),
            pair_changes: Vec::new(),
            pair_sums: Vec::new(),
            prefixes: Vec::new(),
            row_prefixes: Vec::new(),
            quantified: Vec::new(),
            quantified_locals: BTreeMap::new(),
            ranked_scope: None,
            ranked_sequences: BTreeMap::new(),
            observed_index_versions: BTreeSet::new(),
            folds: Vec::new(),
            fold_prefixes: Vec::new(),
            block_histories: Vec::new(),
            computed_bytes: Vec::new(),
            block_digests: Vec::new(),
            opaque_models: Vec::new(),
            escaped_prefixes: Vec::new(),
            byte_patterns: Vec::new(),
            chains: Vec::new(),
            allocation_rejections: BTreeMap::new(),
            radix_fits: Vec::new(),
        };
        for (id, ty) in self.function.locals[..self.function.parameters]
            .iter()
            .copied()
            .enumerate()
        {
            let value = self.unknown(&mut state, ty)?;
            self.put_local(&mut state, id, value)?;
        }
        state.remember_entry();
        if let Some(definition) = &self.function.proof.ranked_definition {
            return self.check_ranked_definition(state, definition);
        }
        for predicate in &self.function.proof.requires {
            if let Predicate::CaptureArgument {
                slot,
                length,
                divisor,
            } = predicate
            {
                if !state.capture_arguments.is_empty() {
                    return Err("a function may declare one erased byte argument".into());
                }
                let length = if let Some(length) = length {
                    self.proof_term(&mut state, length, false)?
                } else {
                    self.fresh(&mut state, limit(64))?
                };
                let Some(mut next) = state.add_fact(length.clone()) else {
                    return Ok(());
                };
                if next
                    .capture_arguments
                    .insert(*slot, self.fresh_sequence(length).sequence_view()?)
                    .is_some()
                {
                    return Err("each erased argument requires one byte binding".into());
                }
                state = next;
                if let Some(divisor) = divisor {
                    self.project_capture(&mut state, *slot, *divisor)?;
                }
            }
        }
        for mut state in self.assume_all(vec![state], &self.function.proof.requires)? {
            if let Some(rank) = &self.function.proof.lemma_rank {
                let value = self.proof_term(&mut state, rank, true)?;
                self.prove_nonnegative_for(
                    &state,
                    &value,
                    Code::Unestablished,
                    "model lemma rank might be negative",
                )?;
            }
            for (state, value) in self.block(&self.function.body, state)? {
                self.verify_return(state, value, self.function.proof.body_end.as_deref())?;
            }
        }
        Ok(())
    }

    fn assume_all(
        &mut self,
        mut states: Vec<State>,
        conditions: &[Predicate],
    ) -> Check<Vec<State>> {
        for condition in conditions {
            let mut next = Vec::new();
            for state in states {
                next.extend(self.assume_predicate(state, condition, true, false)?);
                path_limit(&mut next)?;
            }
            states = next;
        }
        Ok(states)
    }

    fn verify_return(
        &mut self,
        mut state: State,
        value: Value,
        exit: Option<&SourceSpan>,
    ) -> Check<()> {
        if let Some((result, condition)) = &self.function.proof.ensures {
            state.locals[*result] = Some(value);
            if let Some((slot, _, Some(divisor))) = self.function.proof.capture_result() {
                self.project_capture(&mut state, slot, divisor)?;
            }
            let message = "postcondition is not established on every return";
            if let Err(error) =
                self.require_predicate(&mut state, condition, Code::Postcondition, message)
            {
                let Some(locations) = &self.function.proof.ensures_locations else {
                    return Err(error);
                };
                if error.is_stale_evidence() {
                    return Err(error.at_postcondition(&locations.clause, exit));
                }
                if !error.is_postcondition() {
                    return Err(error);
                }
                let mut primary = &locations.clause;
                // Recheck only after rejection. Match the source's outer conjunction
                // against its elaborated tree; a model expansion is one source operand.
                let mut predicates = Vec::with_capacity(locations.conjuncts.len());
                let mut current = condition;
                for _ in 1..locations.conjuncts.len() {
                    let Predicate::And(left, right) = current else {
                        break;
                    };
                    predicates.push(right.as_ref());
                    current = left;
                }
                predicates.push(current);
                if predicates.len() == locations.conjuncts.len() {
                    for (predicate, source) in
                        predicates.into_iter().rev().zip(&locations.conjuncts)
                    {
                        if let Err(failure) = self.require_predicate(
                            &mut state,
                            predicate,
                            Code::Postcondition,
                            message,
                        ) {
                            if failure.is_postcondition() {
                                primary = source;
                            }
                            break;
                        }
                    }
                }
                return Err(error.at_postcondition(primary, exit));
            }
        }
        Ok(())
    }

    fn check_safety(&mut self, state: &State, requirement: &Linear, diagnostic: &str) -> Check<()> {
        if self.function.proof.no_trap {
            self.prove_nonnegative(state, requirement, diagnostic)?;
        }
        Ok(())
    }

    fn prove_nonnegative(&mut self, state: &State, term: &Linear, diagnostic: &str) -> Check<()> {
        self.prove_nonnegative_for(state, term, Code::Unestablished, diagnostic)
    }

    fn prove_nonnegative_for(
        &mut self,
        state: &State,
        term: &Linear,
        code: Code,
        diagnostic: &str,
    ) -> Check<()> {
        if self.cache.implies(&state.facts, term)? {
            Ok(())
        } else {
            Err(Diagnostic::new(code, diagnostic))
        }
    }

    fn require(&mut self, state: &State, prop: &Prop, diagnostic: &str) -> Check<()> {
        let rejected = self.assume(state.clone(), prop, false)?;
        self.require_impossible(rejected, Code::Unestablished, diagnostic)
    }

    fn require_predicate(
        &mut self,
        state: &mut State,
        predicate: &Predicate,
        code: Code,
        diagnostic: &str,
    ) -> Check<()> {
        if predicate.needs_path_evaluation() {
            let rejected = self.assume_predicate(state.clone(), predicate, false, false)?;
            return self.require_impossible(rejected, code, diagnostic);
        }
        let prop = self.proposition_at(state, predicate, false)?;
        let rejected = self.assume(state.clone(), &prop, false)?;
        self.require_impossible(rejected, code, diagnostic)
            .map_err(|error| {
                if matches!(code, Code::CallPrecondition) && prop.constant_value() == Some(false) {
                    error.with_reduced_false_goal()
                } else {
                    error
                }
            })
    }

    fn require_impossible(&mut self, paths: Vec<State>, code: Code, diagnostic: &str) -> Check<()> {
        let contradiction = Linear::constant(-1);
        for impossible in paths {
            // Preserve certificates that prove the original affine obligation.
            if self
                .cache
                .search_implication(&impossible.facts, &contradiction)?
            {
                continue;
            }
            let Some(impossible) = self.index_read_equalities(impossible)? else {
                continue;
            };
            if !self.cache.implies(&impossible.facts, &contradiction)? {
                return Err(Diagnostic::new(code, diagnostic));
            }
        }
        Ok(())
    }

    fn known_affine_guard(state: &State, prop: &Prop) -> Option<bool> {
        match prop {
            Prop::Compare(operation, difference) => {
                if difference.terms.is_empty() {
                    return prop.constant_value();
                }
                let mut lower: Option<i128> = None;
                let mut upper: Option<i128> = None;
                for known in &state.facts {
                    if known.terms == difference.terms {
                        if let Some(next) = difference.constant.checked_sub(known.constant) {
                            lower = Some(lower.map_or(next, |previous| previous.max(next)));
                        }
                    } else if known.terms.len() == difference.terms.len()
                        && known.terms.iter().zip(&difference.terms).all(
                            |((id, coefficient), (other, value))| {
                                id == other && coefficient.checked_add(*value) == Some(0)
                            },
                        )
                        && let Some(next) = difference.constant.checked_add(known.constant)
                    {
                        upper = Some(upper.map_or(next, |previous| previous.min(next)));
                    }
                }
                let nonnegative = lower.is_some_and(|value| value >= 0);
                let positive = lower.is_some_and(|value| value > 0);
                let nonpositive = upper.is_some_and(|value| value <= 0);
                let negative = upper.is_some_and(|value| value < 0);
                let (yes, no) = match operation {
                    Comparison::Less => (negative, nonnegative),
                    Comparison::LessEqual => (nonpositive, positive),
                    Comparison::Greater => (positive, nonpositive),
                    Comparison::GreaterEqual => (nonnegative, negative),
                    Comparison::Equal => (nonnegative && nonpositive, positive || negative),
                    Comparison::NotEqual => (positive || negative, nonnegative && nonpositive),
                };
                if yes {
                    Some(true)
                } else if no {
                    Some(false)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    // Reuse a decidable Boolean guard on the final retry. Each leaf uses
    // bounds from the same live path, without assuming either branch.
    fn known_compound_guard(state: &State, prop: &Prop, remaining: &mut usize) -> Option<bool> {
        *remaining = remaining.checked_sub(1)?;
        match prop {
            Prop::Truth(value) => Some(*value),
            Prop::And(left, right) | Prop::Or(left, right) => {
                let deciding = matches!(prop, Prop::Or(..));
                let left = Self::known_compound_guard(state, left, remaining);
                if left == Some(deciding) {
                    return left;
                }
                let right = Self::known_compound_guard(state, right, remaining);
                if right == Some(deciding) || left.is_some() {
                    right
                } else {
                    None
                }
            }
            Prop::EqualBool(left, right, equal) => {
                let left = Self::known_compound_guard(state, left, remaining)?;
                let right = Self::known_compound_guard(state, right, remaining)?;
                Some((left == right) == *equal)
            }
            Prop::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                let branch = if Self::known_compound_guard(state, condition, remaining)? {
                    then_predicate
                } else {
                    else_predicate
                };
                Self::known_compound_guard(state, branch, remaining)
            }
            Prop::Compare(..) => Self::known_affine_guard(state, prop),
            Prop::Unknown => None,
        }
    }

    fn assume(&mut self, state: State, prop: &Prop, truth: bool) -> Check<Vec<State>> {
        if self.prune_infeasible {
            let known = if self.resolve_compound_guards {
                let mut remaining = 128;
                Self::known_compound_guard(&state, prop, &mut remaining)
            } else {
                Self::known_affine_guard(&state, prop)
            };
            if let Some(known) = known {
                return Ok((known == truth).then_some(state).into_iter().collect());
            }
        }
        self.step()?;
        match prop {
            Prop::Truth(value) => Ok((*value == truth).then_some(state).into_iter().collect()),
            Prop::Unknown => Ok(vec![state]),
            Prop::Compare(op, diff) => {
                let op = if truth { *op } else { op.negate() };
                let opposite = || diff.clone().scale(-1);
                let strict = |value: Linear| value.sub(Linear::constant(1));
                let paths: Vec<_> = match op {
                    Comparison::Equal => {
                        let opposite = opposite()?;
                        vec![
                            state
                                .add_fact(diff.clone())
                                .and_then(|s| s.add_fact(opposite)),
                        ]
                    }
                    Comparison::NotEqual => vec![
                        state.clone().add_fact(strict(diff.clone())?),
                        state.add_fact(strict(opposite()?)?),
                    ],
                    Comparison::Less => vec![state.add_fact(strict(opposite()?)?)],
                    Comparison::LessEqual => vec![state.add_fact(opposite()?)],
                    Comparison::Greater => vec![state.add_fact(strict(diff.clone())?)],
                    Comparison::GreaterEqual => vec![state.add_fact(diff.clone())],
                };
                Ok(paths.into_iter().flatten().collect())
            }
            Prop::And(left, right) | Prop::Or(left, right) => {
                let need_both = matches!(prop, Prop::And(..)) == truth;
                let mut paths = if need_both {
                    Vec::new()
                } else {
                    self.assume(state.clone(), left, truth)?
                };
                for next in self.assume(state, left, if need_both { truth } else { !truth })? {
                    paths.extend(self.assume(next, right, truth)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            Prop::EqualBool(left, right, equal) => {
                let mut paths = Vec::new();
                for answer in [false, true] {
                    for next in self.assume(state.clone(), left, answer)? {
                        paths.extend(self.assume(
                            next,
                            right,
                            if truth == *equal { answer } else { !answer },
                        )?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            Prop::Conditional {
                condition,
                then_predicate,
                else_predicate,
            } => {
                let mut paths = Vec::new();
                for (test, branch) in [(true, then_predicate), (false, else_predicate)] {
                    for next in self.assume(state.clone(), condition, test)? {
                        paths.extend(self.assume(next, branch, truth)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
        }
    }

    fn block(&mut self, block: &Block, state: State) -> Check<Flow> {
        let mut paths = vec![state];
        for statement in &block.statements {
            let mut next = Vec::new();
            for state in paths {
                next.extend(self.statement(statement, state)?);
                path_limit(&mut next)?;
            }
            paths = next;
        }
        let mut results = Vec::new();
        for state in paths {
            if let Some(tail) = &block.tail {
                results.extend(self.expr(tail, state)?);
            } else {
                results.push((state, Value::Other));
            }
            path_limit(&mut results)?;
        }
        Ok(results)
    }

    fn statement(&mut self, statement: &Stmt, mut state: State) -> Check<Vec<State>> {
        self.step()?;
        let paths = match statement {
            Stmt::Set(id, value) => self
                .expr(value, state)?
                .into_iter()
                .map(|(mut state, value)| {
                    self.put_local(&mut state, *id, value)?;
                    Ok(state)
                })
                .collect::<Check<_>>()?,
            Stmt::SetField {
                local,
                offset,
                value,
            }
            | Stmt::SetBorrowedField {
                local,
                offset,
                value,
            } => {
                let ty = value.ty;
                self.expr(value, state)?
                    .into_iter()
                    .map(|(mut state, value)| {
                        let words = self.pack_record_field(
                            &mut state,
                            self.function.locals[*local],
                            value,
                            ty,
                        )?;
                        let place = state.place(*local)?.field(*offset, words.len())?;
                        state.replace(place, words)?;
                        state.record_write(*local, Prop::Truth(false));
                        Ok(state)
                    })
                    .collect::<Check<_>>()?
            }
            Stmt::Eval(value) => states(self.expr(value, state)?),
            Stmt::Store { base, index, value } => {
                let mut paths = Vec::new();
                for (state, sequence) in self.expr(base, state)? {
                    let view = sequence.sequence_view()?;
                    for (state, offset) in self.expr(index, state)? {
                        let offset = offset.integer()?;
                        let guard = view
                            .length
                            .clone()
                            .sub(offset.clone())?
                            .sub(Linear::constant(1))?;
                        self.check_safety(&state, &guard, "cannot prove store index is in bounds")?;
                        if let Some(state) = state.add_fact(guard) {
                            for (mut state, stored) in self.expr(value, state)? {
                                if value.ty.integer_bits().is_some() {
                                    self.write_sequence(
                                        &mut state,
                                        &view,
                                        offset.clone(),
                                        &stored.integer()?,
                                        value.ty,
                                    )?;
                                } else if self.tracks_records
                                    && matches!(
                                        base.ty.sequence_element(),
                                        Some(Element::Record { .. })
                                    )
                                {
                                    let words = self.pack_words(stored, value.ty)?;
                                    self.write_record_sequence(
                                        &mut state,
                                        &view,
                                        offset.clone(),
                                        words,
                                    )?;
                                } else {
                                    self.forget_sequence(&mut state, &view);
                                }
                                if let Some((local, _)) = borrows::origin(base) {
                                    state.record_write(local, Prop::Truth(false));
                                }
                                paths.push(state);
                            }
                            path_limit(&mut paths)?;
                        }
                    }
                }
                paths
            }
            Stmt::ScopeCheck(_) => vec![state],
            Stmt::Return(expression) => {
                for (state, value) in self.expr(expression, state)? {
                    self.verify_return(state, value, expression.exit_span.as_deref())?;
                }
                Vec::new()
            }
            Stmt::Assert(predicate) => {
                if let Predicate::CaptureProjection { slot, divisor } = predicate {
                    self.project_capture(&mut state, *slot, *divisor)?;
                    return Ok(vec![state]);
                }
                if let Predicate::CaptureBytes { slot, source } = predicate {
                    if state.capture_arguments.contains_key(slot) {
                        return Err("an erased argument binding is immutable".into());
                    }
                    let projection = if let ByteCapture::Alias(from) = source.as_ref() {
                        state.capture_quotients.get(from).cloned()
                    } else {
                        None
                    };
                    let view = match source.as_ref() {
                        ByteCapture::Alias(from) => state
                            .capture(*from)
                            .ok_or("erased alias requires a live capture")?
                            .clone(),
                        ByteCapture::Arbitrary(length) => {
                            let length = self.proof_term(&mut state, length, false)?;
                            self.prove_nonnegative(
                                &state,
                                &length,
                                "arbitrary byte sequence must have nonnegative length",
                            )?;
                            self.fresh_sequence(length).sequence_view()?
                        }
                        ByteCapture::Windows(parts) => {
                            self.capture_byte_windows(&mut state, parts)?
                        }
                    };
                    state.captured_bytes.insert(*slot, view);
                    if let Some(projection) = projection {
                        state.capture_quotients.insert(*slot, projection);
                    } else {
                        state.capture_quotients.remove(slot);
                    }
                    return Ok(vec![state]);
                }
                let checked = self.require_predicate(
                    &mut state,
                    predicate,
                    Code::Assertion,
                    "proof assertion is not established on every reachable path",
                );
                // Keep the affine relation of a checked equality, even if
                // aligned byte windows established it directly.
                if let Predicate::Compare(Comparison::Equal, left, right) = predicate {
                    let left = self.proof_term(&mut state, left, false)?;
                    let right = self.proof_term(&mut state, right, false)?;
                    if let Err(error) = checked
                        && !self.literal_remainder_equal(&state, &left, &right)?
                        && !self.literal_remainder_equal(&state, &right, &left)?
                    {
                        return Err(error);
                    }
                    let equality = Prop::Compare(Comparison::Equal, left.sub(right)?);
                    return self.assume(state, &equality, true);
                }
                checked?;
                if matches!(predicate, Predicate::BytePatternAbsent(spec) if spec.witness.is_some())
                {
                    return Ok(Vec::new());
                }
                return self.assume_predicate(state, predicate, true, false);
            }
            Stmt::ApplyLemma {
                requirements,
                guarantee,
                recursive_rank,
                ..
            } => {
                if let Some(next) = recursive_rank {
                    let current = self
                        .function
                        .proof
                        .lemma_rank
                        .as_ref()
                        .ok_or("recursion requires a model lemma rank")?;
                    let entry = self.proof_term(&mut state, current, true)?;
                    let next = self.proof_term(&mut state, next, false)?;
                    self.prove_nonnegative_for(
                        &state,
                        &next,
                        Code::Unestablished,
                        "recursive model lemma rank might be negative",
                    )?;
                    let strict = entry.sub(next)?.sub(Linear::constant(1))?;
                    self.prove_nonnegative_for(
                        &state,
                        &strict,
                        Code::Unestablished,
                        "recursive model lemma rank does not decrease",
                    )?;
                }
                for requirement in requirements {
                    self.require_predicate(
                        &mut state,
                        requirement,
                        Code::Assertion,
                        "model lemma requirement is not established at application",
                    )?;
                }
                return self.assume_predicate(state, guarantee, true, false);
            }
            Stmt::While {
                condition,
                body,
                proof,
            } => {
                let locations = proof.locations.as_deref();
                for (index, invariant) in proof.invariants.iter().enumerate() {
                    self.require_predicate(
                        &mut state,
                        invariant,
                        Code::LoopInvariantEntry,
                        "loop invariant is not established at entry",
                    )
                    .map_err(|error| error.at_loop(locations, LoopSite::Invariant(index)))?;
                }
                // Analyze an arbitrary loop head. Forget values a body can
                // change, preserving all immutable input and length facts.
                // Only declared captures are carried through an arbitrary loop head.
                state.captured_bytes.clear();
                state
                    .capture_quotients
                    .retain(|slot, _| state.capture_arguments.contains_key(slot));
                if state.counted_calls.is_some() {
                    state.counted_calls = Some(self.fresh_call_count(&mut state));
                }
                if state.call_sum.is_some() {
                    state.call_sum = Some(self.fresh_call_count(&mut state));
                }
                for &id in &self.function.mutable_locals {
                    if state.locals[id].is_none() {
                        continue;
                    }
                    match self.function.locals[id] {
                        Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) => {
                            state.locals[id] =
                                Some(self.unknown(&mut state, self.function.locals[id])?);
                        }
                        Ty::Aggregate { .. } => {
                            let place = state.place(id)?;
                            self.havoc(&mut state, place)?;
                        }
                        Ty::ByteRegion | Ty::Storage { .. } => {
                            state.locals[id] =
                                Some(self.unknown(&mut state, self.function.locals[id])?);
                        }
                        Ty::Array { .. } => {
                            let view = state.local(id)?.sequence_view()?;
                            self.forget_sequence(&mut state, &view);
                        }
                        _ => {}
                    }
                }
                for &id in &self.function.proof.writes {
                    state.record_write(id, Prop::Unknown);
                    match state.locals.get(id).cloned().flatten() {
                        Some(Value::Reference(place)) => self.havoc(&mut state, place)?,
                        Some(Value::Sequence(view)) => self.forget_sequence(&mut state, &view),
                        _ => {}
                    }
                }
                for invariant in &proof.invariants {
                    if let Predicate::CaptureExtent { slot, length } = invariant {
                        if state.capture_arguments.contains_key(slot) {
                            return Err(
                                "an erased argument cannot be a mutable loop capture".into()
                            );
                        }
                        let length = self.proof_term(&mut state, length, false)?;
                        let Some(mut next) = state.add_fact(length.clone()) else {
                            return Ok(Vec::new());
                        };
                        if next
                            .captured_bytes
                            .insert(*slot, self.fresh_sequence(length).sequence_view()?)
                            .is_some()
                        {
                            return Err(
                                "each loop-carried byte capture requires one extent clause".into(),
                            );
                        }
                        state = next;
                    }
                }
                let heads = self.assume_all(vec![state], &proof.invariants)?;
                let mut exits = Vec::new();
                for mut head in heads {
                    let rank = proof
                        .decreases
                        .as_ref()
                        .map(|term| self.proof_term(&mut head, term, false))
                        .transpose()
                        .map_err(|error| error.at_loop(locations, LoopSite::Decreases))?;
                    for (head, test) in self.expr(condition, head)? {
                        let test = test.boolean()?;
                        exits.extend(self.assume(head.clone(), &test, false)?);
                        path_limit(&mut exits)?;
                        for entered in self.assume(head, &test, true)? {
                            if self.function.proof.terminates
                                && rank.is_none()
                                && !self.cache.implies(&entered.facts, &Linear::constant(-1))?
                            {
                                return Err(Diagnostic::new(
                                    Code::LoopMeasureMissing,
                                    "terminating function needs a decreases clause on reachable loops",
                                ).at_loop(locations, LoopSite::Header));
                            }
                            if let Some(rank) = &rank {
                                self.prove_nonnegative_for(
                                    &entered,
                                    rank,
                                    Code::LoopMeasureNegative,
                                    "loop decreases measure can be negative",
                                )
                                .map_err(|error| error.at_loop(locations, LoopSite::Decreases))?;
                            }
                            for (mut back_edge, _) in self.block(body, entered)? {
                                for (index, invariant) in proof.invariants.iter().enumerate() {
                                    self.require_predicate(
                                        &mut back_edge,
                                        invariant,
                                        Code::LoopInvariantBack,
                                        "loop invariant is not preserved",
                                    )
                                    .map_err(|error| {
                                        error.at_loop(locations, LoopSite::Invariant(index))
                                    })?;
                                }
                                if let (Some(rank), Some(term)) = (&rank, &proof.decreases) {
                                    let new =
                                        self.proof_term(&mut back_edge, term, false).map_err(
                                            |error| error.at_loop(locations, LoopSite::Decreases),
                                        )?;
                                    let decrease =
                                        rank.clone().sub(new)?.sub(Linear::constant(1))?;
                                    self.prove_nonnegative_for(
                                        &back_edge,
                                        &decrease,
                                        Code::LoopMeasureNotDecreasing,
                                        "loop decreases measure does not strictly decrease",
                                    )
                                    .map_err(|error| {
                                        error.at_loop(locations, LoopSite::Decreases)
                                    })?;
                                }
                            }
                        }
                    }
                }
                exits
            }
        };
        Ok(paths)
    }

    fn sequence<'a>(
        &mut self,
        expressions: impl IntoIterator<Item = &'a Expr>,
        mut paths: Vec<State>,
    ) -> Check<Vec<State>> {
        for expression in expressions {
            let mut next = Vec::new();
            for state in paths {
                next.extend(states(self.expr(expression, state)?));
                path_limit(&mut next)?;
            }
            paths = next;
        }
        Ok(paths)
    }

    fn arbitrary_results(&mut self, paths: Vec<State>, ty: Ty) -> Check<Flow> {
        paths
            .into_iter()
            .map(|mut state| {
                let value = self.unknown(&mut state, ty)?;
                Ok((state, value))
            })
            .collect()
    }

    fn expr(&mut self, expression: &Expr, mut state: State) -> Check<Flow> {
        self.step()?;
        let value = match &expression.kind {
            ExprKind::Unit => Value::Other,
            ExprKind::Number(number) if expression.ty == Ty::Bool => {
                Value::Boolean(Prop::Truth(*number != 0))
            }
            ExprKind::Number(number) => Value::Integer(Linear::constant(
                expression
                    .ty
                    .decode_integer(*number)
                    .ok_or("invalid integer literal in core proof")?,
            )),
            ExprKind::Local(id) => state.local(*id)?,
            ExprKind::MoveLocal(id) => {
                let value = state.local(*id)?;
                state.locals[*id] = None;
                value
            }
            ExprKind::MoveField { local, offset } => {
                let place = state.place(*local)?.field(*offset, expression.ty.words())?;
                let words = storage_words(&state.storage, place)?.to_vec();
                state.replace(place, vec![Word::Moved; place.words])?;
                state.unpack(words, expression.ty)?
            }
            ExprKind::Consume(id) => {
                state.local(*id)?;
                state.locals[*id] = None;
                Value::Other
            }
            ExprKind::Array(elements) => {
                if self.tracks_reads
                    && let Ty::Array { element, .. } = expression.ty
                    && let Some(value) = self.observe_integer_literal_array(element.ty(), elements)
                {
                    return Ok(vec![(state, value)]);
                }
                let paths = self.sequence(elements, vec![state])?;
                return self.arbitrary_results(paths, expression.ty);
            }
            ExprKind::RepeatArray(initial) => {
                let paths = self.expr(initial, state)?;
                return paths
                    .into_iter()
                    .map(|(mut state, initial)| {
                        let value = self.unknown(&mut state, expression.ty)?;
                        if self.tracks_reads
                            && let Ty::Array {
                                element: Element::Unsigned(8),
                                ..
                            } = expression.ty
                            && let Value::Integer(initial) = initial
                            && initial.terms.is_empty()
                            && let Value::Sequence(view) = &value
                        {
                            self.record_byte_repeat(&state, view, initial)?;
                        }
                        Ok((state, value))
                    })
                    .collect();
            }
            ExprKind::Borrow(value) => {
                let paths = self.expr(value, state)?;
                if matches!(value.ty, Ty::Storage { .. }) {
                    return paths
                        .into_iter()
                        .map(|(state, value)| Ok((state, Value::Sequence(value.sequence_view()?))))
                        .collect();
                }
                return Ok(paths);
            }
            ExprKind::BorrowRecord { local, offset } => {
                let pointee = expression
                    .ty
                    .record_pointee()
                    .ok_or("proof expected a record borrow")?;
                Value::Reference(state.place(*local)?.field(*offset, pointee.words())?)
            }
            ExprKind::RecordArray { local, offset, len } => {
                let byte_array = expression.ty.sequence_element() == Some(Element::Unsigned(8));
                let view = if byte_array
                    && *len != 0
                    && self.private_inline_owner(self.function.locals[*local])
                {
                    state.inline_bytes_view(*local, *offset, *len, false)?
                } else {
                    Sequence::untracked(Linear::constant(*len as i128))
                };
                Value::Sequence(view)
            }
            ExprKind::ReadBorrowedField { local, offset }
                if matches!(expression.ty, Ty::Slice { .. }) =>
            {
                let element = expression.ty.sequence_element().unwrap();
                let ty = Ty::Storage { element };
                let place = state.place(*local)?.field(*offset, ty.words())?;
                let words = storage_words(&state.storage, place)?.to_vec();
                Value::Sequence(state.unpack(words, ty)?.sequence_view()?)
            }
            ExprKind::ReadBorrowedField { local, offset } => {
                let place = state.place(*local)?.field(*offset, expression.ty.words())?;
                let words = storage_words(&state.storage, place)?.to_vec();
                state.unpack(words, expression.ty)?
            }
            ExprKind::Len(value) => {
                return self
                    .expr(value, state)?
                    .into_iter()
                    .map(|(state, value)| Ok((state, Value::Integer(value.sequence()?))))
                    .collect();
            }
            ExprKind::Subslice { base, start, end } => {
                let mut results = Vec::new();
                for (state, sequence) in self.expr(base, state)? {
                    let view = sequence.sequence_view()?;
                    for (state, start) in self.expr(start, state)? {
                        let start = start.integer()?;
                        for (state, end) in self.expr(end, state)? {
                            let end = end.integer()?;
                            let upper = view.length.clone().sub(end.clone())?;
                            let count = end.sub(start.clone())?;
                            self.check_safety(
                                &state,
                                &upper,
                                "cannot prove slice end is in bounds",
                            )?;
                            self.check_safety(
                                &state,
                                &count,
                                "cannot prove slice start precedes end",
                            )?;
                            if let Some(state) = state
                                .add_fact(upper)
                                .and_then(|state| state.add_fact(count.clone()))
                            {
                                results
                                    .push((state, Value::Sequence(view.subview(&start, count)?)));
                                path_limit(&mut results)?;
                            }
                        }
                    }
                }
                return Ok(results);
            }
            ExprKind::Cast { value, .. } => {
                let (min, max) = expression
                    .ty
                    .integer_range()
                    .ok_or("invalid core conversion")?;
                return self
                    .expr(value, state)?
                    .into_iter()
                    .map(|(mut state, value)| {
                        let value = value.integer()?;
                        self.check_safety(
                            &state,
                            &value.clone().sub(Linear::constant(min))?,
                            "cannot prove conversion lower bound",
                        )?;
                        self.check_safety(
                            &state,
                            &Linear::constant(max).sub(value.clone())?,
                            "cannot prove conversion fits",
                        )?;
                        state.interval(&value, min, max)?;
                        Ok((state, Value::Integer(value)))
                    })
                    .collect();
            }
            ExprKind::Binary {
                op, left, right, ..
            } => {
                return self
                    .binary(*op, left, right, expression.ty, state)
                    .map_err(|error| {
                        error.at_arithmetic(expression.arithmetic_span.and_then(|(start, end)| {
                            self.function
                                .proof
                                .body_end
                                .as_ref()?
                                .within_source(start, end)
                        }))
                    });
            }
            ExprKind::Reinterpret(value) => {
                return self.reinterpret(value, expression.ty, state);
            }
            ExprKind::WrappingInteger { op, left, right } => {
                return self.wrapping_integer(*op, left, right, expression.ty, state);
            }
            ExprKind::CheckedInteger { op, target, args } => {
                return self.checked_integer(*op, *target, args, state);
            }
            ExprKind::Channel(operation) => {
                if state.stable_file.is_some() {
                    return Err("concurrent operations are outside the stable file scope".into());
                }
                return self.channel(operation, expression.ty, state);
            }
            ExprKind::AllocateStorage {
                element, capacity, ..
            } => return self.allocate_storage(*element, capacity, state),
            ExprKind::StorageExtent { local, capacity } => {
                let storage = state.local(*local)?.storage()?;
                Value::Integer(if *capacity {
                    storage.capacity
                } else {
                    storage.initialized.length
                })
            }
            ExprKind::InitializeStorage {
                local,
                element,
                value,
                return_on_full,
            } => {
                return self.initialize_storage(*local, *element, value, *return_on_full, state);
            }
            ExprKind::PopStorage { local, element } => {
                return self.pop_storage(*local, *element, state);
            }
            ExprKind::TransferStorage {
                source,
                destination,
                element,
            } => {
                return self.transfer_storage(*source, *destination, *element, state);
            }
            ExprKind::ReleaseStorage {
                owner,
                return_on_nonempty,
            } => {
                return self.release_storage(owner, *return_on_nonempty, state);
            }
            ExprKind::Call { callee, args } => {
                return self.call(
                    *callee,
                    args,
                    expression.ty,
                    state,
                    expression.call_span.as_deref(),
                    expression.erased_call,
                );
            }
            ExprKind::Index { base, index, .. } => {
                let mut results = Vec::new();
                for (state, sequence) in self.expr(base, state)? {
                    let view = sequence.sequence_view()?;
                    for (state, offset) in self.expr(index, state)? {
                        let offset = offset.integer()?;
                        let guard = view
                            .length
                            .clone()
                            .sub(offset.clone())?
                            .sub(Linear::constant(1))?;
                        self.check_safety(&state, &guard, "cannot prove read index is in bounds")?;
                        if let Some(mut state) = state.add_fact(guard) {
                            let value = if expression.ty.integer_bits().is_some() {
                                Value::Integer(self.read_sequence(
                                    &mut state,
                                    &view,
                                    offset,
                                    expression.ty,
                                    false,
                                )?)
                            } else if self.tracks_records
                                && matches!(
                                    base.ty.sequence_element(),
                                    Some(Element::Record { .. })
                                )
                            {
                                Value::Aggregate(self.read_record_sequence(
                                    &mut state,
                                    &view,
                                    offset,
                                    expression.ty,
                                    false,
                                )?)
                            } else {
                                self.unknown(&mut state, expression.ty)?
                            };
                            results.push((state, value));
                            path_limit(&mut results)?;
                        }
                    }
                }
                return Ok(results);
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let mut paths = Vec::new();
                for (state, value) in self.expr(condition, state)? {
                    let test = value.boolean()?;
                    for next in self.assume(state.clone(), &test, true)? {
                        paths.extend(self.block(then_body, next)?);
                        path_limit(&mut paths)?;
                    }
                    for next in self.assume(state, &test, false)? {
                        if let Some(other) = else_body {
                            paths.extend(self.block(other, next)?);
                        } else {
                            paths.push((next, Value::Other));
                        }
                        path_limit(&mut paths)?;
                    }
                }
                return Ok(paths);
            }
            ExprKind::MatchResult {
                value,
                success,
                success_body,
                error_body,
            } => {
                let mut paths = Vec::new();
                for (state, result) in self.expr(value, state)? {
                    match result {
                        Value::FrameSuccess(payload) => {
                            let mut state = state;
                            state.locals[*success] = Some(Value::Integer(payload));
                            paths.extend(self.block(success_body, state)?);
                        }
                        Value::FrameError => paths.extend(self.block(error_body, state)?),
                        _ => {
                            let mut yes = state.clone();
                            yes.locals[*success] =
                                Some(self.unknown(&mut yes, self.function.locals[*success])?);
                            paths.extend(self.block(success_body, yes)?);
                            paths.extend(self.block(error_body, state)?);
                        }
                    }
                    path_limit(&mut paths)?;
                }
                return Ok(paths);
            }
            ExprKind::ResultSuccess(value) => {
                return self
                    .expr(value, state)?
                    .into_iter()
                    .map(|(state, value)| Ok((state, Value::FrameSuccess(value.integer()?))))
                    .collect();
            }
            ExprKind::ResultError => Value::FrameError,
            ExprKind::Pack { tag, fields } => {
                let mut words = vec![Word::Integer(Linear::constant(0)); expression.ty.words()];
                if let Some(tag) = tag {
                    words[0] = Word::Integer(Linear::constant(i128::from(*tag)));
                }
                let mut paths = vec![(state, words)];
                for (offset, field) in fields {
                    let mut next = Vec::new();
                    for (state, words) in paths {
                        for (mut state, value) in self.expr(field, state)? {
                            let mut words = words.clone();
                            let replacement =
                                self.pack_record_field(&mut state, expression.ty, value, field.ty)?;
                            words
                                .get_mut(*offset..*offset + replacement.len())
                                .ok_or("proof field exceeds aggregate layout")?
                                .clone_from_slice(&replacement);
                            next.push((state, words));
                            path_limit(&mut next)?;
                        }
                    }
                    paths = next;
                }
                return Ok(paths
                    .into_iter()
                    .map(|(state, words)| (state, Value::Aggregate(words)))
                    .collect());
            }
            ExprKind::Project { base, offset } => {
                return self
                    .expr(base, state)?
                    .into_iter()
                    .map(|(mut state, value)| {
                        let Value::Aggregate(words) = value else {
                            return Err("proof expected an aggregate value".into());
                        };
                        let width = expression
                            .ty
                            .record_field_words()
                            .ok_or("invalid proof projection width")?;
                        let words = words
                            .get(*offset..*offset + width)
                            .ok_or("proof projection exceeds aggregate layout")?
                            .to_vec();
                        let value = state.unpack(words, expression.ty)?;
                        Ok((state, value))
                    })
                    .collect();
            }
            ExprKind::MatchTag { value, arms } => {
                let mut paths = Vec::new();
                for (state, variant) in self.expr(value, state)? {
                    let words = match variant {
                        Value::Aggregate(words) => Some(words),
                        _ => None,
                    };
                    for arm in arms {
                        let mut branch = state.clone();
                        if let Some(words) = &words {
                            let tag = branch.unsigned_word(words[0].clone(), 64)?;
                            let difference = tag.sub(Linear::constant(i128::from(arm.tag)))?;
                            let equality = difference.clone().scale(-1)?;
                            let Some(next) = branch
                                .add_fact(difference)
                                .and_then(|branch| branch.add_fact(equality))
                            else {
                                continue;
                            };
                            branch = next;
                        }
                        for &(id, offset) in &arm.bindings {
                            let ty = self.function.locals[id];
                            let value = if let Some(words) = &words {
                                branch.unpack(words[offset..offset + ty.words()].to_vec(), ty)?
                            } else {
                                self.unknown(&mut branch, ty)?
                            };
                            self.put_local(&mut branch, id, value)?;
                        }
                        paths.extend(self.block(&arm.body, branch)?);
                        path_limit(&mut paths)?;
                    }
                }
                return Ok(paths);
            }
        };
        Ok(vec![(state, value)])
    }

    fn channel_outcome(
        &mut self,
        result: Ty,
        tag: u64,
        payload: Option<(Ty, Value)>,
    ) -> Check<Value> {
        let mut words = vec![Word::Integer(Linear::constant(0)); result.words()];
        words[0] = Word::Integer(Linear::constant(i128::from(tag)));
        if let Some((ty, value)) = payload {
            let payload = self.pack_words(value, ty)?;
            words[1..1 + payload.len()].clone_from_slice(&payload);
        }
        Ok(Value::Aggregate(words))
    }

    fn channel(
        &mut self,
        operation: &ChannelOperation,
        result: Ty,
        mut state: State,
    ) -> Check<Flow> {
        let mut paths = Vec::new();
        match operation {
            ChannelOperation::Allocate {
                element,
                pair,
                error,
                capacity,
            } => {
                if self.function.proof.terminates {
                    return Err("contract proof cannot assume channel allocation completes".into());
                }
                let maximum = i128::from(
                    element
                        .channel_capacity()
                        .ok_or("invalid channel capacity")?,
                );
                for (state, requested) in self.expr(capacity, state)? {
                    let fits = Prop::Compare(
                        Comparison::LessEqual,
                        requested.integer()?.sub(Linear::constant(maximum))?,
                    );
                    for invalid in self.assume(state.clone(), &fits, false)? {
                        let value = Value::Aggregate(vec![Word::Integer(Linear::constant(
                            AllocationError::SizeOverflow as i128,
                        ))]);
                        paths.push((
                            invalid,
                            self.channel_outcome(result, 1, Some((*error, value)))?,
                        ));
                    }
                    for mut valid in self.assume(state, &fits, true)? {
                        let value = Value::Aggregate(vec![Word::Integer(Linear::constant(
                            AllocationError::OutOfMemory as i128,
                        ))]);
                        paths.push((
                            valid.clone(),
                            self.channel_outcome(result, 1, Some((*error, value)))?,
                        ));
                        let endpoints = self.unknown(&mut valid, *pair)?;
                        paths.push((
                            valid,
                            self.channel_outcome(result, 0, Some((*pair, endpoints)))?,
                        ));
                    }
                }
            }
            ChannelOperation::Send { element, value, .. } => {
                for (state, payload) in self.expr(value, state)? {
                    paths.push((state.clone(), self.channel_outcome(result, 0, None)?));
                    paths.push((
                        state.clone(),
                        self.channel_outcome(result, 1, Some((element.ty(), payload.clone())))?,
                    ));
                    paths.push((
                        state,
                        self.channel_outcome(result, 2, Some((element.ty(), payload)))?,
                    ));
                }
            }
            ChannelOperation::Receive { element, .. } => {
                let payload = self.unknown(&mut state, element.ty())?;
                paths.push((
                    state.clone(),
                    self.channel_outcome(result, 0, Some((element.ty(), payload)))?,
                ));
                paths.push((state.clone(), self.channel_outcome(result, 1, None)?));
                paths.push((state, self.channel_outcome(result, 2, None)?));
            }
            ChannelOperation::RequestClose { .. } => paths.push((state, Value::Other)),
            ChannelOperation::CloseSender(owner) => {
                for (state, _) in self.expr(owner, state)? {
                    paths.push((state, Value::Other));
                }
            }
            ChannelOperation::CloseReceiver(owner) => {
                if self.function.proof.terminates {
                    return Err("contract proof cannot assume channel reclamation completes".into());
                }
                for (state, receiver) in self.expr(owner, state)? {
                    paths.push((state.clone(), self.channel_outcome(result, 0, None)?));
                    paths.push((
                        state,
                        self.channel_outcome(result, 1, Some((owner.ty, receiver)))?,
                    ));
                }
            }
        }
        path_limit(&mut paths)?;
        Ok(paths)
    }

    // Payload identity is not affine equality. A reconstructed enum tag
    // has the same numeric value but carries no request origin.
    fn apply_allocation_rejection(
        &mut self,
        mut state: State,
        local: usize,
        offset: usize,
        extent: Option<&Term>,
        truth: bool,
    ) -> Check<Vec<State>> {
        let Word::Unknown(tag, origin) = state.field_word(local, offset, false)? else {
            return Ok(if truth { vec![] } else { vec![state] });
        };
        let requested = extent
            .map(|term| self.proof_term(&mut state, term, false))
            .transpose()?;
        if !truth {
            let Some(known) = state.allocation_rejections.get(&origin) else {
                return Ok(vec![state]);
            };
            let matching = match (&requested, known) {
                (None, _) => true,
                (Some(bytes), Some(actual)) => self.equal_index(&state, bytes, actual)?,
                _ => false,
            };
            return Ok(if matching { vec![] } else { vec![state] });
        }
        if requested.is_none() {
            state.allocation_rejections.entry(origin).or_default();
            return Ok(vec![state]);
        }
        let bytes = requested.unwrap();
        state
            .allocation_rejections
            .insert(origin, Some(bytes.clone()));
        let over = Prop::Compare(
            Comparison::Greater,
            bytes.clone().sub(Linear::constant(i64::MAX as i128))?,
        );
        let nonempty = Prop::Compare(Comparison::Greater, bytes);
        let overflow_tag = Prop::Compare(
            Comparison::Equal,
            tag.clone()
                .sub(Linear::constant(AllocationError::SizeOverflow as i128))?,
        );
        let exhausted_tag = Prop::Compare(
            Comparison::Equal,
            tag.sub(Linear::constant(AllocationError::OutOfMemory as i128))?,
        );
        let mut paths = Vec::new();
        for invalid in self.assume(state.clone(), &over, true)? {
            paths.extend(self.assume(invalid, &overflow_tag, true)?);
        }
        for valid in self.assume(state, &over, false)? {
            for nonempty in self.assume(valid, &nonempty, true)? {
                paths.extend(self.assume(nonempty, &exhausted_tag, true)?);
            }
        }
        Ok(paths)
    }

    fn allocate_storage(&mut self, element: Element, capacity: &Expr, state: State) -> Check<Flow> {
        if self.function.proof.terminates {
            return Err(
                "contract proof cannot assume host allocation completes successfully".into(),
            );
        }
        let max = i128::from(
            element
                .allocation_capacity()
                .ok_or("invalid storage allocation extent")?,
        );
        let zero = Linear::constant(0);
        let error =
            |checker: &mut Self, mut state: State, reason: AllocationError, bytes: Linear| {
                let origin = checker.sequence_version();
                state.allocation_rejections.insert(origin, Some(bytes));
                (
                    state,
                    Value::Aggregate(vec![
                        Word::Integer(Linear::constant(1)),
                        Word::Unknown(Linear::constant(reason as i128), origin),
                        Word::Integer(zero.clone()),
                        Word::Integer(zero.clone()),
                    ]),
                )
            };
        let mut paths = Vec::new();
        for (state, requested) in self.expr(capacity, state)? {
            let requested = requested.integer()?;
            let bytes = requested
                .clone()
                .scale(element.bytes().ok_or("invalid storage width")? as i128)?;
            let allowed = Prop::Compare(
                Comparison::LessEqual,
                requested.clone().sub(Linear::constant(max))?,
            );
            for too_large in self.assume(state.clone(), &allowed, false)? {
                paths.push(error(
                    self,
                    too_large,
                    AllocationError::SizeOverflow,
                    bytes.clone(),
                ));
            }
            for possible in self.assume(state, &allowed, true)? {
                let fresh = self.fresh_sequence(zero.clone()).sequence_view()?;
                paths.push((
                    possible.clone(),
                    Value::Aggregate(vec![
                        Word::Integer(zero.clone()),
                        Word::TypedStorage(InitializedStorage::new(fresh, requested.clone())),
                        Word::Integer(zero.clone()),
                        Word::Integer(requested.clone()),
                    ]),
                ));
                let nonempty = Prop::Compare(Comparison::Greater, requested.clone());
                for exhausted in self.assume(possible, &nonempty, true)? {
                    paths.push(error(
                        self,
                        exhausted,
                        AllocationError::OutOfMemory,
                        bytes.clone(),
                    ));
                }
            }
            path_limit(&mut paths)?;
        }
        Ok(paths)
    }

    fn storage_outcome(&mut self, ty: Ty, payload: Option<Value>) -> Check<Value> {
        let Some(payload) = payload else {
            return Ok(Value::Aggregate(vec![
                Word::Integer(Linear::constant(0));
                1 + ty.words()
            ]));
        };
        let mut words = vec![Word::Integer(Linear::constant(1))];
        words.extend(self.pack_words(payload, ty)?);
        Ok(Value::Aggregate(words))
    }

    fn initialize_storage(
        &mut self,
        local: usize,
        element: Element,
        value: &Expr,
        return_on_full: bool,
        state: State,
    ) -> Check<Flow> {
        let mut paths = Vec::new();
        for (state, stored) in self.expr(value, state)? {
            let storage = state.local(local)?.storage()?;
            let at = storage.initialized.length.clone();
            let space = Prop::Compare(Comparison::Less, at.clone().sub(storage.capacity.clone())?);
            for full in self.assume(state.clone(), &space, false)? {
                let result = if return_on_full {
                    self.storage_outcome(element.ty(), Some(stored.clone()))?
                } else {
                    Value::Boolean(Prop::Truth(false))
                };
                paths.push((full, result));
            }
            for mut next in self.assume(state, &space, true)? {
                let mut storage = storage.clone();
                if element.owned() {
                    self.write_initialized_owner(&mut next, &storage.initialized, at.clone())?;
                    storage.owned_elements.insert(at.clone(), stored.clone());
                } else if value.ty.integer_bits().is_some() {
                    self.write_initialized_element(
                        &mut next,
                        &storage.initialized,
                        at.clone(),
                        value.ty,
                        &stored.clone().integer()?,
                    )?;
                } else if matches!(element, Element::Record { .. }) && self.tracks_records {
                    let words = self.pack_words(stored.clone(), element.ty())?;
                    self.write_record_sequence(&mut next, &storage.initialized, at.clone(), words)?;
                } else {
                    self.forget_sequence(&mut next, &storage.initialized);
                }
                if self.function.proof.uses_stored_elements {
                    self.record_stored_element(
                        &mut next,
                        &storage.initialized,
                        &at,
                        element,
                        stored.clone(),
                    )?;
                }
                storage.initialized.length = at.clone().add(Linear::constant(1))?;
                next.locals[local] = Some(Value::TypedStorage(storage));
                let result = if return_on_full {
                    self.storage_outcome(element.ty(), None)?
                } else {
                    Value::Boolean(Prop::Truth(true))
                };
                paths.push((next, result));
            }
            path_limit(&mut paths)?;
        }
        Ok(paths)
    }

    fn pop_storage(&mut self, local: usize, element: Element, state: State) -> Check<Flow> {
        let storage = state.local(local)?.storage()?;
        let has_elements = Prop::Compare(Comparison::Greater, storage.initialized.length.clone());
        let mut paths = Vec::new();
        for empty in self.assume(state.clone(), &has_elements, false)? {
            paths.push((empty, self.storage_outcome(element.ty(), None)?));
        }
        for mut next in self.assume(state, &has_elements, true)? {
            let mut storage = storage.clone();
            let at = storage
                .initialized
                .length
                .clone()
                .sub(Linear::constant(1))?;
            let element_value = if element.owned() {
                if let Some(value) = storage.owned_elements.remove(&at) {
                    value
                } else {
                    // Without a known last index, an older tracked element may
                    // overlap it. Forget those identities before using this storage again.
                    storage.owned_elements.clear();
                    self.unknown(&mut next, element.ty())?
                }
            } else if element.ty().integer_bits().is_some() {
                Value::Integer(self.read_sequence(
                    &mut next,
                    &storage.initialized,
                    at.clone(),
                    element.ty(),
                    false,
                )?)
            } else {
                self.unknown(&mut next, element.ty())?
            };
            storage.initialized.length = at;
            next.locals[local] = Some(Value::TypedStorage(storage));
            paths.push((
                next,
                self.storage_outcome(element.ty(), Some(element_value))?,
            ));
        }
        path_limit(&mut paths)?;
        Ok(paths)
    }

    fn transfer_storage(
        &mut self,
        source: usize,
        destination: usize,
        element: Element,
        state: State,
    ) -> Check<Flow> {
        let input = state.local(source)?.storage()?;
        let target = state.local(destination)?.storage()?;
        let length = input.initialized.length.clone();
        let offset = target.initialized.length.clone();
        let total = offset.clone().add(length.clone())?;
        let fits = Prop::Compare(
            Comparison::LessEqual,
            total.clone().sub(target.capacity.clone())?,
        );
        let mut paths = Vec::new();
        for full in self.assume(state.clone(), &fits, false)? {
            paths.push((full, Value::Boolean(Prop::Truth(false))));
        }
        for mut next in self.assume(state, &fits, true)? {
            let mut input = input.clone();
            let mut target = target.clone();
            if element.owned() {
                for (index, owner) in std::mem::take(&mut input.owned_elements) {
                    target
                        .owned_elements
                        .insert(offset.clone().add(index)?, owner);
                }
            }
            self.append_storage_prefix(
                &mut next,
                &input.initialized,
                &target.initialized,
                element,
            )?;
            input.initialized.length = Linear::constant(0);
            target.initialized.length = total.clone();
            next.locals[source] = Some(Value::TypedStorage(input));
            next.locals[destination] = Some(Value::TypedStorage(target));
            paths.push((next, Value::Boolean(Prop::Truth(true))));
        }
        path_limit(&mut paths)?;
        Ok(paths)
    }

    fn release_storage(
        &mut self,
        owner: &Expr,
        return_on_nonempty: bool,
        state: State,
    ) -> Check<Flow> {
        if self.function.proof.terminates {
            return Err("contract proof cannot assume host release completes successfully".into());
        }
        let mut paths = Vec::new();
        for (state, storage) in self.expr(owner, state)? {
            if return_on_nonempty {
                let nonempty = Prop::Compare(
                    Comparison::Greater,
                    storage.clone().storage()?.initialized.length,
                );
                for retained in self.assume(state.clone(), &nonempty, true)? {
                    paths.push((
                        retained,
                        self.storage_outcome(owner.ty, Some(storage.clone()))?,
                    ));
                }
                for released in self.assume(state, &nonempty, false)? {
                    paths.push((released, self.storage_outcome(owner.ty, None)?));
                }
            } else {
                paths.push((state, Value::Other));
            }
            path_limit(&mut paths)?;
        }
        Ok(paths)
    }

    fn call(
        &mut self,
        callee: Callee,
        args: &[Expr],
        ty: Ty,
        state: State,
        span: Option<&SourceSpan>,
        erased: Option<crate::ir::ErasedCallBindings>,
    ) -> Check<Flow> {
        if state.stable_file.is_some()
            && !matches!(callee, Callee::Function(_) | Callee::External(_))
        {
            return Err("concurrent operations are outside the stable file scope".into());
        }
        let mut paths = vec![(state, Vec::new())];
        for arg in args {
            let mut next = Vec::new();
            for (state, values) in paths {
                for (state, value) in self.expr(arg, state)? {
                    let mut values = values.clone();
                    values.push(value);
                    next.push((state, values));
                    path_limit(&mut next)?;
                }
            }
            paths = next;
        }

        if matches!(
            callee,
            Callee::CancellationRequested | Callee::RequestCancellation { .. }
        ) {
            return self.arbitrary_results(paths.into_iter().map(|(state, _)| state).collect(), ty);
        }
        if let Callee::Mutex(operation) = callee {
            if operation.host_io() && self.function.proof.terminates {
                return Err("allocation and final mutex release require host progress".into());
            }
            return self.arbitrary_results(paths.into_iter().map(|(state, _)| state).collect(), ty);
        }
        let Callee::Function(index) = callee else {
            if self.function.proof.terminates {
                return Err("contract proof cannot assume host I/O completes successfully".into());
            }
            if let Callee::Spawn { worker, task } = callee {
                let input_type = self.program.functions[worker].locals[0];
                let mut outcomes = Vec::new();
                for (mut state, mut arguments) in paths {
                    let original = arguments.pop().ok_or("task input missing in proof")?;
                    let mut failure = vec![Word::Integer(Linear::constant(1))];
                    failure.extend(self.pack_words(original, input_type)?);
                    failure.resize(ty.words(), Word::Integer(Linear::constant(0)));
                    outcomes.push((state.clone(), Value::Aggregate(failure)));
                    let handle = self.unknown(&mut state, task)?;
                    let mut success = vec![Word::Integer(Linear::constant(0))];
                    success.extend(self.pack_words(handle, task)?);
                    success.resize(ty.words(), Word::Integer(Linear::constant(0)));
                    outcomes.push((state, Value::Aggregate(success)));
                    path_limit(&mut outcomes)?;
                }
                return Ok(outcomes);
            }
            if matches!(callee, Callee::Join { .. }) {
                return self
                    .arbitrary_results(paths.into_iter().map(|(state, _)| state).collect(), ty);
            }
            if let Callee::ParallelEach(worker) = callee {
                return self.parallel_contract(worker, args, paths, span);
            }
            if paths.iter().any(|(state, _)| state.stable_file.is_some()) {
                match callee {
                    Callee::External(
                        crate::host::Import::FileReadAt
                        | crate::host::Import::LinuxStableReadAt
                        | crate::host::Import::RegularFileLength,
                    ) => {
                        let mut results = Vec::new();
                        for (state, actuals) in paths {
                            let stable = state
                                .stable_file
                                .clone()
                                .ok_or("missing stable-file assumption")?;
                            results.extend(self.stable_file_host_result(
                                state, &stable, callee, &args[0], &actuals,
                            )?);
                            path_limit(&mut results)?;
                        }
                        return Ok(results);
                    }
                    Callee::External(crate::host::Import::ErrnoValue) => {}
                    _ => {
                        return Err("operation outside the stable file host boundary".into());
                    }
                }
            }
            if let Callee::External(import) = callee {
                let abi = import
                    .external_abi()
                    .ok_or("invalid core external import")?;
                if import == crate::host::Import::MemoryMap {
                    let mut results = Vec::new();
                    for (mut state, arguments) in paths {
                        let length = self.fresh(&mut state, limit(64))?;
                        let requested = arguments[0].clone().integer()?;
                        let empty = Prop::Compare(Comparison::Equal, length.clone());
                        let full = Prop::Compare(Comparison::Equal, length.clone().sub(requested)?);
                        let permitted = Prop::Or(Box::new(empty), Box::new(full));
                        for state in self.assume(state, &permitted, true)? {
                            results.push((state, self.fresh_sequence(length.clone())));
                        }
                    }
                    path_limit(&mut results)?;
                    return Ok(results);
                }
                if self.function.proof.no_trap {
                    for &(parameter, projection) in abi.projections {
                        use crate::host::Projection;
                        let extent = match projection {
                            Projection::CString if import.checked_path().is_some() => continue,
                            Projection::CString => {
                                return Err(
                                    "cannot prove a C string host adapter has a terminal NUL"
                                        .into(),
                                );
                            }
                            Projection::FixedSlice(extent)
                            | Projection::ExactSliceExtent(extent) => extent,
                            Projection::VariadicWord => continue,
                        };
                        for (state, values) in &paths {
                            let actual = values[parameter].clone().sequence()?;
                            let delta = actual.sub(Linear::constant(extent as i128))?;
                            self.require(
                                state,
                                &Prop::Compare(Comparison::Equal, delta),
                                "cannot prove the audited host argument extent",
                            )?;
                        }
                    }
                }
                for &id in abi.writes {
                    for (state, arguments) in &mut paths {
                        if let Some((local, _)) = borrows::origin(&args[id]) {
                            state.record_write(local, Prop::Unknown);
                        }
                        if let Value::Sequence(view) = &arguments[id] {
                            self.forget_sequence(state, view);
                        }
                    }
                }
            } else if self.function.proof.no_trap {
                return Err("contract proof cannot assume host byte I/O succeeds".into());
            }
            return self.arbitrary_results(paths.into_iter().map(|(state, _)| state).collect(), ty);
        };
        let origins: Vec<_> = args
            .iter()
            .map(|arg| borrows::origin(arg).map(|(local, _)| local))
            .collect();
        let accounting = self
            .function
            .proof
            .counted_callee
            .filter(|operation| operation.target == index);
        if accounting.is_some_and(|operation| operation.count_calls) {
            for (state, _) in &mut paths {
                let count = state
                    .counted_calls
                    .take()
                    .ok_or("call count is unavailable")?;
                state.counted_calls = Some(count.add(Linear::constant(1))?);
            }
        }
        let mut returns = self.call_contract(index, &origins, ty, paths, span, erased)?;
        if let Some(kind) = accounting.and_then(|operation| operation.sum) {
            for (state, result) in &mut returns {
                let weight = match kind {
                    CallSum::Returns => result.clone().integer()?,
                    CallSum::CapturedLengths => {
                        let slot = erased.and_then(|bindings| bindings.result);
                        slot.and_then(|slot| state.captured_bytes.get(&slot))
                            .ok_or("captured result extent is unavailable")?
                            .length
                            .clone()
                    }
                };
                let sum = state.call_sum.take().ok_or("call sum is unavailable")?;
                state.call_sum = Some(sum.add(weight)?);
            }
        }
        Ok(returns)
    }

    // The premise identifies the live regular descriptor projected from
    // field zero of this provider's immutable opaque borrow. The bytes
    // and extent stay fixed for the scoped lifetime.
    fn stable_file_host_result(
        &mut self,
        mut state: State,
        stable: &StableFile,
        callee: Callee,
        descriptor: &Expr,
        actuals: &[Value],
    ) -> Check<Flow> {
        let ExprKind::ReadBorrowedField { local, offset: 0 } = descriptor.kind else {
            return Err("audited call must project the descriptor from the same live file".into());
        };
        let Ty::RecordRef {
            id, mutable: false, ..
        } = self.function.locals[local]
        else {
            return Err("stable_file requires the selected provider representation".into());
        };
        if descriptor.ty != Ty::Unsigned(32)
            || self.function.representation_scope.is_none()
            || self.program.opaque_types.get(&id).copied() != self.function.representation_scope
            || state.place(local)? != stable.capability
        {
            return Err("audited call must use the descriptor of the same live file".into());
        }
        let bad = Value::Integer(Linear::constant(u64::MAX as i128));
        if matches!(
            callee,
            Callee::External(crate::host::Import::RegularFileLength)
        ) {
            return Ok(vec![
                (state.clone(), bad),
                (state, Value::Integer(stable.image.length.clone())),
            ]);
        }
        let output = actuals[1].clone().sequence_view()?;
        let at = actuals[2].clone().integer()?;
        let available = stable.image.length.clone().sub(at.clone())?;
        self.require(
            &state,
            &Prop::Compare(Comparison::GreaterEqual, available.clone()),
            "position exceeds the admitted stable-file extent",
        )?;
        let signed_end = at.clone().add(output.length.clone())?;
        self.require(
            &state,
            &Prop::Compare(
                Comparison::GreaterEqual,
                Linear::constant(i64::MAX as i128).sub(signed_end)?,
            ),
            "pread offer exceeds its audited signed extent",
        )?;
        self.write_sequence_window(&mut state, &output)?;
        let mut results = vec![(state.clone(), bad)];
        let eof = Prop::Or(
            Box::new(Prop::Compare(Comparison::Equal, available.clone())),
            Box::new(Prop::Compare(Comparison::Equal, output.length.clone())),
        );
        for terminal in self.assume(state.clone(), &eof, true)? {
            results.push((terminal, Value::Integer(Linear::constant(0))));
        }
        let count = self.fresh(&mut state, limit(63))?;
        let bounds = [
            count.clone().sub(Linear::constant(1))?,
            output.length.clone().sub(count.clone())?,
            available.sub(count.clone())?,
        ];
        for bound in bounds {
            let Some(bounded) = state.add_fact(bound) else {
                return Ok(results);
            };
            state = bounded;
        }
        let destination = state
            .sequence_point(&output, Linear::constant(0), false)?
            .ok_or("pread requires a tracked output sequence")?;
        let source = state
            .sequence_point(&stable.image, at, false)?
            .ok_or("stable-file image sequence is not tracked")?;
        state.add_range(RangeEquality::bytes(destination, source, count.clone()))?;
        results.push((state, Value::Integer(count)));
        Ok(results)
    }

    fn parallel_contract(
        &mut self,
        worker: usize,
        args: &[Expr],
        paths: Vec<(State, Vec<Value>)>,
        span: Option<&SourceSpan>,
    ) -> Check<Flow> {
        let proof = &self.program.functions[worker].proof;
        if proof.capture_result().is_some()
            || proof
                .requires
                .iter()
                .any(|predicate| matches!(predicate, Predicate::CaptureArgument { .. }))
        {
            return Err("parallel workers require a runtime-only signature".into());
        }
        let origins: Vec<_> = args
            .iter()
            .map(|arg| borrows::origin(arg).map(|(local, _)| local))
            .collect();
        let mut results = Vec::new();
        for (state, views) in paths {
            // Operand evaluation precedes pthread_create. A failed create
            // leaves those evaluated loans exactly as they were.
            results.push((state.clone(), Value::Boolean(Prop::Truth(false))));
            let mut joined = vec![(state, Value::Other)];
            for side in 0..2 {
                let mut actual = vec![views[side].clone()];
                let mut roots = vec![origins[side]];
                if let Some(shared) = views.get(2) {
                    actual.push(shared.clone());
                    roots.push(origins[2]);
                }
                // The exclusive views and the shared read loan were checked
                // for disjointness. The first application cannot change any
                // input to the second, so both old() views denote the same
                // pre-launch contents on their respective input ranges.
                let inputs = joined
                    .into_iter()
                    .map(|(state, _)| (state, actual.clone()))
                    .collect();
                joined = self.call_contract(worker, &roots, Ty::Unit, inputs, span, None)?;
            }
            results.extend(
                joined
                    .into_iter()
                    .map(|(state, _)| (state, Value::Boolean(Prop::Truth(true)))),
            );
            path_limit(&mut results)?;
        }
        Ok(results)
    }

    fn call_contract(
        &mut self,
        index: usize,
        origins: &[Option<usize>],
        ty: Ty,
        paths: Vec<(State, Vec<Value>)>,
        span: Option<&SourceSpan>,
        erased: Option<crate::ir::ErasedCallBindings>,
    ) -> Check<Flow> {
        let function = &self.program.functions[index];
        let route = erased.unwrap_or_default();
        let argument = function
            .proof
            .requires
            .iter()
            .any(|predicate| matches!(predicate, Predicate::CaptureArgument { .. }));
        if route.argument.is_some() != argument
            || route.result.is_some() != function.proof.capture_result().is_some()
        {
            return Err(Diagnostic::new(
                Code::CallPrecondition,
                "the direct call must bind each declared erased input and result",
            )
            .at_call(span, None, &[]));
        }
        if self.function.proof.terminates && !function.proof.terminates {
            return Err(format!(
                "terminating function calls {} without a termination claim",
                function.name
            )
            .into());
        }
        if self.function.proof.no_trap && !function.proof.no_trap {
            return Err(format!(
                "contract function calls {} without a safety claim",
                function.name
            )
            .into());
        }
        let mut results = Vec::new();
        for (mut state, values) in paths {
            if state.stable_file.is_some()
                && (function.host_io || function.proof.stream_io)
                && !function
                    .proof
                    .requires
                    .iter()
                    .any(|p| matches!(p, Predicate::StableFile(_)))
            {
                return Err("host call does not accept the stable-file lifetime premise".into());
            }
            let mut callee_state = State {
                stable_file: state.stable_file.clone(),
                prune_infeasible: self.prune_infeasible,
                prefer_strongest: self.prefer_strongest,
                locals: vec![None; function.locals.len()],
                counted_calls: function
                    .proof
                    .counted_callee
                    .filter(|op| op.count_calls)
                    .map(|_| Linear::constant(0)),
                call_sum: function
                    .proof
                    .counted_callee
                    .filter(|op| op.sum.is_some())
                    .map(|_| Linear::constant(0)),
                storage: state.storage.clone(),
                entry: None,
                facts: state.facts.clone(),
                frames: entry_frames(function),
                versions: state.versions.clone(),
                ranges: state.ranges.clone(),
                stored_elements: state.stored_elements.clone(),
                element_values: state.element_values.clone(),
                captured_bytes: BTreeMap::new(),
                capture_arguments: BTreeMap::new(),
                capture_quotients: BTreeMap::new(),
                pair_changes: state.pair_changes.clone(),
                pair_sums: state.pair_sums.clone(),
                prefixes: state.prefixes.clone(),
                row_prefixes: state.row_prefixes.clone(),
                quantified: state.quantified.clone(),
                quantified_locals: BTreeMap::new(),
                ranked_scope: None,
                ranked_sequences: BTreeMap::new(),
                observed_index_versions: state.observed_index_versions.clone(),
                folds: state.folds.clone(),
                fold_prefixes: state.fold_prefixes.clone(),
                block_histories: state.block_histories.clone(),
                computed_bytes: state.computed_bytes.clone(),
                block_digests: state.block_digests.clone(),
                opaque_models: state.opaque_models.clone(),
                escaped_prefixes: state.escaped_prefixes.clone(),
                byte_patterns: state.byte_patterns.clone(),
                chains: state.chains.clone(),
                allocation_rejections: state.allocation_rejections.clone(),
                radix_fits: state.radix_fits.clone(),
            };
            for (id, value) in values.into_iter().enumerate() {
                callee_state.locals[id] = Some(value);
            }
            callee_state.remember_entry();
            for requirement in &function.proof.requires {
                if let Predicate::CaptureArgument { slot, divisor, .. } = requirement
                    && let Some(view) = route.argument.and_then(|source| state.capture(source))
                {
                    callee_state.capture_arguments.insert(*slot, view.clone());
                    if let Some(divisor) = divisor {
                        self.project_capture(&mut callee_state, *slot, *divisor)?;
                    }
                }
            }
            for (index, requirement) in function.proof.requires.iter().enumerate() {
                self.require_predicate(
                    &mut callee_state,
                    requirement,
                    Code::CallPrecondition,
                    &format!("precondition of {} is not established", function.name),
                )
                .map_err(|error| {
                    let declaration = function
                        .proof
                        .requirement_spans
                        .as_deref()
                        .and_then(|requirements| requirements.get(index));
                    error.at_call(span, declaration, &state.facts)
                })?;
            }
            state.facts = callee_state.facts.clone();
            state.observed_index_versions = callee_state.observed_index_versions.clone();
            for &id in &function.proof.writes {
                let preserved = if function
                    .proof
                    .ensures
                    .as_ref()
                    .is_some_and(|(_, predicate)| predicate.refers_to_frame(id))
                {
                    self.unknown(&mut state, Ty::Bool)?.boolean()?
                } else {
                    Prop::Unknown
                };
                callee_state.frames.insert(id, preserved.clone());
                if let Some(local) = origins[id] {
                    state.record_write(local, preserved);
                }
                match callee_state.locals.get(id).cloned().flatten() {
                    Some(Value::Reference(place)) => self.havoc(&mut state, place)?,
                    Some(Value::Sequence(view)) => {
                        let subview = origins[id]
                            .and_then(|local| state.local(local).ok())
                            .and_then(|parent| parent.sequence_view().ok())
                            .is_some_and(|parent| parent != view);
                        if !subview
                            || !self.publish_subview_summary(
                                &mut state,
                                &mut callee_state,
                                function,
                                id,
                                &view,
                            )?
                        {
                            self.write_sequence_window(&mut state, &view)?;
                        }
                    }
                    _ => {}
                }
            }
            callee_state.storage = state.storage.clone();
            callee_state.versions = state.versions.clone();
            callee_state.ranges = state.ranges.clone();
            callee_state.prefixes = state.prefixes.clone();
            callee_state.row_prefixes = state.row_prefixes.clone();
            callee_state.observed_index_versions = state.observed_index_versions.clone();
            callee_state.folds = state.folds.clone();
            callee_state.fold_prefixes = state.fold_prefixes.clone();
            callee_state.block_histories = state.block_histories.clone();
            callee_state.escaped_prefixes = state.escaped_prefixes.clone();
            callee_state.byte_patterns = state.byte_patterns.clone();
            callee_state.radix_fits = state.radix_fits.clone();
            // A read-only comparator can return its exact symbolic order
            // directly. Splitting a fresh Boolean against that same order
            // would duplicate every later branch on the comparison.
            if ty == Ty::Bool
                && function.proof.writes.is_empty()
                && let Some((slot, guarantee)) = &function.proof.ensures
                && let Some(comparison) = lex_rank::exact_lex_bool(*slot, guarantee)
            {
                let order = self.proposition_at(&mut callee_state, comparison, false)?;
                state.facts = callee_state.facts;
                state.observed_index_versions = callee_state.observed_index_versions;
                results.push((state, Value::Boolean(order)));
                path_limit(&mut results)?;
                continue;
            }
            if let Some(threshold) = function.proof.frame_threshold {
                let len = callee_state.local(0)?.sequence()?;
                let test = Prop::Compare(
                    Comparison::Less,
                    len.sub(Linear::constant(i128::from(threshold)))?,
                );
                for error in self.assume(state.clone(), &test, true)? {
                    results.push((error, Value::FrameError));
                }
                for mut success in self.assume(state, &test, false)? {
                    let length = self.fresh(&mut success, limit(16))?;
                    results.push((success, Value::FrameSuccess(length)));
                }
                path_limit(&mut results)?;
                continue;
            }
            let result = if let Some(parameter) = function.borrowed_result {
                // The lifetime check establishes a subview of this input.
                // Keep its extent bound without assuming any content or offset.
                let input_length = callee_state.local(parameter)?.sequence()?;
                let length = self.fresh(&mut state, limit(64))?;
                state.facts.push(input_length.sub(length.clone())?);
                Value::Sequence(Sequence::untracked(length))
            } else {
                self.unknown(&mut state, ty)?
            };
            if self.function.proof.uses_mapped_elements
                && let Value::Integer(result) = &result
                && mapped::scalar_operation(function)
            {
                let args = (0..function.parameters)
                    .map(|slot| callee_state.local(slot)?.integer())
                    .collect::<Check<_>>()?;
                self.scalar_calls.insert(
                    result.clone(),
                    ScalarCall {
                        function: index,
                        args,
                    },
                );
            }
            self.remember_readonly_call(index, &callee_state, &result)?;
            self.remember_mutable_sequence_call(index, &callee_state)?;
            self.remember_computed_bytes(index, &mut callee_state)?;
            state.computed_bytes = callee_state.computed_bytes.clone();
            if let Some((slot, condition)) = &function.proof.ensures {
                callee_state.locals[*slot] = Some(result.clone());
                callee_state.facts = state.facts.clone();
                if callee_state.counted_calls.is_some() {
                    // The checked postcondition constrains an independent callee count.
                    callee_state.counted_calls = Some(self.fresh_call_count(&mut callee_state));
                }
                if callee_state.call_sum.is_some() {
                    callee_state.call_sum = Some(self.fresh_call_count(&mut callee_state));
                }
                let capture_result = if let Some((slot, length, divisor)) =
                    function.proof.capture_result()
                {
                    let output = route.result.ok_or("missing erased result binding")?;
                    if state.capture_arguments.contains_key(&output)
                        || callee_state.capture_arguments.contains_key(&slot)
                    {
                        return Err("an erased result cannot overwrite an erased argument".into());
                    }
                    let length = if let Some(length) = length {
                        self.proof_term(&mut callee_state, length, false)?
                    } else {
                        self.fresh(&mut callee_state, limit(64))?
                    };
                    let Some(mut next) = callee_state.add_fact(length.clone()) else {
                        continue;
                    };
                    let view = self.fresh_sequence(length).sequence_view()?;
                    next.captured_bytes.insert(slot, view.clone());
                    callee_state = next;
                    if let Some(divisor) = divisor {
                        self.project_capture(&mut callee_state, slot, divisor)?;
                    }
                    Some((output, slot, view))
                } else {
                    None
                };
                for assumed in self.assume_predicate(callee_state, condition, true, false)? {
                    let mut output = state.clone();
                    if let Some((destination, source, view)) = &capture_result {
                        output.captured_bytes.insert(*destination, view.clone());
                        if let Some(quotient) = assumed.capture_quotients.get(source) {
                            output
                                .capture_quotients
                                .insert(*destination, quotient.clone());
                        } else {
                            output.capture_quotients.remove(destination);
                        }
                    }
                    output.facts = assumed.facts;
                    output.ranges = assumed.ranges;
                    output.stored_elements = assumed.stored_elements;
                    output.element_values = assumed.element_values;
                    output.pair_changes = assumed.pair_changes;
                    output.pair_sums = assumed.pair_sums;
                    output.prefixes = assumed.prefixes;
                    output.row_prefixes = assumed.row_prefixes;
                    output.quantified = assumed.quantified;
                    output.observed_index_versions = assumed.observed_index_versions;
                    output.folds = assumed.folds;
                    output.fold_prefixes = assumed.fold_prefixes;
                    output.block_histories = assumed.block_histories;
                    output.computed_bytes = assumed.computed_bytes;
                    output.block_digests = assumed.block_digests;
                    output.opaque_models = assumed.opaque_models;
                    output.escaped_prefixes = assumed.escaped_prefixes;
                    output.byte_patterns = assumed.byte_patterns;
                    output.chains = assumed.chains;
                    output.allocation_rejections = assumed.allocation_rejections;
                    output.radix_fits = assumed.radix_fits;
                    results.push((output, result.clone()));
                    path_limit(&mut results)?;
                }
            } else {
                results.push((state, result));
                path_limit(&mut results)?;
            }
        }
        Ok(results)
    }

    fn reinterpret(&mut self, value: &Expr, target: Ty, state: State) -> Check<Flow> {
        if value.ty == target {
            return self.expr(value, state);
        }
        let bits = target
            .integer_bits()
            .ok_or("invalid proof reinterpretation")?;
        let signed_to_unsigned = matches!(value.ty, Ty::Signed(_));
        let midpoint = if signed_to_unsigned {
            0
        } else {
            1_i128 << (bits - 1)
        };
        let modulus = 1_i128 << bits;
        let mut outcomes = Vec::new();
        for (state, input) in self.expr(value, state)? {
            let input = input.integer()?;
            let upper_half = Prop::Compare(
                Comparison::GreaterEqual,
                input.clone().sub(Linear::constant(midpoint))?,
            );
            for high in [false, true] {
                let delta = match (signed_to_unsigned, high) {
                    (true, false) => modulus,
                    (false, true) => -modulus,
                    _ => 0,
                };
                let output = input.clone().add(Linear::constant(delta))?;
                for state in self.assume(state.clone(), &upper_half, high)? {
                    outcomes.push((state, Value::Integer(output.clone())));
                    path_limit(&mut outcomes)?;
                }
            }
        }
        Ok(outcomes)
    }

    fn wrapping_integer(
        &mut self,
        op: Binary,
        left: &Expr,
        right: &Expr,
        ty: Ty,
        state: State,
    ) -> Check<Flow> {
        let (min, max) = ty.integer_range().ok_or("invalid wrapping integer type")?;
        let modulus = max - min + 1;
        let mut outcomes = Vec::new();
        for (state, left) in self.expr(left, state)? {
            let left = left.integer()?;
            for (mut state, right) in self.expr(right, state)? {
                let right = right.integer()?;
                if left.terms.is_empty() && right.terms.is_empty() {
                    let bits = ty.integer_bits().unwrap();
                    let raw = match op {
                        Binary::Add => left.constant.wrapping_add(right.constant),
                        Binary::Subtract => left.constant.wrapping_sub(right.constant),
                        Binary::Multiply => left.constant.wrapping_mul(right.constant),
                        _ => return Err("invalid wrapping operation in proof".into()),
                    };
                    let masked = raw as u64 & (u64::MAX >> (64 - bits));
                    let exact = ty.decode_integer(masked).unwrap();
                    outcomes.push((state, Value::Integer(Linear::constant(exact))));
                } else if matches!(op, Binary::Add | Binary::Subtract) {
                    let mathematical = if op == Binary::Add {
                        left.clone().add(right)?
                    } else {
                        left.clone().sub(right)?
                    };
                    for delta in [-modulus, 0, modulus] {
                        let value = mathematical.clone().add(Linear::constant(delta))?;
                        let fits = integer_fits(&value, min, max)?;
                        for state in self.assume(state.clone(), &fits, true)? {
                            outcomes.push((state, Value::Integer(value.clone())));
                            path_limit(&mut outcomes)?;
                        }
                    }
                } else {
                    let result = if let (Binary::Multiply, Ty::Unsigned(width)) = (op, ty) {
                        self.symbolic_integer_operation(&mut state, op, width, left.clone(), right)?
                    } else {
                        self.unknown(&mut state, ty)?
                    };
                    outcomes.push((state, result));
                }
                path_limit(&mut outcomes)?;
            }
        }
        Ok(outcomes)
    }

    fn checked_integer(
        &mut self,
        op: CheckedOperation,
        target: Ty,
        args: &[Expr],
        state: State,
    ) -> Check<Flow> {
        let mut outcomes = Vec::new();
        let first = args.first().ok_or("missing checked proof operand")?;
        for (state, left) in self.expr(first, state)? {
            let left = left.integer()?;
            match op {
                CheckedOperation::Convert => outcomes.extend(self.checked_result(
                    state,
                    Some(left),
                    target,
                    ArithmeticError::ConversionOutOfRange,
                )?),
                CheckedOperation::Binary(op) => {
                    let right = args.get(1).ok_or("missing checked proof operand")?;
                    for (state, right) in self.expr(right, state)? {
                        let right = right.integer()?;
                        let answer = match op {
                            Binary::Add => Some(left.clone().add(right)?),
                            Binary::Subtract => Some(left.clone().sub(right)?),
                            Binary::Multiply if left.terms.is_empty() && right.terms.is_empty() => {
                                let Some(product) = left.constant.checked_mul(right.constant)
                                else {
                                    outcomes.push((
                                        state,
                                        arithmetic_failure(ArithmeticError::Overflow),
                                    ));
                                    path_limit(&mut outcomes)?;
                                    continue;
                                };
                                Some(Linear::constant(product))
                            }
                            Binary::Multiply => product(left.clone(), right).unwrap_or(None),
                            Binary::Divide | Binary::Modulo => {
                                outcomes.extend(self.checked_division(
                                    state,
                                    op,
                                    left.clone(),
                                    right,
                                    target,
                                )?);
                                continue;
                            }
                            _ => return Err("invalid checked proof operation".into()),
                        };
                        outcomes.extend(self.checked_result(
                            state,
                            answer,
                            target,
                            ArithmeticError::Overflow,
                        )?);
                        path_limit(&mut outcomes)?;
                    }
                }
            }
            path_limit(&mut outcomes)?;
        }
        Ok(outcomes)
    }

    fn checked_result(
        &mut self,
        mut state: State,
        mathematical: Option<Linear>,
        target: Ty,
        error: ArithmeticError,
    ) -> Check<Flow> {
        let Some(value) = mathematical else {
            let value = self.fresh_integer(&mut state, target)?;
            return Ok(vec![
                (state.clone(), arithmetic_failure(error)),
                (state, arithmetic_success(value)),
            ]);
        };
        let (min, max) = target.integer_range().ok_or("invalid checked proof type")?;
        let fits = integer_fits(&value, min, max)?;
        let mut paths = Vec::new();
        for success in [true, false] {
            for state in self.assume(state.clone(), &fits, success)? {
                let outcome = if success {
                    arithmetic_success(value.clone())
                } else {
                    arithmetic_failure(error)
                };
                paths.push((state, outcome));
                path_limit(&mut paths)?;
            }
        }
        Ok(paths)
    }

    fn checked_division(
        &mut self,
        state: State,
        op: Binary,
        left: Linear,
        right: Linear,
        target: Ty,
    ) -> Check<Flow> {
        let (min, max) = target
            .integer_range()
            .ok_or("invalid checked division type")?;
        let is_zero = Prop::Compare(Comparison::Equal, right.clone());
        let mut outcomes: Flow = self
            .assume(state.clone(), &is_zero, true)?
            .into_iter()
            .map(|state| (state, arithmetic_failure(ArithmeticError::DivisionByZero)))
            .collect();
        for state in self.assume(state, &is_zero, false)? {
            let safe = if op == Binary::Divide && matches!(target, Ty::Signed(_)) {
                let overflow = Prop::And(
                    Box::new(Prop::Compare(
                        Comparison::Equal,
                        left.clone().sub(Linear::constant(min))?,
                    )),
                    Box::new(Prop::Compare(
                        Comparison::Equal,
                        right.clone().add(Linear::constant(1))?,
                    )),
                );
                outcomes.extend(
                    self.assume(state.clone(), &overflow, true)?
                        .into_iter()
                        .map(|state| (state, arithmetic_failure(ArithmeticError::Overflow))),
                );
                self.assume(state, &overflow, false)?
            } else {
                vec![state]
            };
            for mut state in safe {
                let result = if left.terms.is_empty() && right.terms.is_empty() {
                    let exact = if op == Binary::Divide {
                        left.constant.checked_div_euclid(right.constant)
                    } else {
                        left.constant.checked_rem_euclid(right.constant)
                    }
                    .ok_or("invalid constant proof of a checked division")?;
                    Linear::constant(exact)
                } else if op == Binary::Modulo {
                    self.fresh(&mut state, max)?
                } else {
                    self.fresh_integer(&mut state, target)?
                };
                outcomes.push((state, arithmetic_success(result)));
                path_limit(&mut outcomes)?;
            }
        }
        Ok(outcomes)
    }

    fn binary(
        &mut self,
        op: Binary,
        left: &Expr,
        right: &Expr,
        ty: Ty,
        state: State,
    ) -> Check<Flow> {
        let mut paths = Vec::new();
        for (state, left) in self.expr(left, state)? {
            if matches!(op, Binary::And | Binary::Or) {
                let test = left.boolean()?;
                let evaluate = op == Binary::And;
                for state in self.assume(state.clone(), &test, !evaluate)? {
                    paths.push((state, Value::Boolean(Prop::Truth(!evaluate))));
                }
                for state in self.assume(state, &test, evaluate)? {
                    paths.extend(self.expr(right, state)?);
                    path_limit(&mut paths)?;
                }
            } else {
                for (mut state, right) in self.expr(right, state)? {
                    if op == Binary::Modulo
                        && let Some(residues) = exact_modulo(&state, &left, &right)?
                    {
                        paths.extend(residues);
                    } else {
                        let value = self.binary_value(op, left.clone(), right, ty, &mut state)?;
                        paths.push((state, value));
                    }
                    path_limit(&mut paths)?;
                }
            }
        }
        path_limit(&mut paths)?;
        Ok(paths)
    }

    fn binary_value(
        &mut self,
        op: Binary,
        left: Value,
        right: Value,
        ty: Ty,
        state: &mut State,
    ) -> Check<Value> {
        let comparison = match op {
            Binary::Equal => Some(Comparison::Equal),
            Binary::NotEqual => Some(Comparison::NotEqual),
            Binary::Less => Some(Comparison::Less),
            Binary::LessEqual => Some(Comparison::LessEqual),
            Binary::Greater => Some(Comparison::Greater),
            Binary::GreaterEqual => Some(Comparison::GreaterEqual),
            _ => None,
        };
        if let Some(op) = comparison {
            return Ok(Value::Boolean(match (left, right) {
                (Value::Boolean(left), Value::Boolean(right)) => {
                    Prop::EqualBool(Box::new(left), Box::new(right), op == Comparison::Equal)
                }
                (left, right) => {
                    Prop::Compare(op, left.comparison_word()?.sub(right.comparison_word()?)?)
                }
            }));
        }
        let left = left.integer()?;
        let right = right.integer()?;
        if op.bitwise() {
            let bits = ty
                .integer_bits()
                .ok_or("bit operation requires an integer")?;
            if op.shifts() {
                let bound = Linear::constant(i128::from(bits - 1)).sub(right.clone())?;
                self.check_safety(
                    state,
                    &bound,
                    "cannot prove shift count is less than the width",
                )?;
            }
            if left.terms.is_empty() && right.terms.is_empty() {
                let mask = u64::MAX >> (64 - bits);
                let left_raw = (left.constant as u64) & mask;
                let right_raw = if op.shifts() {
                    right.constant as u64
                } else {
                    (right.constant as u64) & mask
                };
                let result = if op == Binary::ShiftRight && matches!(ty, Ty::Signed(_)) {
                    (right.constant < i128::from(bits))
                        .then(|| ((left.constant >> right.constant) as u64) & mask)
                } else {
                    op.bits(left_raw, right_raw, bits)
                };
                if let Some(result) = result {
                    return Ok(Value::Integer(Linear::constant(
                        ty.decode_integer(result)
                            .ok_or("invalid proof bit result")?,
                    )));
                }
            }
            if let Ty::Unsigned(width) = ty {
                return self.symbolic_integer_operation(state, op, width, left, right);
            }
            return self.unknown(state, ty);
        }
        let result = match op {
            Binary::Add => Some(left.add(right)?),
            Binary::Subtract => Some(left.sub(right)?),
            Binary::Multiply if !left.terms.is_empty() && !right.terms.is_empty() => {
                if let Ty::Unsigned(bits) = ty {
                    return self.unsigned_product(state, &left, &right, bits);
                }
                None
            }
            Binary::Multiply => product(left, right)?,
            Binary::Divide | Binary::Modulo if matches!(ty, Ty::Signed(_)) => {
                return self.signed_division(op, left, right, ty, state);
            }
            Binary::Divide | Binary::Modulo => {
                let divisor = right.terms.is_empty().then_some(right.constant);
                let nonzero = right.clone().sub(Linear::constant(1))?;
                self.check_safety(state, &nonzero, "cannot prove divisor is nonzero")?;
                if op == Binary::Divide
                    && let (Ty::Unsigned(bits), Some(divisor @ 1..)) = (ty, divisor)
                {
                    if divisor == 1 {
                        return Ok(Value::Integer(left));
                    }
                    if left.terms.is_empty() {
                        return Ok(Value::Integer(Linear::constant(left.constant / divisor)));
                    }
                    // For unsigned division by a positive constant, the
                    // reconstructed residue is affine in the quotient.
                    let quotient = self.fresh(state, limit(bits))?;
                    let remainder = left.sub(quotient.clone().scale(divisor)?)?;
                    state.interval(&remainder, 0, divisor - 1)?;
                    return Ok(Value::Integer(quotient));
                }
                if op == Binary::Modulo
                    && let Ty::Unsigned(bits) = ty
                {
                    let residue = self
                        .symbolic_integer_operation(state, op, bits, left, right)?
                        .integer()?;
                    state.facts.push(nonzero.sub(residue.clone())?);
                    return Ok(Value::Integer(residue));
                }
                None
            }
            _ => None,
        };
        if let Some(result) = result {
            self.integer_result(state, ty, result)
        } else {
            if op == Binary::Multiply && self.function.proof.no_trap {
                return Err(Diagnostic::unsupported_multiplication());
            }
            self.unknown(state, ty)
        }
    }

    fn unsigned_product(
        &mut self,
        state: &mut State,
        left: &Linear,
        right: &Linear,
        bits: u8,
    ) -> Check<Value> {
        let maximum = limit(bits);
        let left_bound = self.unsigned_operand_bound(state, left, maximum)?;
        let right_bound = self.unsigned_operand_bound(state, right, maximum)?;
        if let Some(upper) = left_bound.checked_mul(right_bound)
            && upper <= maximum
        {
            return Ok(Value::Integer(self.fresh(state, upper)?));
        }
        if self.function.proof.no_trap {
            // Make the safety bound a required obligation so a missing
            // certificate or an exhausted solver keeps its own diagnostic.
            let required = maximum / right_bound;
            let bound = Linear::constant(required).sub(left.clone())?;
            if self.cache.implies(&state.facts, &bound)? {
                return Ok(Value::Integer(self.fresh(state, required * right_bound)?));
            }
            return Err(Diagnostic::product_range_failure());
        }
        self.unknown(state, Ty::Unsigned(bits))
    }

    // The operand's unsigned machine type supplies the initial interval.
    // Only a checked affine implication may tighten its upper endpoint.
    fn unsigned_operand_bound(
        &mut self,
        state: &State,
        operand: &Linear,
        maximum: i128,
    ) -> Check<i128> {
        let mut low = 0;
        let mut high = maximum;
        while low < high {
            let mid = low + (high - low) / 2;
            let bound = Linear::constant(mid).sub(operand.clone())?;
            if self.cache.search_implication(&state.facts, &bound)? {
                high = mid;
            } else {
                low = mid + 1;
            }
        }
        Ok(high)
    }

    fn integer_result(&mut self, state: &mut State, ty: Ty, result: Linear) -> Check<Value> {
        let (min, max) = ty.integer_range().ok_or("invalid arithmetic result type")?;
        self.check_safety(
            state,
            &result.clone().sub(Linear::constant(min))?,
            "cannot prove arithmetic lower bound",
        )?;
        self.check_safety(
            state,
            &Linear::constant(max).sub(result.clone())?,
            "cannot prove arithmetic fits",
        )?;
        state.interval(&result, min, max)?;
        Ok(Value::Integer(result))
    }

    fn signed_division(
        &mut self,
        op: Binary,
        left: Linear,
        right: Linear,
        ty: Ty,
        state: &mut State,
    ) -> Check<Value> {
        let (min, max) = ty.integer_range().ok_or("invalid signed division type")?;
        if self.function.proof.no_trap {
            self.require(
                state,
                &Prop::Compare(Comparison::NotEqual, right.clone()),
                "cannot prove divisor is nonzero",
            )?;
            if op == Binary::Divide {
                let left_wider = Prop::Compare(
                    Comparison::NotEqual,
                    left.clone().sub(Linear::constant(min))?,
                );
                let divisor_not_negative_one = Prop::Compare(
                    Comparison::NotEqual,
                    right.clone().add(Linear::constant(1))?,
                );
                self.require(
                    state,
                    &Prop::Or(Box::new(left_wider), Box::new(divisor_not_negative_one)),
                    "cannot prove signed quotient fits",
                )?;
            }
        }
        if left.terms.is_empty() && right.terms.is_empty() {
            let result = if op == Binary::Divide {
                left.constant.checked_div_euclid(right.constant)
            } else {
                left.constant.checked_rem_euclid(right.constant)
            };
            if let Some(result) = result {
                return self.integer_result(state, ty, Linear::constant(result));
            }
        }
        if op == Binary::Modulo {
            let residue = self.fresh(state, max)?;
            if right.terms.is_empty() && right.constant != 0 {
                let maximum = right.constant.abs() - 1;
                state
                    .facts
                    .push(Linear::constant(maximum).sub(residue.clone())?);
            }
            return Ok(Value::Integer(residue));
        }
        self.unknown(state, ty)
    }
}

fn arithmetic_success(value: Linear) -> Value {
    Value::Aggregate(vec![
        Word::Integer(Linear::constant(0)),
        Word::Integer(value),
    ])
}

fn arithmetic_failure(error: ArithmeticError) -> Value {
    Value::Aggregate(vec![
        Word::Integer(Linear::constant(1)),
        Word::Integer(Linear::constant(error as i128)),
    ])
}

fn integer_fits(value: &Linear, min: i128, max: i128) -> Check<Prop> {
    Ok(Prop::And(
        Box::new(Prop::Compare(
            Comparison::GreaterEqual,
            value.clone().sub(Linear::constant(min))?,
        )),
        Box::new(Prop::Compare(
            Comparison::LessEqual,
            value.clone().sub(Linear::constant(max))?,
        )),
    ))
}

fn exact_modulo(state: &State, left: &Value, right: &Value) -> Check<Option<Flow>> {
    let left = left.clone().integer()?;
    let right = right.clone().integer()?;
    let Some(divisor) = crate::native_modulo::power_of_two(&right) else {
        return Ok(None);
    };
    Ok(
        crate::native_modulo::residue_paths(&state.facts, &left, divisor)
            .ok()
            .map(|residues| {
                residues
                    .into_iter()
                    .map(|(facts, value)| {
                        let next = State {
                            facts,
                            ..state.clone()
                        };
                        (next, Value::Integer(value))
                    })
                    .collect()
            }),
    )
}

fn limit(bits: u8) -> i128 {
    (1_i128 << bits) - 1
}

trait ProofPath {
    fn state(&self) -> &State;
}

impl ProofPath for State {
    fn state(&self) -> &State {
        self
    }
}

impl<T> ProofPath for (State, T) {
    fn state(&self) -> &State {
        &self.0
    }
}

fn contradictory_bounds(state: &State) -> bool {
    let mut bounds = BTreeMap::new();
    for fact in &state.facts {
        if fact.terms.len() != 1 {
            continue;
        }
        let (&symbol, &coefficient) = fact.terms.first_key_value().unwrap();
        if let Some(opposite) = coefficient.checked_neg()
            && let Some(previous) = bounds.get(&(symbol, opposite))
            && fact
                .constant
                .checked_add(*previous)
                .is_some_and(|sum| sum < 0)
        {
            return true;
        }
        let tighter = bounds.entry((symbol, coefficient)).or_insert(fact.constant);
        *tighter = (*tighter).min(fact.constant);
    }
    false
}

fn contradictory_affine_pair(facts: &[Linear]) -> bool {
    // Each fact denotes a nonnegative affine expression. Opposite
    // coefficients cancel, and a negative sum of constants is impossible.
    let mut bounds = BTreeMap::new();
    for fact in facts {
        if fact.terms.len() < 2 {
            continue;
        }
        let opposite = fact
            .terms
            .iter()
            .map(|(&symbol, &coefficient)| {
                coefficient.checked_neg().map(|negated| (symbol, negated))
            })
            .collect::<Option<BTreeMap<_, _>>>();
        if let Some(opposite) = opposite
            && let Some(previous) = bounds.get(&opposite)
            && fact
                .constant
                .checked_add(*previous)
                .is_some_and(|sum| sum < 0)
        {
            return true;
        }
        let tighter = bounds.entry(fact.terms.clone()).or_insert(fact.constant);
        *tighter = (*tighter).min(fact.constant);
    }
    false
}

fn path_limit<T: ProofPath>(paths: &mut Vec<T>) -> Check<()> {
    if paths.len() > MAX_PATHS {
        // Infeasible paths need no further checks. Keep the ordinary
        // traversal within its budget and preserve existing replay keys.
        paths.retain(|path| !contradictory_bounds(path.state()));
    }
    if paths.len() > MAX_PATHS {
        // Only the budget fallback examines opposing multivariate rows.
        paths.retain(|path| !contradictory_affine_pair(&path.state().facts));
    }
    if paths.len() > MAX_PATHS {
        Err(Diagnostic::new(Code::Budget, "proof path budget exhausted"))
    } else {
        Ok(())
    }
}

fn product(left: Linear, right: Linear) -> Check<Option<Linear>> {
    if left.terms.is_empty() {
        Ok(Some(right.scale(left.constant)?))
    } else if right.terms.is_empty() {
        Ok(Some(left.scale(right.constant)?))
    } else {
        Ok(None)
    }
}

fn states(flow: Flow) -> Vec<State> {
    flow.into_iter().map(|(state, _)| state).collect()
}

#[cfg(test)]
mod affine_path_tests {
    use super::*;

    fn row(constant: i128, first: i128, second: i128) -> Linear {
        Linear {
            constant,
            terms: BTreeMap::from([(0, first), (1, second)]),
        }
    }

    #[test]
    fn rejects_exactly_opposing_affine_rows_with_a_negative_sum() {
        let rows = [row(5, 1, -2), row(-4, -1, 2), row(2, 1, -2), row(1, 3, 4)];
        assert!(contradictory_affine_pair(&rows));
        let mut reverse = rows;
        reverse.reverse();
        assert!(contradictory_affine_pair(&reverse));
    }

    #[test]
    fn preserves_compatible_bounds_and_different_coefficients() {
        assert!(!contradictory_affine_pair(&[row(2, 1, -2), row(-2, -1, 2)]));
        assert!(!contradictory_affine_pair(&[row(2, 1, -2), row(-3, -1, 3)]));
        assert!(!contradictory_affine_pair(&[row(2, 1, -2), row(-3, 1, -2)]));
    }

    #[test]
    fn skips_unrepresentable_coefficient_negations_and_constant_sums() {
        assert!(!contradictory_affine_pair(&[row(-1, i128::MIN, 1)]));
        assert!(!contradictory_affine_pair(&[
            row(i128::MAX, 1, -2),
            row(1, -1, 2)
        ]));
        assert!(!contradictory_affine_pair(&[
            row(i128::MIN, 1, -2),
            row(-1, -1, 2)
        ]));
    }
}

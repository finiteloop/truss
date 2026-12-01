// Copyright Bret Taylor

//! Check public declarations and reconstruct the proof obligations of supported
//! standalone model lemmas. Operation clauses constrain provider implementations.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Builder, Callable, Check, Functions, ImportedFunctions, LocalFunctions, Signature, TypeAliases,
    TypeParameters, Types, logical_storage_contract,
    proof_models::{self, ContractModels},
};
use crate::{
    core_derivation::portable_subject,
    ir::{self, Element, Stmt, Ty},
    portable_affine::Judgment,
    proof::{Comparison, Predicate, PrefixProjection, PrefixRhs, PrefixSpec, Term},
    syntax::{Expr, Function, ModelLemmaProof, Source},
};

#[path = "portable_contract_computed.rs"]
mod computed;
#[path = "portable_contract_digest.rs"]
mod digest;
#[path = "portable_source_lemma.rs"]
mod source_lemma;
pub(crate) use source_lemma::{
    loop_obligations, provider_lemma_obligations, tagged_forwarding_obligations,
    word_store_obligations,
};

#[derive(Debug)]
pub(crate) enum PortableDeclarationEvidence {
    Logic(Vec<u8>),
    Scoped(Vec<Judgment>),
    Ranked(Vec<Judgment>),
    BlockDigest,
}

#[derive(Debug)]
pub(crate) struct PortableDeclarationClaim<'a> {
    pub(crate) owner: &'a str,
    pub(crate) name: &'a str,
    pub(crate) evidence: PortableDeclarationEvidence,
}

pub(crate) struct PortableContractReference<'a> {
    pub role: &'a str,
    pub definition: truss::digest::Digest,
    pub operations: Vec<(&'a str, usize)>,
}

#[derive(Default)]
struct DeclarationLinks<'a> {
    imports: ImportedFunctions<'a>,
    roles: [BTreeMap<&'a str, usize>; 1],
    definitions: Vec<truss::digest::Digest>,
    opaque_scope: Option<usize>,
}

pub(crate) fn check_contract_declarations(
    source: &Source,
    has_dependencies: bool,
) -> Check<Vec<PortableDeclarationClaim<'_>>> {
    if has_dependencies {
        return Err("package is outside the declaration-only contract proof profile".into());
    }
    check_linked_contract_declarations(source, &[])
}

pub(crate) fn check_linked_contract_declarations<'a>(
    source: &'a Source,
    references: &[PortableContractReference<'a>],
) -> Check<Vec<PortableDeclarationClaim<'a>>> {
    if source.contracts.is_empty()
        || !source.functions.is_empty()
        || !source.implementations.is_empty()
        || !source.externals.is_empty()
    {
        return Err("package is outside the declaration-only contract proof profile".into());
    }

    let mut links = DeclarationLinks::default();
    for (binding, reference) in references.iter().enumerate() {
        if links.roles[0].insert(reference.role, binding).is_some() {
            return Err("duplicate checked contract dependency".into());
        }
        links.definitions.push(reference.definition);
        for &(name, id) in &reference.operations {
            if links
                .imports
                .insert((binding, name), Callable::Concrete(id))
                .is_some()
            {
                return Err("duplicate checked computed operation".into());
            }
        }
    }

    if logical_storage_contract::needs_opaque_declarations(source) {
        if references.is_empty() {
            logical_storage_contract::check_opaque_declarations(source)?;
            return Ok(Vec::new());
        }
        if source.contracts.len() != 1 {
            return Err("linked logical opaque declarations require one owning contract".into());
        }
        links.opaque_scope = Some(0);
    }

    let has_symbolic_types = source
        .records
        .iter()
        .any(|record| !record.type_parameters.is_empty())
        || source
            .contracts
            .iter()
            .flat_map(|contract| &contract.functions)
            .any(logical_storage_contract::needs_symbolic_types);
    let mut logical = has_symbolic_types
        .then(|| logical_storage_contract::Declarations::new(&source.records))
        .transpose()
        .map_err(super::Error::from)?;
    let mut types = Types::for_contract_declarations(source)?;
    types.set_interface(true);
    let mut contracts = BTreeSet::new();
    let mut claims = Vec::new();
    for (scope, contract) in source.contracts.iter().enumerate() {
        types.set_scope(Some(scope));
        if !contracts.insert(contract.name.as_str()) {
            return Err(format!("duplicate contract {}", contract.name).into());
        }
        let has_models = !contract.predicates.is_empty()
            || !contract.model_functions.is_empty()
            || !contract.lemmas.is_empty();
        if contract.functions.is_empty()
            || !contract.enums.is_empty()
            || contract.buffer_model.is_some()
            || contract
                .lemmas
                .iter()
                .any(|lemma| matches!(lemma.proof, ModelLemmaProof::Provider))
            || links.opaque_scope.is_none()
                && contract
                    .predicates
                    .iter()
                    .chain(&contract.model_functions)
                    .any(|model| matches!(&model.body, Expr::Name(name) if name == "abstract"))
        {
            return Err(
                format!("{}: unsupported contract proof declarations", contract.name).into(),
            );
        }
        let models = [proof_models::collect(contract, None, &mut types)?];
        let mut operations = BTreeSet::new();
        let mut registry = Functions::default();
        let mut digests = digest::Declarations::default();
        let mut ordinary = LocalFunctions::new();
        for function in &contract.functions {
            let operation = format!("{}.{}", contract.name, function.name);
            if types.constant(&function.name).is_some() {
                return Err(
                    format!("{operation}: contract operation conflicts with a constant").into(),
                );
            }
            if !operations.insert(function.name.as_str()) {
                return Err(format!("duplicate contract operation {operation}").into());
            }
            if !function.imports.is_empty() || function.body.is_some() {
                return Err(format!("{operation}: unsupported contract proof operation").into());
            }
            if function.type_parameters.is_empty() {
                let declaration = registry
                    .declare(function, TypeAliases::new(), None, false, &mut types)
                    .map_err(|error| error.with_context(&operation))?;
                ordinary.insert(function.name.as_str(), declaration);
            }
        }
        if has_models {
            let checked =
                check_standalone_models(&mut types, &models, &mut registry, &ordinary, &links)?;
            for lemma in &checked {
                if let Some(definition) = &lemma.proof.ranked_definition {
                    let (&name, _) = models[0]
                        .get_key_value(definition.name.as_str())
                        .ok_or(LEMMA_OUTSIDE)?;
                    let roots = source_lemma::ranked_obligations(lemma, &types)
                        .map_err(super::Error::from)
                        .map_err(|error| error.with_context(&lemma.name))?;
                    claims.push(PortableDeclarationClaim {
                        owner: &contract.name,
                        name,
                        evidence: PortableDeclarationEvidence::Ranked(roots),
                    });
                    continue;
                }
                let name = lemma
                    .name
                    .strip_prefix("model lemma ")
                    .ok_or(LEMMA_OUTSIDE)?;
                let (&name, _) = models[0].get_key_value(name).ok_or(LEMMA_OUTSIDE)?;
                let evidence = match lemma_judgment(lemma) {
                    Ok(judgment) => PortableDeclarationEvidence::Logic(judgment),
                    Err(_) if computed::agrees(lemma) => {
                        PortableDeclarationEvidence::Scoped(Vec::new())
                    }
                    Err(_) => PortableDeclarationEvidence::Scoped(
                        source_lemma::obligations(lemma, &types, &checked)
                            .or_else(|prior| {
                                if checked
                                    .iter()
                                    .any(|item| item.proof.ranked_definition.is_some())
                                {
                                    source_lemma::congruence_obligations(lemma, &checked, &types)
                                } else {
                                    Err(prior)
                                }
                            })
                            .map_err(super::Error::from)
                            .map_err(|error| error.with_context(&lemma.name))?,
                    ),
                };
                claims.push(PortableDeclarationClaim {
                    owner: &contract.name,
                    name,
                    evidence,
                });
            }
        }
        for function in &contract.functions {
            let operation = format!("{}.{}", contract.name, function.name);
            if logical_storage_contract::needs_symbolic_types(function) {
                if function.deterministic_bytes {
                    return Err(format!(
                        "{operation}: deterministic_bytes needs a concrete byte signature"
                    )
                    .into());
                }
                logical
                    .as_mut()
                    .expect("symbolic declarations prepared")
                    .check(function)
                    .map_err(|error| super::Error::from(error).with_context(&operation))?;
            } else {
                let block_digest = check_operation(
                    function,
                    &mut types,
                    &models,
                    &mut registry,
                    &ordinary,
                    &mut digests,
                    &links,
                )
                .map_err(|error| error.with_context(&operation))?;
                if block_digest {
                    claims.push(PortableDeclarationClaim {
                        owner: &contract.name,
                        name: &function.name,
                        evidence: PortableDeclarationEvidence::BlockDigest,
                    });
                }
            }
        }
        if let Some(name) = digests.conflicting_name(&operations) {
            return Err(format!(
                "{}: block digest compressor {name} conflicts with a declared operation",
                contract.name
            )
            .into());
        }
    }
    Ok(claims)
}

fn check_operation<'a>(
    interface: &'a Function,
    types: &mut Types<'a>,
    models: &[ContractModels<'a>; 1],
    registry: &mut Functions<'a>,
    ordinary: &LocalFunctions<'a>,
    digests: &mut digest::Declarations,
    links: &DeclarationLinks<'a>,
) -> Check<bool> {
    if interface
        .type_parameters
        .iter()
        .any(|name| super::builtin(name))
    {
        return Err("a formal type cannot shadow a built-in declaration".into());
    }
    let parameters: TypeParameters<'a> = interface
        .type_parameters
        .iter()
        .map(|name| (name.as_str(), types.declare_formal_type(name)))
        .collect();
    let signature =
        Signature::with_parameters(interface, types, &TypeAliases::new(), &parameters, false)?;
    if interface.deterministic_bytes
        && (!interface.terminates
            || signature.host_io
            || signature.stdin
            || signature.stdout
            || signature.stderr
            || signature.access.iter().any(|access| access.write)
            || !crate::proof::deterministic_byte_layout(&signature.args, signature.result, |id| {
                types.scalar_value_aggregates().contains(&id)
            }))
    {
        return Err("deterministic_bytes requires a terminating read-only byte interface with a scalar result".into());
    }
    let definition = ordinary
        .get(interface.name.as_str())
        .and_then(|operation| operation.concrete())
        .unwrap_or(0);
    with_declaration_builder(
        types,
        models,
        registry,
        ordinary,
        &signature,
        &parameters,
        definition,
        links,
        |builder| {
            let mut proof = crate::proof::FunctionProof::default();
            builder.elaborate_interface(interface, &mut proof)?;
            let uses = builder
                .declaration_digests
                .as_ref()
                .map_or(0, std::cell::Cell::get);
            digests.check(&signature, &proof, uses)
        },
    )
}

fn check_standalone_models<'a>(
    types: &mut Types<'a>,
    models: &[ContractModels<'a>; 1],
    registry: &mut Functions<'a>,
    ordinary: &LocalFunctions<'a>,
    links: &DeclarationLinks<'a>,
) -> Check<Vec<ir::Function>> {
    // A model has its own binders and theorem obligations. Elaborating it
    // never relies on an unrelated operation or a generic specialization.
    let signature = Signature {
        args: Vec::new(),
        result: Ty::Unit,
        access: Vec::new(),
        stdin: false,
        stdout: false,
        preserves_stdout: false,
        stderr: false,
        host_io: false,
        has_requirements: false,
        borrowed_result: None,
    };
    with_declaration_builder(
        types,
        models,
        registry,
        ordinary,
        &signature,
        &TypeParameters::new(),
        0,
        links,
        |builder| builder.elaborate_proof_models(),
    )
}

#[allow(clippy::too_many_arguments)]
fn with_declaration_builder<'a, T>(
    types: &mut Types<'a>,
    models: &[ContractModels<'a>; 1],
    registry: &mut Functions<'a>,
    ordinary: &LocalFunctions<'a>,
    signature: &Signature,
    parameters: &TypeParameters<'a>,
    definition: usize,
    links: &DeclarationLinks<'a>,
    action: impl FnOnce(&mut Builder<'a, '_>) -> Check<T>,
) -> Check<T> {
    let mut builder = Builder {
        entry: None,
        definition,
        representation_scope: links.opaque_scope,
        declaration_model_scope: (!models[0].is_empty()).then_some(0),
        declaration_digests: Some(Default::default()),
        erased_names: Default::default(),
        signature,
        registry,
        ordinary,
        externals: &Default::default(),
        imports: &links.imports,
        proof_models: models,
        fingerprint_compatibility: &Default::default(),
        provider_definition_ids: &links.definitions,
        model_dependencies: &links.roles,
        computed_references: &Default::default(),
        caller_steps: None,
        aliases: &TypeAliases::new(),
        type_parameters: parameters,
        types,
        locals: signature.args.clone(),
        mutable_locals: Vec::new(),
        cleanups: Vec::new(),
        has_proof: false,
        tracks_storage_contents: false,
        uses_stored_elements: false,
        uses_mapped_elements: false,
        counted_callee: Default::default(),
        uses_indexed_reads: false,
        uses_record_reads: false,
        source_verified: false,
        calls: BTreeSet::new(),
    };
    action(&mut builder)
}

const LEMMA_OUTSIDE: &str = "model lemma is outside the portable bounded-instantiation fragment";

fn full_prefix(predicate: &Predicate) -> Check<(&PrefixSpec, u8, usize)> {
    let Predicate::SequencePrefix(prefix) = predicate else {
        return Err(LEMMA_OUTSIDE.into());
    };
    let PrefixSpec {
        local,
        storage_offset: None,
        entry: false,
        bound: Term::Length(bound),
        shift: None,
        projection: PrefixProjection::Integer(Ty::Unsigned(width @ (8 | 64))),
        rhs: PrefixRhs::Fixed(Term::Local(value)),
        lower: None,
        excluded: None,
        mask: None,
        ..
    } = prefix.as_ref()
    else {
        return Err(LEMMA_OUTSIDE.into());
    };
    if local != bound {
        return Err(LEMMA_OUTSIDE.into());
    }
    Ok((prefix, *width, *value))
}

fn lemma_judgment(lemma: &ir::Function) -> Check<Vec<u8>> {
    let [
        universal,
        Predicate::Compare(Comparison::Less, Term::Local(witness), Term::Length(extent)),
    ] = lemma.proof.requires.as_slice()
    else {
        return Err(LEMMA_OUTSIDE.into());
    };
    let [Stmt::Assert(assertion)] = lemma.body.statements.as_slice() else {
        return Err(LEMMA_OUTSIDE.into());
    };
    let (universal, width, value) = full_prefix(universal)?;
    let (assertion, assertion_width, assertion_value) = full_prefix(assertion)?;
    let slice = universal.local;
    let ty = Ty::Unsigned(width);
    if lemma.parameters != 3
        || lemma.locals.len() != 4
        || lemma.result != Ty::Unit
        || lemma.body.tail.is_some()
        || lemma.proof.lemma_rank.is_some()
        || slice == value
        || slice == *witness
        || value == *witness
        || [slice, value, *witness]
            .into_iter()
            .any(|slot| slot >= lemma.parameters)
        || lemma.locals[slice]
            != (Ty::Slice {
                element: Element::Unsigned(width),
                mutable: false,
            })
        || lemma.locals[value] != ty
        || lemma.locals[*witness] != Ty::Unsigned(64)
        || universal.witness.is_some()
        || slice != *extent
        || (
            assertion.local,
            assertion.comparison,
            assertion_width,
            assertion_value,
        ) != (slice, universal.comparison, width, value)
        || !matches!(&assertion.witness, Some(Term::Local(slot)) if slot == witness)
    {
        return Err(LEMMA_OUTSIDE.into());
    }
    let Some((
        result,
        Predicate::Compare(
            comparison,
            Term::Index {
                local,
                index,
                ty: read,
            },
            Term::Local(rhs),
        ),
    )) = &lemma.proof.ensures
    else {
        return Err(LEMMA_OUTSIDE.into());
    };
    if *result != lemma.parameters
        || *comparison != universal.comparison
        || *local != slice
        || *read != ty
        || *rhs != value
        || !matches!(index.as_ref(), Term::Local(slot) if slot == witness)
    {
        return Err(LEMMA_OUTSIDE.into());
    }
    // The assertion's instantiation and the conclusion denote the same read.
    // Replay must derive it from the exact universal and bound in the premise list.
    portable_subject::encode(lemma).map_err(Into::into)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_source;

    const CLOCK: &str = include_str!("../../library/system/clock/clock.truss");
    const STORE: &str = include_str!(
        "../../programs/checked-store/packages/example/word-store/1.0.0/word_store.truss"
    );

    #[test]
    fn reconstructs_public_slice_instantiation_from_its_typed_assertion_and_premises() {
        let replay_logic = |lemma: &PortableDeclarationClaim<'_>| {
            let PortableDeclarationEvidence::Logic(judgment) = &lemma.evidence else {
                panic!("expected the original logic proof family");
            };
            let proof = crate::portable_logic::prove_checked(judgment).unwrap();
            crate::portable_logic::replay_checked(judgment, &proof).unwrap();
        };
        const BYTES: &str = include_str!("../../library/memory/bytes/bytes.truss");
        let parsed = parse_source(BYTES).unwrap();
        let lemmas = check_contract_declarations(&parsed, false).unwrap();
        let [lemma] = lemmas.as_slice() else {
            panic!("expected one checked public lemma");
        };
        assert_eq!((lemma.owner, lemma.name), ("Bytes", "absent_byte_at"));
        replay_logic(lemma);

        let words = parse_source(
            "contract OrderedWords {
                model lemma smaller_at(value: UInt64, at: UInt64, words: &Slice<UInt64>) {
                    requires forall(i, words.len, words[i] < value)
                    requires at < words.len
                    ensures words[at] < value
                    proof { assert instantiate(i, words.len, words[i] < value, at) }
                }
                function ready() -> Bool
            }",
        )
        .unwrap();
        let words = check_contract_declarations(&words, false).unwrap();
        assert_eq!(words.len(), 1);
        replay_logic(&words[0]);

        for (original, replacement) in [
            ("forall(index, source.len,", "forall(index, source.len - 1,"),
            (
                "requires witness < source.len",
                "requires witness <= source.len",
            ),
            ("requires witness < source.len", "requires key < source.len"),
            (
                "ensures source[witness] != key",
                "ensures source[witness] == key",
            ),
            (
                "instantiate(index, source.len, source[index] != key, witness)",
                "instantiate(index, source.len, source[index] != key, witness + 1)",
            ),
            (
                "instantiate(index, source.len, source[index] != key, witness)",
                "instantiate(index, source.len, source[index] == key, witness)",
            ),
            (
                "instantiate(index, source.len, source[index] != key, witness) }",
                "instantiate(index, source.len, source[index] != key, witness); assert false }",
            ),
        ] {
            assert_eq!(BYTES.matches(original).count(), 1);
            let invalid = parse_source(&BYTES.replace(original, replacement)).unwrap();
            match check_contract_declarations(&invalid, false) {
                Err(error) => assert!(
                    error.to_string().contains("model lemma absent_byte_at"),
                    "{error}"
                ),
                Ok(lemmas) => {
                    let [lemma] = lemmas.as_slice() else {
                        panic!("expected one claim for the mutated lemma: {replacement}");
                    };
                    assert_eq!((lemma.owner, lemma.name), ("Bytes", "absent_byte_at"));
                    let rejected = match &lemma.evidence {
                        PortableDeclarationEvidence::Logic(judgment) => {
                            crate::portable_logic::prove_checked(judgment).is_err()
                        }
                        PortableDeclarationEvidence::Scoped(roots) => {
                            roots.iter().any(|root| root.prove().is_err())
                        }
                        _ => panic!("unexpected proof family for the mutated lemma: {replacement}"),
                    };
                    assert!(rejected, "proved the mutated lemma: {replacement}");
                }
            }
        }
    }

    #[test]
    fn checks_concrete_model_definitions_in_standalone_contracts() {
        for source in [
            include_str!("../../library/encoding/journal-frame/journal_frame.truss"),
            include_str!("../../library/encoding/numbers/numbers.truss"),
            include_str!("../../library/encoding/utf8/utf8.truss"),
            include_str!("../../library/encoding/json/json.truss"),
        ] {
            let parsed = parse_source(source).unwrap();
            check_contract_declarations(&parsed, false).unwrap();
        }

        let check = |declarations: &str| {
            let source =
                format!("contract Model {{ {declarations} function read(value: UInt8) -> UInt8 }}");
            let parsed = parse_source(&source).unwrap();
            check_contract_declarations(&parsed, false)
                .map(|_| ())
                .map_err(String::from)
        };
        for declaration in [
            "model predicate unused(value: UInt8) { value }",
            "model function unused(value: UInt8) -> Integer { true }",
            "model predicate unused(value: UInt8) { abstract }",
            "model function unused(value: UInt8) -> Integer decreases value { value }",
        ] {
            assert!(check(declaration).is_err(), "accepted {declaration}");
        }
        let cycle = check(
            "model predicate first(value: UInt8) { second(value) }
             model predicate second(value: UInt8) { first(value) }",
        )
        .unwrap_err();
        assert!(cycle.contains("recursive model predicate"), "{cycle}");
    }

    #[test]
    fn checks_concrete_contract_declarations_before_admitting_an_empty_inventory() {
        let check = |source: &str, has_dependencies| {
            let parsed = parse_source(source).unwrap();
            check_contract_declarations(&parsed, has_dependencies)
                .map(|_| ())
                .map_err(String::from)
        };
        check(CLOCK, false).unwrap();
        check(STORE, false).unwrap();
        assert!(check(CLOCK, true).is_err());
        for (present, replacement, diagnostic) in [
            (
                "ClockReading effects",
                "MissingType effects",
                "unknown executable type MissingType",
            ),
            (
                "effects { host_io }",
                "effects { host_io, host_io }",
                "duplicate host_io effect",
            ),
            (
                "unix_seconds()",
                "monotonic_nanoseconds()",
                "duplicate contract operation",
            ),
            (
                "unix_seconds()",
                "unix_seconds(first: UInt8, first: UInt8)",
                "duplicate interface parameter",
            ),
            (
                "effects { host_io }",
                "effects { host_io } ensures missing == 1",
                "unknown name missing",
            ),
            (
                "Reading(UnsignedWord)",
                "Reading(MissingPayload)",
                "unknown executable type MissingPayload",
            ),
        ] {
            let alternate = CLOCK.replacen(present, replacement, 1);
            assert_ne!(alternate, CLOCK);
            let error = check(&alternate, false).unwrap_err();
            assert!(error.contains(diagnostic), "expected {diagnostic}: {error}");
        }
        for (present, replacement) in [
            ("place < other", "result < other"),
            ("old(words[place])", "old(result)"),
            ("old(snapshot(words))", "old(snapshot(value))"),
        ] {
            let alternate = STORE.replacen(present, replacement, 1);
            assert_ne!(alternate, STORE);
            assert!(check(&alternate, false).is_err(), "accepted {replacement}");
        }
    }

    #[test]
    fn validates_opaque_types_as_nominal_declarations_without_a_provider() {
        const FILES: &str = include_str!("../../library/io/files/files.truss");
        let check = |source: &str| {
            let parsed = parse_source(source).unwrap();
            check_contract_declarations(&parsed, false)
                .map(|_| ())
                .map_err(String::from)
        };
        check(FILES).unwrap();
        let nominals = r#"
contract First {
    opaque resource type Handle
    function open() -> Handle effects { host_io }
    function close(handle: Handle) -> () effects { host_io }
    function length(handle: &Handle) -> UInt64 effects { read(handle) }
}
contract Second {
    opaque owned type Handle
    function modify(handle: &mutable Handle) -> () effects { write(handle) }
}
"#;
        check(nominals).unwrap();
        for (source, diagnostic) in [
            (
                FILES.replacen("opaque resource type File", "opaque owned type File", 1),
                "stable_file needs a borrowed opaque resource parameter",
            ),
            (
                nominals.replace("-> Handle effects", "-> Result<Handle, UInt8> effects"),
                "opaque declaration has no inline layout",
            ),
            (
                nominals.replace("opaque owned type Handle", "opaque owned type Other"),
                "unknown executable type Handle",
            ),
            (
                nominals.replace(
                    "effects { read(handle) }",
                    "effects { read(handle) }\n        ensures result <= handle.length",
                ),
                "opaque representation fields are private",
            ),
        ] {
            let error = check(&source).unwrap_err();
            assert!(error.contains(diagnostic), "expected {diagnostic}: {error}");
        }
    }

    #[test]
    fn checks_symbolic_generic_binders_and_public_constants() {
        const SCALAR_KEYS: &str =
            include_str!("../../library/collections/scalar-keys/scalar_keys.truss");
        const OWNING_SET: &str =
            include_str!("../../library/collections/owning-set/owning_set.truss");
        let check = |source: &str| {
            let parsed = parse_source(source).unwrap();
            check_contract_declarations(&parsed, false)
                .map(|_| ())
                .map_err(String::from)
        };
        check(SCALAR_KEYS).unwrap();
        check(OWNING_SET).unwrap();
        for (present, invalid) in [
            ("equal<Key: Integer>", "equal<Other: Integer>"),
            ("ensures if result", "ensures if first"),
            ("first: Key", "first: &Key"),
            ("-> Bool", "-> Option<Key>"),
            ("result == key", "result == old(result)"),
        ] {
            let source = SCALAR_KEYS.replacen(present, invalid, 1);
            assert_ne!(source, SCALAR_KEYS);
            assert!(check(&source).is_err(), "accepted {invalid}");
        }
        let invalid = OWNING_SET.replacen(" / 8", " / 0", 1);
        assert_ne!(invalid, OWNING_SET);
        assert!(check(&invalid).is_err());
    }
}

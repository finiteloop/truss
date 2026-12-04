// Copyright Bret Taylor

//! Resolve executable Truss source into the typed core.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

use crate::{
    caller_derivation::Trace,
    diagnostic::{Code, Diagnostic, SourceSpan},
    host::{Import, Library},
    ir::{
        self, Binary, Callee, ChannelEnd, ChannelOperation, CheckedOperation, Element, ExprKind,
        MutexOperation, Stmt, Ty, borrows,
    },
    native_dependencies,
    package::Coordinate,
    syntax::{self, Block, Effect, Expr, Function, GenericDomain, Op, Pattern, Statement},
};

#[path = "aggregate.rs"]
mod aggregate;
#[path = "logical_storage_contract.rs"]
mod logical_storage_contract;
#[path = "portable_contract.rs"]
mod portable_contract;
pub(crate) use portable_contract::{
    loop_obligations, provider_lemma_obligations, tagged_forwarding_obligations,
    word_store_obligations,
};
#[path = "proof_elaborate.rs"]
mod proof_elaborate;
pub(crate) use proof_elaborate::index_bounds;
#[path = "proof_models.rs"]
mod proof_models;
#[path = "proof_ranked.rs"]
mod proof_ranked;
#[path = "elaborate_scope.rs"]
mod scope;
#[path = "elaborate_work.rs"]
mod work;

pub(crate) use aggregate::portable_legacy_type_identity;
use aggregate::{Field, Tag, TypeAliases, TypeParameters, Types};
pub(crate) use logical_storage_contract::check as check_storage_contract_declaration;
pub(crate) use logical_storage_contract::grow_summary as check_grow_summary;
pub(crate) use logical_storage_contract::growth_judgments as check_growth_body;
pub(crate) use logical_storage_contract::push_judgments as check_push_body;
pub(crate) use logical_storage_contract::reserve_judgments as check_reserve_body;
pub(crate) use logical_storage_contract::reserve_summary as check_reserve_summary;
pub(crate) use logical_storage_contract::transfer_proof as check_transfer_body;
pub(crate) use portable_contract::{
    PortableContractReference, PortableDeclarationClaim, PortableDeclarationEvidence,
    check_contract_declarations, check_linked_contract_declarations,
};
use proof_elaborate::ProofClause;

type Check<T> = Result<T, Error>;

#[derive(Debug)]
pub(crate) struct Error(Diagnostic);

impl Error {
    fn new(code: Code, message: impl Into<String>) -> Self {
        Self(Diagnostic::new(code, message))
    }

    pub(crate) fn diagnostic(self) -> Diagnostic {
        self.0
    }

    fn with_context(self, context: &str) -> Self {
        Self(self.0.with_context(context))
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::new(Code::Elaboration, message)
    }
}

impl From<&str> for Error {
    fn from(message: &str) -> Self {
        Self::new(Code::Elaboration, message)
    }
}

impl From<Diagnostic> for Error {
    fn from(error: Diagnostic) -> Self {
        Self::from(String::from(error))
    }
}

impl From<Error> for String {
    fn from(error: Error) -> Self {
        error.0.into()
    }
}
type ExternalFunctions<'a> = BTreeMap<&'a str, (Import, Signature)>;
type LocalFunctions<'a> = BTreeMap<&'a str, Callable>;
type ImportedFunctions<'a> = BTreeMap<(usize, &'a str), Callable>;

#[derive(Default, Clone, Copy)]
struct Access {
    read: bool,
    write: bool,
}

#[derive(Clone)]
struct Signature {
    args: Vec<Ty>,
    result: Ty,
    access: Vec<Access>,
    stdin: bool,
    stdout: bool,
    preserves_stdout: bool,
    stderr: bool,
    host_io: bool,
    has_requirements: bool,
    borrowed_result: Option<usize>,
}

impl Signature {
    fn new(function: &Function, types: &mut Types<'_>, aliases: &TypeAliases<'_>) -> Check<Self> {
        Self::with_parameters(function, types, aliases, &TypeParameters::new(), false)
    }

    fn with_parameters(
        function: &Function,
        types: &mut Types<'_>,
        aliases: &TypeAliases<'_>,
        parameters: &TypeParameters<'_>,
        allows_borrowed_result: bool,
    ) -> Check<Self> {
        let args = function
            .params
            .iter()
            .map(|parameter| types.ty_with_parameters(&parameter.ty, aliases, parameters))
            .collect::<Check<Vec<_>>>()?;
        let result = types.ty_with_parameters(&function.result, aliases, parameters)?;
        if args
            .iter()
            .any(|ty| matches!(ty, Ty::Unit | Ty::Array { .. }))
        {
            return Err("parameters require values or borrowed storage".into());
        }
        let borrowed_result = match (&function.borrowed_result, result) {
            (Some(origin), Ty::Slice { mutable: false, .. }) if allows_borrowed_result => {
                let origin = function
                    .params
                    .iter()
                    .position(|parameter| parameter.name == *origin)
                    .filter(|&origin| args[origin] == result)
                    .ok_or(
                        "a returned borrow must name a shared slice parameter of the same type",
                    )?;
                Some(origin)
            }
            (None, result)
                if result.borrow_mutability().is_none() && !matches!(result, Ty::Array { .. }) =>
            {
                None
            }
            _ => {
                return Err(
                    "a borrowed result requires a shared slice and a borrows clause".into(),
                );
            }
        };
        let mut signature = Self {
            access: vec![Access::default(); args.len()],
            args,
            result,
            stdin: false,
            stdout: false,
            preserves_stdout: false,
            stderr: false,
            host_io: false,
            has_requirements: !function.requires.is_empty(),
            borrowed_result,
        };
        if signature.args.len() > ir::CALL_PARAMETER_LIMIT {
            return Err("a function may declare up to eight parameters".into());
        }
        for effect in &function.effects {
            match effect {
                Effect::ReadStdin => set_once(&mut signature.stdin, "read_stdin")?,
                Effect::WriteStdout => set_once(&mut signature.stdout, "write_stdout")?,
                Effect::PreservesStdout => {
                    set_once(&mut signature.preserves_stdout, "preserves_stdout")?
                }
                Effect::WriteStderr => set_once(&mut signature.stderr, "write_stderr")?,
                Effect::HostIo => set_once(&mut signature.host_io, "host_io")?,
                Effect::Read(name) | Effect::Write(name) => {
                    let index = function
                        .params
                        .iter()
                        .position(|parameter| parameter.name == *name)
                        .ok_or_else(|| format!("effect names unknown parameter {name}"))?;
                    let mutable = signature.args[index]
                        .borrow_mutability()
                        .ok_or_else(|| format!("effect requires a borrowed parameter: {name}"))?;
                    match effect {
                        Effect::Read(_) => set_once(&mut signature.access[index].read, "read")?,
                        Effect::Write(_) if mutable => {
                            set_once(&mut signature.access[index].write, "write")?
                        }
                        _ => {
                            return Err(format!(
                                "write effect requires an exclusive borrow: {name}"
                            )
                            .into());
                        }
                    }
                }
            }
        }
        if signature.stdout && signature.preserves_stdout {
            return Err("preserves_stdout conflicts with write_stdout".into());
        }
        Ok(signature)
    }

    fn check_external(&self, import: Import) -> Check<()> {
        let abi = import
            .external_abi()
            .ok_or_else(|| format!("unsupported external function {}", import.name()))?;
        if self.args != abi.params || self.result != abi.result {
            return Err(format!(
                "external function {} does not match its audited signature",
                import.name()
            )
            .into());
        }
        if !self.host_io
            || self.stdin
            || self.stdout
            || self.preserves_stdout
            || self.stderr
            || self.access.iter().enumerate().any(|(index, access)| {
                access.read != abi.reads.contains(&index)
                    || access.write != abi.writes.contains(&index)
            })
        {
            return Err(format!(
                "external function {} does not match its audited effects",
                import.name()
            )
            .into());
        }
        Ok(())
    }
}

fn set_once(value: &mut bool, effect: &str) -> Check<()> {
    if std::mem::replace(value, true) {
        Err(format!("duplicate {effect} effect").into())
    } else {
        Ok(())
    }
}

fn collect_externals<'a>(
    declarations: &'a [syntax::External],
    functions: &LocalFunctions<'_>,
    types: &mut Types<'_>,
    provider: Option<&Binding<'_>>,
) -> Check<ExternalFunctions<'a>> {
    let mut externals = BTreeMap::new();
    for external in declarations {
        let function = &external.declaration;
        let name = function.name.as_str();
        if name == "main"
            || builtin(name)
            || functions.contains_key(name)
            || externals.contains_key(name)
        {
            return Err(format!("duplicate or reserved function {name}").into());
        }
        let params: BTreeSet<_> = function
            .params
            .iter()
            .map(|parameter| &parameter.name)
            .collect();
        if params.len() != function.params.len() {
            return Err(format!("duplicate parameter in external function {name}").into());
        }
        let import = Import::ALL
            .into_iter()
            .find(|import| import.name() == external.symbol)
            .ok_or_else(|| format!("unsupported external function {}", external.symbol))?;
        if import.provider_only() && provider.is_none() {
            return Err(format!(
                "external function {} is only available in a provider",
                import.name()
            )
            .into());
        }
        if import.library() == Library::LibTlsEngine
            && !provider.is_some_and(|binding| {
                native_dependencies::approved_rustls_engine(
                    binding.contract_scope,
                    binding.provider_scope,
                    binding.provider_definition_id,
                )
            })
        {
            return Err(
                "Rustls TLS engine imports require the approved provider definition".into(),
            );
        }
        let signature = Signature::new(function, types, &TypeAliases::new())?;
        signature.check_external(import)?;
        externals.insert(name, (import, signature));
    }
    Ok(externals)
}

pub struct Binding<'a> {
    pub contract: &'a syntax::Contract,
    pub contract_records: &'a [syntax::Record],
    pub contract_enums: &'a [syntax::TaggedEnum],
    pub contract_constants: &'a [syntax::Constant],
    pub provider: &'a syntax::Implementation,
    pub frame_threshold: Option<u64>,
    pub declaring: Option<&'a Coordinate>,
    pub contract_scope: &'a Coordinate,
    pub provider_scope: &'a Coordinate,
    pub provider_definition_id: truss::digest::Digest,
}

#[derive(Clone)]
struct Definition<'a> {
    function: &'a Function,
    interface: &'a Function,
    signature: Signature,
    aliases: TypeAliases<'a>,
    parameters: TypeParameters<'a>,
    specialization: Option<(String, Vec<Ty>)>,
    provider: Option<usize>,
    use_interface_types: bool,
    source_verified: bool,
    frame_threshold: Option<u64>,
}

#[derive(Clone, Copy)]
enum Callable {
    Concrete(usize),
    Generic(usize),
}

impl Callable {
    fn concrete(self) -> Option<usize> {
        match self {
            Self::Concrete(index) => Some(index),
            Self::Generic(_) => None,
        }
    }
}

struct Template<'a> {
    function: &'a Function,
    interface: &'a Function,
    aliases: TypeAliases<'a>,
    provider: Option<usize>,
    source_verified: bool,
}

type TypeParameter = (usize, usize);

#[derive(Default)]
struct Functions<'a> {
    definitions: Vec<Definition<'a>>,
    templates: Vec<Template<'a>>,
    specializations: BTreeMap<(usize, Vec<Ty>), usize>,
    specialization_origins: BTreeMap<usize, usize>,
    // An edge follows a type parameter into a callee's type argument. A
    // growing edge nests it under a constructor. The current type language
    // can construct types but cannot destructure a parameter, so a cycle
    // containing a growing edge would require infinitely many instances.
    type_dependencies: BTreeMap<TypeParameter, BTreeMap<TypeParameter, bool>>,
}

impl<'a> Functions<'a> {
    fn declare(
        &mut self,
        function: &'a Function,
        aliases: TypeAliases<'a>,
        provider: Option<usize>,
        source_verified: bool,
        types: &mut Types<'a>,
    ) -> Check<Callable> {
        if function.type_parameters.is_empty() {
            let index = self.definitions.len();
            let signature = Signature::with_parameters(
                function,
                types,
                &aliases,
                &TypeParameters::new(),
                provider.is_none(),
            )?;
            self.definitions.push(Definition {
                function,
                interface: function,
                signature,
                aliases,
                parameters: TypeParameters::new(),
                specialization: None,
                provider,
                use_interface_types: false,
                source_verified,
                frame_threshold: None,
            });
            Ok(Callable::Concrete(index))
        } else {
            self.declare_template(Template {
                function,
                interface: function,
                aliases,
                provider,
                source_verified,
            })
        }
    }

    fn declare_template(&mut self, template: Template<'a>) -> Check<Callable> {
        for declaration in [template.function, template.interface] {
            let mut names = BTreeSet::new();
            for parameter in &declaration.params {
                if !names.insert(&parameter.name) {
                    return Err(format!("duplicate parameter {}", parameter.name).into());
                }
            }
        }
        let index = self.templates.len();
        self.templates
            .try_reserve(1)
            .map_err(|_| "could not grow generic declaration storage")?;
        self.templates.push(template);
        Ok(Callable::Generic(index))
    }

    fn specialize(
        &mut self,
        index: usize,
        arguments: Vec<Ty>,
        types: &mut Types<'a>,
        caller: usize,
        source_arguments: &[syntax::Type],
    ) -> Check<usize> {
        let template = &self.templates[index];
        let function = template.function;
        if arguments.len() != function.type_parameters.len() {
            return Err(format!(
                "{} expects {} type arguments",
                function.name,
                function.type_parameters.len(),
            )
            .into());
        }
        for (ordinal, (&argument, domain)) in arguments
            .iter()
            .zip(&function.type_parameter_domains)
            .enumerate()
        {
            let Some(domain) = domain else { continue };
            let admitted = match domain {
                GenericDomain::Integer => argument.integer_range().is_some(),
                GenericDomain::UnsignedInteger => {
                    matches!(argument.integer_range(), Some((0, _)))
                }
                GenericDomain::Equatable => types.supports_equality(argument),
            };
            if !admitted {
                return Err(Error::new(
                    Code::TypeMismatch,
                    format!(
                        "{}: type argument for {} must satisfy {}, got {}",
                        function.name,
                        function.type_parameters[ordinal],
                        domain.name(),
                        types.describe(argument),
                    ),
                ));
            }
        }
        if let Some(&definition) = self.specializations.get(&(index, arguments.clone())) {
            return Ok(definition);
        }
        self.check_type_expansion(caller, index, source_arguments)?;
        let template = &self.templates[index];
        let function = template.function;
        let interface = template.interface;
        let parameters = function
            .type_parameters
            .iter()
            .map(String::as_str)
            .zip(arguments.iter().copied())
            .collect();
        let specialization = format!(
            "{}<{}>",
            function.name,
            arguments
                .iter()
                .map(|ty| types.describe(*ty))
                .collect::<Vec<_>>()
                .join(", "),
        );
        let use_interface_types = !std::ptr::eq(function, interface);
        let caller_scope = types.set_scope(template.provider);
        let caller_interface = types.set_interface(false);
        let signature = (|| {
            let implemented = Signature::with_parameters(
                function,
                types,
                &template.aliases,
                &parameters,
                template.provider.is_none(),
            )?;
            if !use_interface_types {
                return Ok(implemented);
            }
            types.set_interface(true);
            let interface_parameters = interface
                .type_parameters
                .iter()
                .map(String::as_str)
                .zip(arguments.iter().copied())
                .collect();
            let declared = Signature::with_parameters(
                interface,
                types,
                &TypeAliases::new(),
                &interface_parameters,
                false,
            )?;
            if declared.args != implemented.args || declared.result != implemented.result {
                return Err("provider signature differs from the contract".into());
            }
            Ok(declared)
        })();
        types.set_interface(caller_interface);
        types.set_scope(caller_scope);
        let signature = signature.map_err(|error: Error| error.with_context(&specialization))?;
        let definition = self.definitions.len();
        self.definitions
            .try_reserve(1)
            .map_err(|_| "could not grow function specialization storage")?;
        self.definitions.push(Definition {
            function,
            interface,
            signature,
            aliases: template.aliases.clone(),
            parameters,
            specialization: Some((specialization, arguments.clone())),
            provider: template.provider,
            use_interface_types,
            source_verified: template.source_verified,
            frame_threshold: None,
        });
        self.specializations.insert((index, arguments), definition);
        self.specialization_origins.insert(definition, index);
        Ok(definition)
    }

    fn check_type_expansion(
        &mut self,
        caller: usize,
        callee: usize,
        arguments: &[syntax::Type],
    ) -> Check<()> {
        let Some(&source) = self.specialization_origins.get(&caller) else {
            return Ok(());
        };
        let parameters = &self.templates[source].function.type_parameters;
        let mut added = Vec::new();
        for (target, argument) in arguments.iter().enumerate() {
            let mut pending = vec![(argument, false)];
            while let Some((argument, growing)) = pending.pop() {
                match argument {
                    syntax::Type::Named(name) => {
                        if let Some(parameter) = parameters.iter().position(|value| value == name) {
                            let from = (source, parameter);
                            let to = (callee, target);
                            let edges = self.type_dependencies.entry(from).or_default();
                            let previous = edges.get(&to).copied();
                            if previous.is_none() || previous == Some(false) && growing {
                                edges.insert(to, growing);
                                added.push((from, to, growing));
                            }
                        }
                    }
                    syntax::Type::Application(base, values) => {
                        pending.push((base, growing));
                        pending.extend(values.iter().map(|value| (value, true)));
                    }
                    syntax::Type::Slice(value)
                    | syntax::Type::Ref(value)
                    | syntax::Type::MutableRef(value)
                    | syntax::Type::Array(value, _)
                    | syntax::Type::NamedArray(value, _)
                    | syntax::Type::Option(value) => pending.push((value, true)),
                    syntax::Type::Result(success, failure) => {
                        pending.push((success, true));
                        pending.push((failure, true));
                    }
                    _ => {}
                }
            }
        }
        for (from, to, growing) in added {
            let mut pending = vec![(to, growing)];
            let mut visited = BTreeSet::new();
            while let Some((at, growing)) = pending.pop() {
                if at == from && growing {
                    return Err("generic recursion expands type arguments without bound".into());
                }
                if visited.insert((at, growing))
                    && let Some(edges) = self.type_dependencies.get(&at)
                {
                    pending.extend(edges.iter().map(|(&next, &edge)| (next, growing || edge)));
                }
            }
        }
        Ok(())
    }
}

type BindingScopes<'a> = BTreeMap<Option<&'a Coordinate>, TypeAliases<'a>>;

fn provider_import_scope<'a>(binding: &Binding<'a>) -> Option<&'a Coordinate> {
    (!binding.provider_scope.1.is_empty()).then_some(binding.provider_scope)
}

fn resolve_aliases<'a>(
    function: &'a Function,
    package_scope: Option<&'a Coordinate>,
    binding_scopes: &BindingScopes<'a>,
) -> Check<TypeAliases<'a>> {
    let mut aliases = TypeAliases::new();
    for (alias, contract) in &function.imports {
        let binding = binding_scopes
            .get(&package_scope)
            .and_then(|scope| scope.get(contract.as_str()))
            .copied()
            .ok_or_else(|| format!("{}: unknown contract {contract}", function.name))?;
        if aliases.insert(alias.as_str(), binding).is_some() {
            return Err(format!("{}: duplicate import alias {alias}", function.name).into());
        }
    }
    Ok(aliases)
}

#[cfg(test)]
pub fn elaborate<'a>(
    client: &'a syntax::Source,
    bindings: &[Binding<'a>],
    client_source_verified: bool,
) -> Result<ir::Program, String> {
    elaborate_package(client, bindings, client_source_verified, None, None, true)
        .map_err(Into::into)
}

pub(crate) fn elaborate_package<'a>(
    client: &'a syntax::Source,
    bindings: &[Binding<'a>],
    client_source_verified: bool,
    root: Option<(&str, truss::digest::Digest)>,
    caller_steps: Option<&Trace<'_>>,
    executable: bool,
) -> Check<ir::Program> {
    if !client.contracts.is_empty() || executable && !client.implementations.is_empty() {
        return Err("application contract declarations require an explicit package binding".into());
    }

    let mut binding_scopes = BindingScopes::new();
    for (index, binding) in bindings.iter().enumerate() {
        // An implemented contract has no manifest binding to import.
        if provider_import_scope(binding).is_none() {
            continue;
        }
        if binding_scopes
            .entry(binding.declaring)
            .or_default()
            .insert(binding.contract.name.as_str(), index)
            .is_some()
        {
            return Err(format!("duplicate contract binding {}", binding.contract.name).into());
        }
    }
    let mut types = Types::new(client, bindings, &binding_scopes)?;

    let provider_definition_ids = bindings
        .iter()
        .map(|b| b.provider_definition_id)
        .collect::<Vec<_>>();
    let model_dependencies = bindings
        .iter()
        .map(|binding| {
            binding_scopes
                .get(&Some(binding.contract_scope))
                .cloned()
                .unwrap_or_default()
        })
        .collect::<Vec<_>>();

    let mut registry = Functions::default();
    let mut imports = BTreeMap::new();
    let mut ordinary = BTreeMap::new();
    let mut provider_names = Vec::new();
    let mut provider_externals = Vec::new();
    let mut buffer_models = Vec::new();
    let mut proof_models = Vec::new();
    for (binding_index, binding) in bindings.iter().enumerate() {
        types.set_scope(Some(binding_index));
        // The editable provider shares the root package's lexical imports.
        let provider_import_scope = provider_import_scope(binding);
        let mut scope = BTreeMap::new();
        let contract = binding.contract;
        types.set_interface(true);
        proof_models.push(proof_models::collect(
            contract,
            Some(binding.provider),
            &mut types,
        )?);
        types.set_interface(false);
        if binding.provider.contract != contract.name
            || binding.provider.functions.len() != contract.functions.len()
        {
            return Err(format!(
                "{} must implement exactly the operations of {}",
                binding.provider.name, contract.name
            )
            .into());
        }
        for interface in &contract.functions {
            let provider = binding
                .provider
                .functions
                .iter()
                .find(|f| f.name == interface.name)
                .ok_or_else(|| {
                    format!("missing provider for {}.{}", contract.name, interface.name)
                })?;
            let key = (binding_index, interface.name.as_str());
            if imports.contains_key(&key) {
                return Err(format!(
                    "duplicate contract operation {}.{}",
                    contract.name, interface.name
                )
                .into());
            }
            let aliases = resolve_aliases(provider, provider_import_scope, &binding_scopes)?;
            if provider.type_parameters.len() != interface.type_parameters.len() {
                return Err(format!(
                    "provider generic arity for {}.{} differs from the contract",
                    contract.name, interface.name
                )
                .into());
            }
            if provider.type_parameter_domains != interface.type_parameter_domains {
                return Err(Error::new(
                    Code::TypeMismatch,
                    format!(
                        "provider generic domains for {}.{} differ from the contract",
                        contract.name, interface.name,
                    ),
                ));
            }
            if !interface.type_parameters.is_empty() {
                let target = registry.declare_template(Template {
                    function: provider,
                    interface,
                    aliases,
                    provider: Some(binding_index),
                    source_verified: false,
                })?;
                imports.insert(key, target);
                scope.insert(interface.name.as_str(), target);
                continue;
            }
            let index = registry.definitions.len();
            types.set_interface(true);
            let declared = Signature::new(interface, &mut types, &TypeAliases::new())?;
            types.set_interface(false);
            let implemented = Signature::new(provider, &mut types, &aliases)?;
            if declared.args != implemented.args || declared.result != implemented.result {
                return Err(format!(
                    "provider signature for {}.{} differs from the contract",
                    contract.name, interface.name
                )
                .into());
            }
            imports.insert(key, Callable::Concrete(index));
            scope.insert(interface.name.as_str(), Callable::Concrete(index));
            registry.definitions.push(Definition {
                function: provider,
                interface,
                signature: declared,
                aliases,
                parameters: TypeParameters::new(),
                specialization: None,
                provider: Some(binding_index),
                use_interface_types: true,
                source_verified: binding.frame_threshold.is_some(),
                frame_threshold: binding.frame_threshold,
            });
        }
        if let Some(model) = &contract.buffer_model {
            let [capacity, length, read, grow, append] = model.operations.each_ref().map(|name| {
                scope
                    .get(name.as_str())
                    .copied()
                    .and_then(Callable::concrete)
            });
            let [
                Some(capacity),
                Some(length),
                Some(read),
                Some(grow),
                Some(append),
            ] = [capacity, length, read, grow, append]
            else {
                return Err("buffer model names an undeclared contract operation".into());
            };
            check_buffer_read_shape(
                registry.definitions[read].interface,
                binding.contract_records,
            )?;
            buffer_models.push(ir::BufferModel {
                limit: model.limit,
                capacity,
                length,
                read,
                grow,
                append,
            });
        }
        for helper in &binding.provider.private_functions {
            let name = helper.name.as_str();
            if builtin(name) || types.constant(name).is_some() || scope.contains_key(name) {
                return Err(format!("duplicate or reserved function {name}").into());
            }
            let aliases = resolve_aliases(helper, provider_import_scope, &binding_scopes)?;
            let target = registry
                .declare(helper, aliases, Some(binding_index), false, &mut types)
                .map_err(|error| error.with_context(name))?;
            scope.insert(name, target);
        }
        provider_externals.push(collect_externals(
            &binding.provider.externals,
            &scope,
            &mut types,
            Some(binding),
        )?);
        provider_names.push(scope);
    }
    types.set_scope(None);
    for function in &client.functions {
        if builtin(&function.name) || ordinary.contains_key(function.name.as_str()) {
            return Err(format!("duplicate or reserved function {}", function.name).into());
        }
        let aliases = resolve_aliases(function, None, &binding_scopes)?;
        let target = registry
            .declare(function, aliases, None, client_source_verified, &mut types)
            .map_err(|error| error.with_context(&function.name))?;
        ordinary.insert(function.name.as_str(), target);
    }
    let externals = collect_externals(&client.externals, &ordinary, &mut types, None)?;
    let entry = match ordinary.get("main").copied() {
        Some(Callable::Concrete(id))
            if registry.definitions[id].signature.args.is_empty()
                && registry.definitions[id].signature.result == Ty::Unsigned(8)
                && !registry.definitions[id].signature.has_requirements =>
        {
            Some(id)
        }
        None if !executable => None,
        _ => return Err("expected a main() -> UInt8 entry point".into()),
    };

    let computed_references = std::cell::RefCell::new(BTreeMap::new());
    let mut functions = Vec::with_capacity(registry.definitions.len());
    let mut proof_lemmas = Vec::new();
    let fingerprint_compatibility = std::cell::Cell::new(false);
    let mut native_types = BTreeMap::new();
    while let Some(definition) = registry.definitions.get(functions.len()).cloned() {
        types.set_scope(definition.provider);
        let mut builder = Builder {
            erased_names: Default::default(),
            entry,
            definition: functions.len(),
            representation_scope: definition.provider,
            declaration_model_scope: None,
            declaration_digests: None,
            signature: &definition.signature,
            registry: &mut registry,
            ordinary: definition
                .provider
                .map_or(&ordinary, |id| &provider_names[id]),
            externals: definition
                .provider
                .map_or(&externals, |id| &provider_externals[id]),
            imports: &imports,
            proof_models: &proof_models,
            fingerprint_compatibility: &fingerprint_compatibility,
            provider_definition_ids: &provider_definition_ids,
            model_dependencies: &model_dependencies,
            computed_references: &computed_references,
            caller_steps,
            aliases: &definition.aliases,
            type_parameters: &definition.parameters,
            types: &mut types,
            locals: Vec::new(),
            mutable_locals: Vec::new(),
            cleanups: Vec::new(),
            has_proof: false,
            tracks_storage_contents: false,
            uses_stored_elements: false,
            uses_mapped_elements: false,
            counted_callee: std::cell::Cell::new(None),
            uses_indexed_reads: false,
            uses_record_reads: false,
            source_verified: definition.source_verified,
            calls: BTreeSet::new(),
        };
        if functions.is_empty() {
            proof_lemmas = builder.elaborate_proof_models()?;
        }
        if let Some(steps) = caller_steps
            && definition.provider.is_none()
        {
            steps.begin_caller(&definition.function.name);
        }
        let name = definition
            .specialization
            .as_ref()
            .map_or(definition.function.name.as_str(), |(name, _)| name.as_str());
        let mut lowered = builder
            .function(
                definition.function,
                definition.interface,
                definition.use_interface_types,
                definition.frame_threshold,
            )
            .map_err(|error| error.with_context(name))?;
        if let Some(steps) = caller_steps {
            steps.finish();
        }
        lowered.name = name.to_owned();
        if definition.provider.is_some()
            && let Some((_, arguments)) = &definition.specialization
            && let Some(root) = root
        {
            lowered.provider_specialization = Some(ir::ProviderSpecialization {
                operation: definition.function.name.clone(),
                arguments: arguments
                    .iter()
                    .map(|&argument| {
                        types.native_type_identity(argument, bindings, root, &mut native_types)
                    })
                    .collect(),
            });
        }
        functions.push(lowered);
    }
    for (id, family) in computed_references.into_inner() {
        functions[id].proof.computed_reference = Some(family);
    }
    check_stdout_preservation(&registry.definitions, &functions)?;
    if fingerprint_compatibility.get() {
        proof_lemmas.push(crate::proof::historical_fingerprint_model());
    }
    let payload_free_enums = types.payload_free_enums();
    let flat_scalar_records = types.flat_scalar_records(&payload_free_enums);
    let flat_scalar_variants =
        types.flat_scalar_variants(&flat_scalar_records, &payload_free_enums);
    let direct_record_fields = types.direct_record_fields(&flat_scalar_variants);
    Ok(ir::Program {
        functions,
        proof_lemmas,
        entry,
        owned_aggregates: types.owned_aggregates(),
        scalar_value_aggregates: types.scalar_value_aggregates(),
        flat_scalar_records,
        flat_scalar_variants,
        direct_record_fields,
        payload_free_enums,
        opaque_types: types.take_opaque_types(),
        resource_types: types.take_resource_types(),
        checked_integers: types.checked_integers,
        buffer_models,
        task_results: std::mem::take(&mut types.task_results),
        cancellation_token: types.cancellation_token,
        mutex_states: std::mem::take(&mut types.mutex_states),
        mutex_error: types.mutex_error,
        mutex_update: types.mutex_update,
    })
}

// A preserved stdout frame covers all body paths, including trap and cleanup
// paths. Until a published effect receipt exists, require the concrete source.
fn check_stdout_preservation(
    definitions: &[Definition<'_>],
    functions: &[ir::Function],
) -> Check<()> {
    let pending = definitions
        .iter()
        .enumerate()
        .filter_map(|(id, definition)| definition.signature.preserves_stdout.then_some(id))
        .collect();
    check_stdout_closure(functions, pending)
}

pub(crate) fn check_stdout_closure(
    functions: &[ir::Function],
    mut pending: Vec<usize>,
) -> Check<()> {
    let mut visited = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let function = &functions[id];
        if !crate::verify_image::block_uses_only_calls(&function.body, |callee| match callee {
            Callee::Function(target) => {
                pending.push(target);
                true
            }
            Callee::WriteErrorByte => true,
            Callee::External(
                Import::Read | Import::MemoryMap | Import::MemoryUnmap | Import::ErrnoValue,
            ) => true,
            _ => false,
        }) {
            return Err(Error::new(
                Code::UndeclaredEffect,
                format!(
                    "preserves_stdout cannot establish the host call effects of {}",
                    function.name
                ),
            ));
        }
    }
    Ok(())
}

fn check_buffer_read_shape(function: &Function, records: &[syntax::Record]) -> Check<()> {
    let record = match &function.result {
        syntax::Type::Named(name) => records.iter().find(|record| &record.name == name),
        _ => None,
    };
    let expected = [
        ("present", syntax::Type::Bool),
        ("value", syntax::Type::UInt8),
        ("initialized", syntax::Type::UnsignedWord),
    ];
    if record.is_some_and(|record| {
        record.fields.len() == expected.len()
            && record
                .fields
                .iter()
                .zip(expected)
                .all(|(field, (name, ty))| field.name == name && field.ty == ty)
    }) {
        Ok(())
    } else {
        Err("buffer model read must return present, value, and initialized fields".into())
    }
}

#[derive(Clone, Copy)]
struct Local {
    id: usize,
    ty: Ty,
    mutable: bool,
    proof_offset: Option<usize>,
    proof_entry: bool,
}

impl Local {
    fn observe(self, term: crate::proof::Term) -> crate::proof::Term {
        if self.proof_entry {
            crate::proof::Term::Old(Box::new(term))
        } else {
            term
        }
    }
}

use scope::Scope;

struct Cleanup {
    owner: Local,
    action: CleanupAction,
}

enum CleanupAction {
    Call(Callee),
    ReleaseStorage,
    CloseSender,
}

struct Builder<'a, 'ctx> {
    entry: Option<usize>,
    definition: usize,
    representation_scope: Option<usize>,
    declaration_model_scope: Option<usize>,
    declaration_digests: Option<std::cell::Cell<usize>>,
    erased_names: std::cell::RefCell<BTreeMap<String, usize>>,
    signature: &'ctx Signature,
    registry: &'ctx mut Functions<'a>,
    ordinary: &'ctx LocalFunctions<'a>,
    externals: &'ctx ExternalFunctions<'a>,
    imports: &'ctx ImportedFunctions<'a>,
    proof_models: &'ctx [proof_models::ContractModels<'a>],
    fingerprint_compatibility: &'ctx std::cell::Cell<bool>,
    provider_definition_ids: &'ctx [truss::digest::Digest],
    model_dependencies: &'ctx [BTreeMap<&'a str, usize>],
    computed_references: &'ctx std::cell::RefCell<BTreeMap<usize, usize>>,
    caller_steps: Option<&'ctx Trace<'ctx>>,
    aliases: &'ctx TypeAliases<'a>,
    type_parameters: &'ctx TypeParameters<'a>,
    types: &'ctx mut Types<'a>,
    locals: Vec<Ty>,
    mutable_locals: Vec<usize>,
    cleanups: Vec<Cleanup>,
    has_proof: bool,
    tracks_storage_contents: bool,
    uses_stored_elements: bool,
    uses_mapped_elements: bool,
    counted_callee: std::cell::Cell<Option<crate::proof::CallAggregate>>,
    uses_indexed_reads: bool,
    uses_record_reads: bool,
    source_verified: bool,
    calls: BTreeSet<usize>,
}

struct TypedBlock {
    block: ir::Block,
    /// A missing type means that all paths return from the function.
    value: Option<Ty>,
}

struct TypedExpr {
    expr: ir::Expr,
    returns: bool,
}

impl TypedExpr {
    fn new(ty: Ty, kind: ExprKind) -> Self {
        Self {
            expr: ir::Expr::new(ty, kind),
            returns: false,
        }
    }

    fn value(self) -> Check<ir::Expr> {
        if self.returns {
            return Err(
                "expression returns from the enclosing function before yielding a value".into(),
            );
        }
        Ok(self.expr)
    }
}

impl<'a> Builder<'a, '_> {
    fn elaborate_interface(
        &mut self,
        interface: &'a Function,
        proof: &mut crate::proof::FunctionProof,
    ) -> Check<()> {
        let mut spec_scope = Scope::new();
        for (id, parameter) in interface.params.iter().enumerate() {
            if spec_scope
                .insert(
                    &parameter.name,
                    Local {
                        id,
                        ty: self.signature.args[id],
                        mutable: false,
                        proof_offset: None,
                        proof_entry: false,
                    },
                )
                .is_some()
            {
                return Err(format!("duplicate interface parameter {}", parameter.name).into());
            }
        }
        for requirement in &interface.requires {
            proof.requires.push(self.proof_predicate(
                requirement,
                &spec_scope,
                ProofClause::Requirement,
            )?);
        }
        proof.ensures_locations = interface.ensures_locations.clone();
        proof.requirement_spans = interface.requirement_spans.clone();
        if let Some(ensures) = &interface.ensures {
            let result = self.declare(&mut spec_scope, "result", self.signature.result, false)?;
            spec_scope.proof_result = Some(result.id);
            proof.ensures = Some((
                result.id,
                self.proof_predicate(ensures, &spec_scope, ProofClause::Guarantee)?,
            ));
        }
        Ok(())
    }

    fn function(
        &mut self,
        function: &'a Function,
        interface: &'a Function,
        use_interface_types: bool,
        frame_threshold: Option<u64>,
    ) -> Check<ir::Function> {
        let mut scope = Scope::new();
        for (parameter, ty) in function.params.iter().zip(&self.signature.args) {
            self.declare(&mut scope, &parameter.name, *ty, false)?;
        }
        let mut proof = crate::proof::FunctionProof {
            stream_io: self.signature.stdin || self.signature.stdout || self.signature.stderr,
            terminates: interface.terminates,
            deterministic_bytes: interface.deterministic_bytes,
            no_trap: self.representation_scope.is_some() || interface.terminates,
            frame_threshold,
            body_end: function.body_end.clone(),
            writes: self
                .signature
                .access
                .iter()
                .enumerate()
                .filter_map(|(index, access)| access.write.then_some(index))
                .collect(),
            ..Default::default()
        };
        if !self.source_verified {
            let previous = self.types.set_interface(use_interface_types);
            self.elaborate_interface(interface, &mut proof)?;
            self.has_proof = proof.no_trap || proof.ensures.is_some() || !proof.requires.is_empty();
            self.types.set_interface(previous);
        }
        proof.exposes_indexed_reads = self.uses_indexed_reads;
        proof.exposes_record_reads = self.uses_record_reads;
        let body = function.body.as_ref().ok_or("function needs a body")?;
        let body = self.block(body, &scope, Some(self.signature.result))?;
        proof.tracks_storage_contents = self.tracks_storage_contents;
        proof.uses_stored_elements = self.uses_stored_elements;
        proof.uses_mapped_elements = self.uses_mapped_elements;
        proof.counted_callee = self.counted_callee.get();
        proof.uses_indexed_reads = self.uses_indexed_reads;
        proof.uses_record_reads = self.uses_record_reads;
        Ok(ir::Function {
            name: function.name.clone(),
            representation_scope: self.representation_scope,
            provider_specialization: None,
            parameters: function.params.len(),
            locals: std::mem::take(&mut self.locals),
            mutable_locals: std::mem::take(&mut self.mutable_locals),
            host_io: self.signature.host_io,
            reads: self
                .signature
                .access
                .iter()
                .enumerate()
                .filter_map(|(index, access)| access.read.then_some(index))
                .collect(),
            has_proof: self.has_proof,
            proof,
            calls: std::mem::take(&mut self.calls).into_iter().collect(),
            result: self.signature.result,
            borrowed_result: self.signature.borrowed_result,
            body: body.block,
        })
    }

    fn declare(
        &mut self,
        scope: &mut Scope<'a>,
        name: &'a str,
        ty: Ty,
        mutable: bool,
    ) -> Check<Local> {
        let local = Local {
            id: self.locals.len(),
            ty,
            mutable,
            proof_offset: None,
            proof_entry: false,
        };
        if scope.insert(name, local).is_some() {
            return Err(format!("duplicate local {name}").into());
        }
        self.locals.push(ty);
        if mutable {
            self.mutable_locals.push(local.id);
        }
        Ok(local)
    }

    fn block(
        &mut self,
        block: &'a Block,
        outer: &Scope<'a>,
        expected: Option<Ty>,
    ) -> Check<TypedBlock> {
        work::lower_block(self, block, outer, expected)
    }

    fn statement(
        &mut self,
        statement: &'a Statement,
        scope: &mut Scope<'a>,
        output: &mut Vec<Stmt>,
    ) -> Check<bool> {
        match statement {
            Statement::Defer { path, owner } => {
                let owner = lookup(scope, owner)?;
                self.register_cleanup(path, owner)?;
                output.push(Stmt::ScopeCheck(ir::ScopeCheck::LiveOwner(owner.id)));
                Ok(false)
            }
            Statement::ReturnUnit(span) => {
                require_type(Ty::Unit, Some(self.signature.result))?;
                self.emit_return(
                    output,
                    ir::Expr::new(Ty::Unit, ExprKind::Unit),
                    span.clone(),
                );
                Ok(true)
            }
            Statement::Assert(_) | Statement::Apply(_) if self.source_verified => Ok(false),
            Statement::Assert(expression) => {
                self.has_proof = true;
                output.push(Stmt::Assert(self.proof_predicate(
                    expression,
                    scope,
                    ProofClause::Assertion,
                )?));
                Ok(false)
            }
            Statement::Apply(expression) => {
                self.has_proof = true;
                output.push(self.apply_model_lemma(expression, scope)?);
                Ok(false)
            }
            _ => Err("executable statement requires an elaboration continuation".into()),
        }
    }

    fn register_cleanup(&mut self, path: &[String], owner: Local) -> Check<()> {
        self.check_pending_cleanup(owner.id)?;
        if path == ["close_sender"] {
            if !matches!(
                owner.ty,
                Ty::ChannelEndpoint {
                    end: ChannelEnd::Sender,
                    ..
                }
            ) {
                return Err("close_sender cleanup requires a sender".into());
            }
            self.cleanups.push(Cleanup {
                owner,
                action: CleanupAction::CloseSender,
            });
            return Ok(());
        }
        if path == ["release_storage"] {
            if !matches!(owner.ty, Ty::Storage { element } if !element.owned())
                || !self.signature.host_io
            {
                return Err("release_storage cleanup requires copyable storage and host_io".into());
            }
            self.cleanups.push(Cleanup {
                owner,
                action: CleanupAction::ReleaseStorage,
            });
            return Ok(());
        }
        if path == ["join"]
            && self.lookup_callable(path).is_none()
            && self.types.task_result(owner.ty) == Some(Ty::Unit)
        {
            if !self.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    "join cleanup requires host_io",
                ));
            }
            self.cleanups.push(Cleanup {
                owner,
                action: CleanupAction::Call(Callee::Join {
                    task: owner.ty,
                    result: Ty::Unit,
                }),
            });
            return Ok(());
        }
        if path == ["release_mutex"] && self.types.mutex_state(owner.ty).is_some() {
            if !self.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    "release_mutex cleanup requires host_io",
                ));
            }
            self.cleanups.push(Cleanup {
                owner,
                action: CleanupAction::Call(Callee::Mutex(MutexOperation::Release {
                    handle: owner.ty,
                })),
            });
            return Ok(());
        }
        let (callee, signature) = self.resolve_call(path)?;
        if !self.types.owned(owner.ty)
            || signature.args.as_slice() != [owner.ty]
            || signature.result != Ty::Unit
        {
            return Err(
                "defer requires a cleanup returning () and taking one named owned local by value"
                    .into(),
            );
        }
        self.check_call_effects(callee, &signature, path)?;
        self.cleanups.push(Cleanup {
            owner,
            action: CleanupAction::Call(callee),
        });
        Ok(())
    }

    fn check_pending_cleanup(&self, id: usize) -> Check<()> {
        if self.cleanups.iter().any(|cleanup| cleanup.owner.id == id) {
            return Err("cannot move, reassign, or defer a local with a pending cleanup".into());
        }
        Ok(())
    }

    fn temporary(&mut self, ty: Ty) -> usize {
        let local = self.locals.len();
        self.locals.push(ty);
        local
    }

    fn read_value(&self, local: usize, ty: Ty) -> ir::Expr {
        let kind = if self.types.owned(ty) {
            ExprKind::MoveLocal(local)
        } else {
            ExprKind::Local(local)
        };
        ir::Expr::new(ty, kind)
    }

    fn cleanup_value(
        &mut self,
        output: &mut Vec<Stmt>,
        value: ir::Expr,
        from: usize,
        returning: bool,
    ) -> ir::Expr {
        if self.cleanups.len() == from {
            return value;
        }
        let ty = value.ty;
        let saved = if ty == Ty::Unit {
            if !matches!(value.kind, ExprKind::Unit) {
                output.push(Stmt::Eval(value));
            }
            ir::Expr::new(Ty::Unit, ExprKind::Unit)
        } else {
            let local = self.temporary(ty);
            output.push(Stmt::Set(local, value));
            self.read_value(local, ty)
        };
        if returning {
            output.push(Stmt::ScopeCheck(ir::ScopeCheck::EndLoans));
        }
        for cleanup in self.cleanups[from..].iter().rev() {
            let owner = self.read_value(cleanup.owner.id, cleanup.owner.ty);
            let action = match cleanup.action {
                CleanupAction::Call(callee) => ExprKind::Call {
                    callee,
                    args: vec![owner],
                },
                CleanupAction::CloseSender => {
                    ExprKind::Channel(ChannelOperation::CloseSender(Box::new(owner)))
                }
                CleanupAction::ReleaseStorage => ExprKind::ReleaseStorage {
                    owner: Box::new(owner),
                    return_on_nonempty: false,
                },
            };
            output.push(Stmt::Eval(ir::Expr::new(Ty::Unit, action)));
        }
        saved
    }

    fn emit_return(
        &mut self,
        output: &mut Vec<Stmt>,
        value: ir::Expr,
        site: Option<Arc<SourceSpan>>,
    ) {
        let mut value = self.cleanup_value(output, value, 0, true);
        value.exit_span = site;
        output.push(Stmt::Return(value));
    }

    // Atomic source forms have no recursively elaborated child. Compound
    // forms are handled exclusively by the explicit continuation machine.
    fn expression_leaf(
        &mut self,
        source: &'a Expr,
        scope: &Scope<'a>,
        expected: Option<Ty>,
    ) -> Check<TypedExpr> {
        let result = match source {
            Expr::Unit => TypedExpr::new(Ty::Unit, ExprKind::Unit),
            Expr::Number(value) => {
                let ty = expected
                    .filter(|ty| integer(*ty))
                    .unwrap_or(Ty::Unsigned(64));
                self.integer_literal(ty, i128::from(*value))?
            }
            Expr::Negate(value) if matches!(value.as_ref(), Expr::Number(_)) => {
                let Expr::Number(magnitude) = value.as_ref() else {
                    unreachable!()
                };
                let ty = expected.unwrap_or(Ty::Signed(64));
                if !matches!(ty, Ty::Signed(_)) {
                    return Err(Error::new(
                        Code::TypeMismatch,
                        "negative integer literals require a signed type",
                    ));
                }
                self.integer_literal(ty, -i128::from(*magnitude))?
            }
            Expr::Bool(value) => TypedExpr::new(Ty::Bool, ExprKind::Number(u64::from(*value))),
            Expr::Name(name) => self.name_value(name, scope, expected)?,
            Expr::Length(value) if storage_local(value, scope).is_some() => TypedExpr::new(
                Ty::Unsigned(64),
                ExprKind::StorageExtent {
                    local: storage_local(value, scope).unwrap().id,
                    capacity: false,
                },
            ),
            Expr::Field(value, field)
                if field == "capacity" && storage_local(value, scope).is_some() =>
            {
                TypedExpr::new(
                    Ty::Unsigned(64),
                    ExprKind::StorageExtent {
                        local: storage_local(value, scope).unwrap().id,
                        capacity: true,
                    },
                )
            }
            Expr::Length(value) if matches!(value.as_ref(), Expr::Name(name) if scope.get(name).is_some_and(|local| local.ty == Ty::ByteRegion)) =>
            {
                let view = self.borrow_leaf(value, scope, false)?.value()?;
                TypedExpr::new(Ty::Unsigned(64), ExprKind::Len(Box::new(view)))
            }
            Expr::Length(value) if self.owned_projection(value, scope) => {
                self.read_owned_field(source, scope)?
            }
            Expr::Field(base, _) if self.owned_projection(base, scope) => {
                self.read_owned_field(source, scope)?
            }
            Expr::Field(base, name) if matches!(base.as_ref(), Expr::Name(qualifier) if !scope.contains_key(qualifier)) =>
            {
                let Expr::Name(qualifier) = base.as_ref() else {
                    unreachable!()
                };
                if let Some((ty, tag)) = self.types.constructor(Some(qualifier), expected, name)? {
                    self.empty_tag(ty, tag)?
                } else {
                    let base = self.name_value(qualifier, scope, None)?.value()?;
                    self.project(base, name)?
                }
            }
            Expr::SliceRange { .. } => return Err("a slice range requires a borrow".into()),
            _ => return Err("compound expression requires an elaboration continuation".into()),
        };
        if !result.returns {
            require_type(result.expr.ty, expected)?;
        }
        Ok(result)
    }

    fn name_value(
        &mut self,
        name: &str,
        scope: &Scope<'a>,
        expected: Option<Ty>,
    ) -> Check<TypedExpr> {
        if let Some(local) = scope.get(name) {
            self.check_pending_cleanup(local.id)?;
            Ok(TypedExpr {
                expr: self.read_value(local.id, local.ty),
                returns: false,
            })
        } else if let Some(value) = self.types.constant(name) {
            Ok(TypedExpr::new(value.ty, ExprKind::Number(value.bits)))
        } else if let Some((ty, tag)) = self.types.constructor(None, expected, name)? {
            self.empty_tag(ty, tag)
        } else {
            Err(format!("unknown name {name}").into())
        }
    }

    fn empty_tag(&self, ty: Ty, tag: Tag<'a>) -> Check<TypedExpr> {
        if !tag.fields.is_empty() {
            return Err(format!(
                "variant {} expects {} arguments",
                tag.name,
                tag.fields.len()
            )
            .into());
        }
        Ok(TypedExpr::new(
            ty,
            ExprKind::Pack {
                tag: Some(tag.index),
                fields: Vec::new(),
            },
        ))
    }

    fn integer_literal(&self, ty: Ty, value: i128) -> Check<TypedExpr> {
        let bits = ty.encode_integer(value).ok_or_else(|| {
            Error::new(
                Code::TypeMismatch,
                format!("integer literal {value} does not fit {ty:?}"),
            )
        })?;
        Ok(TypedExpr::new(ty, ExprKind::Number(bits)))
    }

    fn borrow_leaf(
        &mut self,
        place: &'a Expr,
        scope: &Scope<'a>,
        mutable: bool,
    ) -> Check<TypedExpr> {
        let record = match place {
            Expr::Name(name) => {
                matches!(
                    lookup(scope, name)?.ty,
                    Ty::Aggregate { .. } | Ty::RecordRef { .. }
                )
            }
            Expr::Field(..) | Expr::Length(_) => true,
            _ => false,
        };
        if record {
            let (local, field) = self.record_place(place, scope)?;
            if let Ty::Storage { element } = field.ty
                && self
                    .types
                    .resource_has_storage(local.ty.record_pointee().unwrap_or(local.ty))
                && !element.owned()
                && !mutable
            {
                self.require_declared_access(local.id, false)?;
                return Ok(TypedExpr::new(
                    Ty::Slice { element, mutable },
                    ExprKind::ReadBorrowedField {
                        local: local.id,
                        offset: field.offset,
                    },
                ));
            }
            if self.types.owns_fields(local.ty)
                && self.types.owned(field.ty)
                && !self.types.is_opaque_resource(field.ty)
            {
                return Err("borrow requires a copyable field of an owning record".into());
            }
            if matches!(field.ty, Ty::Array { .. }) {
                return self.record_array(local, field, mutable);
            }
            if !self.types.is_record(field.ty) {
                return Err("borrow requires a record place".into());
            }
            if mutable {
                self.require_record_mutability(local)?;
            }
            let Ty::Aggregate { id, words } = field.ty else {
                unreachable!()
            };
            return Ok(TypedExpr::new(
                Ty::RecordRef { id, words, mutable },
                ExprKind::BorrowRecord {
                    local: local.id,
                    offset: field.offset,
                },
            ));
        }

        let value =
            match place {
                Expr::Name(name) => {
                    let local = lookup(scope, name)?;
                    if mutable && !writable(local) {
                        return Err(format!("{name} cannot be borrowed mutably").into());
                    }
                    ir::Expr::new(local.ty, ExprKind::Local(local.id))
                }
                _ => return Err(
                    "borrow requires a record place, named sequence, or immutable array literal"
                        .into(),
                ),
            };
        let element = match value.ty {
            Ty::ByteRegion => Element::Unsigned(8),
            Ty::Storage { element } if !element.owned() => element,
            Ty::Storage { .. } => {
                return Err("storage containing owners cannot be borrowed as a slice".into());
            }
            ty => ty
                .sequence_element()
                .ok_or("slice borrow requires a sequence or byte region")?,
        };
        Ok(TypedExpr::new(
            Ty::Slice { element, mutable },
            ExprKind::Borrow(Box::new(value)),
        ))
    }

    fn owned_projection(&self, value: &Expr, scope: &Scope<'a>) -> bool {
        projection_root(value)
            .and_then(|name| scope.get(name))
            .is_some_and(|local| self.types.owned(local.ty))
    }

    fn read_owned_field(&self, source: &Expr, scope: &Scope<'a>) -> Check<TypedExpr> {
        let (local, field) = self.record_place(source, scope)?;
        if matches!(field.ty, Ty::Array { .. }) {
            return Err("inline array fields require indexing, length, or a borrow".into());
        }
        let kind = if self.types.owned(field.ty) {
            self.check_pending_cleanup(local.id)?;
            ExprKind::MoveField {
                local: local.id,
                offset: field.offset,
            }
        } else {
            ExprKind::ReadBorrowedField {
                local: local.id,
                offset: field.offset,
            }
        };
        Ok(TypedExpr::new(field.ty, kind))
    }

    fn require_record_mutability(&self, local: Local) -> Check<()> {
        if local.ty.borrow_mutability().unwrap_or(local.mutable) {
            Ok(())
        } else {
            Err("assignment or exclusive borrow requires a mutable record".into())
        }
    }

    fn projected_array(
        &self,
        source: &Expr,
        scope: &Scope<'a>,
        mutable: bool,
    ) -> Check<Option<ir::Expr>> {
        if !matches!(source, Expr::Field(..) | Expr::Length(_)) || !named_projection(source) {
            return Ok(None);
        }
        let (local, field) = self.record_place(source, scope)?;
        if matches!(field.ty, Ty::Array { .. }) {
            let view = self.record_array(local, field, mutable)?.value()?;
            Ok(Some(view))
        } else {
            Ok(None)
        }
    }

    fn record_array(&self, local: Local, field: Field, mutable: bool) -> Check<TypedExpr> {
        let Ty::Array { element, len } = field.ty else {
            return Err("record view requires an inline array field".into());
        };
        if mutable {
            self.require_record_mutability(local)?;
        }
        Ok(TypedExpr::new(
            Ty::Slice { element, mutable },
            ExprKind::RecordArray {
                local: local.id,
                offset: field.offset,
                len,
            },
        ))
    }

    fn field(&self, ty: Ty, name: &str) -> Check<Field> {
        self.types
            .record(ty)?
            .get(name)
            .copied()
            .ok_or_else(|| format!("record has no field {name}").into())
    }

    fn project(&self, base: ir::Expr, name: &str) -> Check<TypedExpr> {
        if self.types.strict_owner(base.ty) {
            return Err("owned record projection requires a named place".into());
        }
        let record = base.ty.record_pointee();
        let field = self.field(record.unwrap_or(base.ty), name)?;
        if self.types.owned(field.ty) {
            return Err("owned field extraction requires a named place".into());
        }
        if matches!(field.ty, Ty::Array { .. }) {
            return Err("inline array fields require indexing, length, or a borrow".into());
        }
        if record.is_some() {
            let (local, offset) = record_address(&base)
                .ok_or("borrowed record field requires an addressable record")?;
            self.require_declared_access(local, false)?;
            return Ok(TypedExpr::new(
                field.ty,
                ExprKind::ReadBorrowedField {
                    local,
                    offset: offset + field.offset,
                },
            ));
        }
        Ok(TypedExpr::new(
            field.ty,
            ExprKind::Project {
                base: Box::new(base),
                offset: field.offset,
            },
        ))
    }

    fn record_place(&self, target: &Expr, scope: &Scope<'a>) -> Check<(Local, Field)> {
        enum Projection<'a> {
            Field(&'a str),
            Borrow(bool),
        }
        let mut projections = Vec::new();
        let mut current = target;
        let mut local = loop {
            match current {
                Expr::Name(name) => break lookup(scope, name)?,
                Expr::Field(base, name) => {
                    projections.push(Projection::Field(name));
                    current = base;
                }
                Expr::Length(base) => {
                    projections.push(Projection::Field("len"));
                    current = base;
                }
                Expr::Borrow(base) | Expr::BorrowMutable(base) => {
                    projections.push(Projection::Borrow(matches!(
                        current,
                        Expr::BorrowMutable(_)
                    )));
                    current = base;
                }
                _ => return Err("expected a named record or its field".into()),
            }
        };
        let mut field = Field {
            ty: local.ty.record_pointee().unwrap_or(local.ty),
            offset: local.proof_offset.unwrap_or(0),
        };
        while let Some(projection) = projections.pop() {
            match projection {
                Projection::Field(name) => {
                    let next = if let Some(binding) = scope.proof_refinement {
                        self.types
                            .model_refinement_record(field.ty, binding)?
                            .get(name)
                            .copied()
                            .ok_or_else(|| format!("record has no field {name}"))?
                    } else {
                        self.field(field.ty, name)?
                    };
                    field = Field {
                        ty: next.ty,
                        offset: next
                            .offset
                            .checked_add(field.offset)
                            .ok_or("record projection exceeds the address space")?,
                    };
                }
                Projection::Borrow(true) => self.require_record_mutability(local)?,
                Projection::Borrow(false) => {
                    if let Ty::RecordRef { id, words, .. } = local.ty {
                        local.ty = Ty::RecordRef {
                            id,
                            words,
                            mutable: false,
                        };
                    } else {
                        local.mutable = false;
                    }
                }
            }
        }
        Ok((local, field))
    }

    fn finish_try(&mut self, value: ir::Expr, span: Option<Arc<SourceSpan>>) -> Check<TypedExpr> {
        const BAD_RESULT: &str =
            "try requires a Result with the same error type as this function's result";
        let output = self.signature.result;
        let (_, error) = self.types.result_payloads(output).ok_or(BAD_RESULT)?;
        let (success, input_error) = self.types.result_payloads(value.ty).ok_or(BAD_RESULT)?;
        if input_error != error {
            return Err(BAD_RESULT.into());
        }

        let success_local = self.temporary(success);
        let success_body = ir::Block {
            statements: vec![],
            tail: Some(Box::new(self.read_value(success_local, success))),
        };
        let mut error_body = ir::Block {
            statements: vec![],
            tail: None,
        };
        let frame = matches!(value.ty, Ty::FrameResult(_));
        let error_local = (!frame).then(|| self.temporary(error));
        let returned = if matches!(output, Ty::FrameResult(_)) {
            ir::Expr::new(output, ExprKind::ResultError)
        } else {
            let payload = error_local.map_or_else(
                || {
                    ir::Expr::new(
                        error,
                        ExprKind::Pack {
                            tag: Some(0),
                            fields: vec![],
                        },
                    )
                },
                |local| self.read_value(local, error),
            );
            ir::Expr::new(
                output,
                ExprKind::Pack {
                    tag: Some(1),
                    fields: vec![(1, payload)],
                },
            )
        };
        self.emit_return(&mut error_body.statements, returned, span);
        let kind = if frame {
            ExprKind::MatchResult {
                value: Box::new(value),
                success: success_local,
                success_body,
                error_body,
            }
        } else {
            ExprKind::MatchTag {
                value: Box::new(value),
                arms: vec![
                    ir::TagArm {
                        tag: 0,
                        bindings: vec![(success_local, 1)],
                        body: success_body,
                    },
                    ir::TagArm {
                        tag: 1,
                        bindings: vec![(error_local.expect("tagged result binds an error"), 1)],
                        body: error_body,
                    },
                ],
            }
        };
        Ok(TypedExpr::new(success, kind))
    }

    fn channel_operation(
        &mut self,
        name: &str,
        types: &[syntax::Type],
        args: &'a [Expr],
        scope: &Scope<'a>,
    ) -> Check<Option<TypedExpr>> {
        let (result, operation) = match name {
            "try_receive" | "request_receiver_close" => {
                let ([], [Expr::Name(local)]) = (types, args) else {
                    return Err(format!("{name} requires one named receiver").into());
                };
                let receiver = lookup(scope, local)?;
                let Ty::ChannelEndpoint {
                    element,
                    end: ChannelEnd::Receiver,
                } = receiver.ty
                else {
                    return Err(format!("{name} requires a receiver").into());
                };
                if name == "try_receive" {
                    (
                        self.types.channel_type("ReceiveResult", element)?,
                        ChannelOperation::Receive {
                            receiver: receiver.id,
                            element,
                        },
                    )
                } else {
                    (
                        Ty::Unit,
                        ChannelOperation::RequestClose {
                            receiver: receiver.id,
                            element,
                        },
                    )
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(TypedExpr::new(result, ExprKind::Channel(operation))))
    }

    fn storage_operation(
        &mut self,
        name: &str,
        types: &[syntax::Type],
        args: &'a [Expr],
        scope: &Scope<'a>,
    ) -> Check<Option<TypedExpr>> {
        let value = match name {
            "pop_initialized" => {
                let ([], [owner]) = (types, args) else {
                    return Err("pop_initialized requires one mutable named storage owner".into());
                };
                let (local, element) = self.mutable_storage(owner, scope, name)?;
                let result = self.types.option(element.ty())?;
                TypedExpr::new(result, ExprKind::PopStorage { local, element })
            }
            "transfer_initialized" => {
                let ([], [source, destination]) = (types, args) else {
                    return Err(
                        "transfer_initialized requires two mutable named storage owners".into(),
                    );
                };
                let (source, element) = self.mutable_storage(source, scope, name)?;
                let (destination, target) = self.mutable_storage(destination, scope, name)?;
                if source == destination || element != target {
                    return Err(
                        "transfer_initialized requires distinct owners with the same element type"
                            .into(),
                    );
                }
                TypedExpr::new(
                    Ty::Bool,
                    ExprKind::TransferStorage {
                        source,
                        destination,
                        element,
                    },
                )
            }
            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    fn mutable_storage(
        &self,
        owner: &Expr,
        scope: &Scope<'a>,
        name: &str,
    ) -> Check<(usize, Element)> {
        let local = storage_local(owner, scope)
            .filter(|local| local.mutable)
            .ok_or_else(|| format!("{name} requires a mutable named storage owner"))?;
        let Ty::Storage { element } = local.ty else {
            unreachable!()
        };
        Ok((local.id, element))
    }

    // These adapters either accept named places or reject the shape without
    // visiting it. Every operand-taking call is scheduled by elaborate_calls.
    fn atomic_call(
        &mut self,
        path: &[String],
        types: &[syntax::Type],
        args: &'a [Expr],
        scope: &Scope<'a>,
        expected: Option<Ty>,
    ) -> Check<TypedExpr> {
        let [name] = path else {
            return Err(format!("unknown function {}", path.join(".")).into());
        };
        if let Some(value) = self.channel_operation(name, types, args, scope)? {
            return Ok(value);
        }
        if let Some(value) = self.storage_operation(name, types, args, scope)? {
            return Ok(value);
        }
        if !types.is_empty() {
            return Err(format!("{name} is not a generic function").into());
        }
        match name.as_str() {
            "request_cancellation" => self.request_cancellation(args, scope),
            "share_mutex" | "snapshot_mutex" | "try_update_mutex" => {
                self.mutex_call(name, args, scope)
            }
            "consume" => {
                let [Expr::Name(name)] = args else {
                    return Err("consume requires a named resource owner".into());
                };
                let local = lookup(scope, name)?;
                self.check_pending_cleanup(local.id)?;
                if !self.types.can_consume(local.ty) {
                    return Err("consume requires a resource belonging to this provider".into());
                }
                Ok(TypedExpr::new(Ty::Unit, ExprKind::Consume(local.id)))
            }
            "Error" => {
                let ty = expected.unwrap_or(self.signature.result);
                let Ty::FrameResult(id) = ty else {
                    return Err("Error needs a contextual Result type".into());
                };
                let [Expr::Name(tag)] = args else {
                    return Err("Error requires a variant of the associated error type".into());
                };
                if !self.types.frame_error_tag(id, tag) {
                    return Err("Error requires a variant of the associated error type".into());
                }
                Ok(TypedExpr::new(ty, ExprKind::ResultError))
            }
            "Success" => Err("Success needs a contextual Result type".into()),
            "read_byte" => {
                if !args.is_empty() || !self.signature.stdin {
                    let code = if args.is_empty() {
                        Code::UndeclaredEffect
                    } else {
                        Code::Elaboration
                    };
                    return Err(Error::new(code, "read_byte() requires a read_stdin effect"));
                }
                Ok(TypedExpr::new(
                    Ty::Unsigned(16),
                    ExprKind::Call {
                        callee: Callee::ReadByte,
                        args: Vec::new(),
                    },
                ))
            }
            _ => Err(format!("unknown function {name}").into()),
        }
    }

    fn mutex_call(&mut self, name: &str, args: &'a [Expr], scope: &Scope<'a>) -> Check<TypedExpr> {
        let (operation, result, argument) = match (name, args) {
            (
                "share_mutex" | "snapshot_mutex" | "try_update_mutex",
                [Expr::Name(owner), rest @ ..],
            ) => {
                let owner = lookup(scope, owner)?;
                let handle = owner.ty;
                let state = self
                    .types
                    .mutex_state(handle)
                    .ok_or("mutex operation requires a named handle")?;
                let Ty::Aggregate { id, words: 1 } = handle else {
                    unreachable!()
                };
                let borrowed = || {
                    ir::Expr::new(
                        Ty::RecordRef {
                            id,
                            words: 1,
                            mutable: false,
                        },
                        ExprKind::BorrowRecord {
                            local: owner.id,
                            offset: 0,
                        },
                    )
                };
                match (name, rest) {
                    ("share_mutex", []) => (
                        MutexOperation::Share { handle },
                        self.types.option(handle)?,
                        borrowed(),
                    ),
                    ("snapshot_mutex", []) => (
                        MutexOperation::Snapshot { handle },
                        self.types.option(state)?,
                        borrowed(),
                    ),
                    ("try_update_mutex", [Expr::Name(update)]) => {
                        let callback = self.mutex_callback(update, state, true)?;
                        (
                            MutexOperation::Update { handle, callback },
                            self.types.mutex_update(),
                            borrowed(),
                        )
                    }
                    _ => return Err(format!("invalid arguments for {name}").into()),
                }
            }
            _ => return Err(format!("invalid arguments for {name}").into()),
        };
        if operation.host_io() && !self.signature.host_io {
            return Err(Error::new(
                Code::UndeclaredEffect,
                format!("{name} requires host_io"),
            ));
        }
        Ok(TypedExpr::new(
            result,
            ExprKind::Call {
                callee: Callee::Mutex(operation),
                args: vec![argument],
            },
        ))
    }

    fn mutex_callback(&mut self, name: &str, state: Ty, mutable: bool) -> Check<usize> {
        const BAD_CALLBACK: &str =
            "mutex callbacks require a named terminating function taking only the state borrow";
        let Ty::Aggregate { id, words } = state else {
            return Err(BAD_CALLBACK.into());
        };
        let callback = self
            .ordinary
            .get(name)
            .copied()
            .and_then(Callable::concrete)
            .ok_or(BAD_CALLBACK)?;
        let definition = &self.registry.definitions[callback];
        let signature = &definition.signature;
        let borrow = Ty::RecordRef { id, words, mutable };
        let result = if mutable { Ty::Unit } else { Ty::Bool };
        if Some(callback) == self.entry
            || signature.args.as_slice() != [borrow]
            || signature.result != result
            || signature.stdin
            || signature.stdout
            || signature.stderr
            || signature.host_io
            || signature.has_requirements
            || !definition.interface.terminates
        {
            return Err(BAD_CALLBACK.into());
        }
        self.calls.insert(callback);
        Ok(callback)
    }

    fn request_cancellation(&self, args: &[Expr], scope: &Scope<'a>) -> Check<TypedExpr> {
        let [Expr::Name(name)] = args else {
            return Err("request_cancellation requires a named scoped task".into());
        };
        if !self.signature.host_io {
            return Err(Error::new(
                Code::UndeclaredEffect,
                "request_cancellation requires host_io",
            ));
        }
        let owner = lookup(scope, name)?;
        let Ty::Aggregate { id, words: 1 } = owner.ty else {
            return Err("request_cancellation requires a scoped task".into());
        };
        if self.types.task_result(owner.ty).is_none() {
            return Err("request_cancellation requires a scoped task".into());
        }
        let reference = Ty::RecordRef {
            id,
            words: 1,
            mutable: false,
        };
        Ok(TypedExpr::new(
            Ty::Unit,
            ExprKind::Call {
                callee: Callee::RequestCancellation { task: owner.ty },
                args: vec![ir::Expr::new(
                    reference,
                    ExprKind::BorrowRecord {
                        local: owner.id,
                        offset: 0,
                    },
                )],
            },
        ))
    }

    fn lookup_callable(&self, path: &[String]) -> Option<Callable> {
        match path {
            [name] => self.ordinary.get(name.as_str()),
            [alias, member] => self
                .aliases
                .get(alias.as_str())
                .and_then(|binding| self.imports.get(&(*binding, member.as_str()))),
            _ => None,
        }
        .copied()
    }

    fn resolve_call(&self, path: &[String]) -> Check<(Callee, Signature)> {
        let external = match path {
            [name] => self.externals.get(name.as_str()),
            _ => None,
        };
        let (callee, signature) = if let Some((import, signature)) = external {
            (Callee::External(*import), signature.clone())
        } else {
            let index = match self.lookup_callable(path) {
                Some(Callable::Concrete(index)) => index,
                Some(Callable::Generic(_)) => {
                    return Err(
                        format!("{} requires explicit type arguments", path.join(".")).into(),
                    );
                }
                None => return Err(format!("unknown function {}", path.join(".")).into()),
            };
            if Some(index) == self.entry {
                return Err("calls to the process entry point are unsupported".into());
            }
            (
                Callee::Function(index),
                self.registry.definitions[index].signature.clone(),
            )
        };
        Ok((callee, signature))
    }

    fn check_call_effects(
        &mut self,
        callee: Callee,
        signature: &Signature,
        path: &[String],
    ) -> Check<()> {
        if signature.stdin && !self.signature.stdin
            || signature.stdout && !self.signature.stdout
            || signature.stderr && !self.signature.stderr
            || signature.host_io && !self.signature.host_io
        {
            return Err(Error::new(
                Code::UndeclaredEffect,
                format!(
                    "{} requires host I/O effects that the caller lacks",
                    path.join(".")
                ),
            ));
        }
        if let Callee::Function(index) = callee {
            self.has_proof |= signature.has_requirements;
            self.calls.insert(index);
        }
        Ok(())
    }

    fn require_declared_access(&self, local: usize, write: bool) -> Check<()> {
        if let Some(access) = self.signature.access.get(local)
            && self.signature.args[local].borrow_mutability().is_some()
            && if write { !access.write } else { !access.read }
        {
            let effect = if write { "write" } else { "read" };
            let storage = if self.signature.args[local].record_pointee().is_some() {
                "record"
            } else {
                "slice"
            };
            return Err(Error::new(
                Code::UndeclaredEffect,
                format!("{storage} access requires a declared {effect} effect"),
            ));
        }
        Ok(())
    }
}

fn record_address(value: &ir::Expr) -> Option<(usize, usize)> {
    match value.kind {
        ExprKind::Local(local) => Some((local, 0)),
        ExprKind::BorrowRecord { local, offset } => Some((local, offset)),
        _ => None,
    }
}

fn named_projection(value: &Expr) -> bool {
    projection_root(value).is_some()
}

fn projection_root(mut value: &Expr) -> Option<&str> {
    loop {
        match value {
            Expr::Name(name) => return Some(name),
            Expr::Field(base, _)
            | Expr::Length(base)
            | Expr::Borrow(base)
            | Expr::BorrowMutable(base) => value = base,
            _ => return None,
        }
    }
}

fn storage_local(value: &Expr, scope: &Scope<'_>) -> Option<Local> {
    let Expr::Name(name) = value else {
        return None;
    };
    scope
        .get(name.as_str())
        .copied()
        .filter(|local| matches!(local.ty, Ty::Storage { .. }))
}

fn writable(local: Local) -> bool {
    matches!(local.ty, Ty::Slice { mutable: true, .. })
        || matches!(
            local.ty,
            Ty::Array { .. } | Ty::ByteRegion | Ty::Storage { .. }
        ) && local.mutable
}

fn lookup(scope: &Scope<'_>, name: &str) -> Check<Local> {
    scope
        .get(name)
        .copied()
        .ok_or_else(|| format!("unknown name {name}").into())
}

pub(crate) fn integer_type(name: &str) -> Option<Ty> {
    Some(match name {
        "UInt8" => Ty::Unsigned(8),
        "UInt16" => Ty::Unsigned(16),
        "UInt32" => Ty::Unsigned(32),
        "UInt64" | "UnsignedWord" => Ty::Unsigned(64),
        "Int8" => Ty::Signed(8),
        "Int16" => Ty::Signed(16),
        "Int32" => Ty::Signed(32),
        "Int64" | "SignedWord" => Ty::Signed(64),
        _ => return None,
    })
}

fn integer(ty: Ty) -> bool {
    ty.integer_bits().is_some()
}

pub(crate) fn is_integer_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Number(_) => true,
        Expr::Negate(value) => matches!(value.as_ref(), Expr::Number(_)),
        _ => false,
    }
}

pub(crate) fn builtin(name: &str) -> bool {
    integer_type(name).is_some()
        || integer_intrinsic(name).is_some()
        || matches!(
            name,
            "ArithmeticError"
                | "parallel_each"
                | "Task"
                | "Cancellation"
                | "Mutex"
                | "MutexError"
                | "MutexUpdate"
                | "mutex"
                | "share_mutex"
                | "snapshot_mutex"
                | "try_update_mutex"
                | "release_mutex"
                | "request_cancellation"
                | "cancellation_requested"
                | "reinterpret_bits"
                | "checked_convert"
                | "Channel"
                | "Sender"
                | "Receiver"
                | "SendResult"
                | "ReceiveResult"
                | "ReceiverCloseResult"
                | "channel"
                | "try_send"
                | "try_receive"
                | "close_sender"
                | "request_receiver_close"
                | "try_close_receiver"
                | "Storage"
                | "AllocationError"
                | "allocate"
                | "initialize_next"
                | "try_initialize_next"
                | "pop_initialized"
                | "transfer_initialized"
                | "release_storage"
                | "release_empty_storage"
        )
        || bit_operation(name).is_some()
        || matches!(
            name,
            "read_byte"
                | "write_byte"
                | "write_error_byte"
                | "Success"
                | "Error"
                | "to_natural"
                | "consume"
                | "same_bytes"
        )
}

fn integer_intrinsic(name: &str) -> Option<(Binary, bool, bool)> {
    let (checked, op) = if let Some(op) = name.strip_prefix("checked_") {
        (true, op)
    } else {
        (false, name.strip_prefix("wrapping_")?)
    };
    let (op, unary) = match op {
        "add" => (Binary::Add, false),
        "subtract" => (Binary::Subtract, false),
        "multiply" => (Binary::Multiply, false),
        "negate" => (Binary::Subtract, true),
        "divide" if checked => (Binary::Divide, false),
        "modulo" if checked => (Binary::Modulo, false),
        _ => return None,
    };
    Some((op, checked, unary))
}

fn bit_operation(name: &str) -> Option<Binary> {
    Some(match name {
        "bitwise_and" => Binary::BitAnd,
        "bitwise_or" => Binary::BitOr,
        "bitwise_xor" | "bitwise_not" => Binary::BitXor,
        "shift_left" => Binary::ShiftLeft,
        "shift_right" => Binary::ShiftRight,
        _ => return None,
    })
}

fn require_type(actual: Ty, expected: Option<Ty>) -> Check<()> {
    if let Some(expected) = expected
        && actual != expected
    {
        return Err(Error::new(
            Code::TypeMismatch,
            format!("expected {expected:?}, got {actual:?}"),
        ));
    }
    Ok(())
}

fn array_type(len: usize, expected: Option<Ty>) -> Check<Ty> {
    let element = match expected {
        Some(Ty::Array { element, .. }) => element,
        _ => Element::Unsigned(8),
    };
    let ty = Ty::Array { element, len };
    require_type(ty, expected)?;
    Ok(ty)
}

fn join(left: Option<Ty>, right: Option<Ty>) -> Check<Option<Ty>> {
    if let (Some(left), Some(right)) = (left, right) {
        require_type(left, Some(right))?;
    }
    let ty = left.or(right);
    if ty.is_some_and(|ty| matches!(ty, Ty::Array { .. }) || ty.borrow_mutability().is_some()) {
        return Err("branch values must not carry borrowed or owned storage".into());
    }
    Ok(ty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{core_validate, parser::parse_source, proof, proof_cache::Cache};

    #[test]
    fn generic_functions_check_contracts_and_share_canonical_instances() {
        let source = parse_source(
            r#"
record Pair<Item> { left: Item, right: Item }

function identity<Item>(value: Item) -> Item { value }

function pair<Item>(value: Item) -> Pair<Item> {
    let first: Item = identity<Item>(value)
    Pair { left: first, right: value }
}

function decrement<Number>(value: Number) -> Number
    requires value > 0
    ensures result == value - 1
    terminates
{
    value - Number(1)
}

function main() -> UInt8 {
    let wide = identity<UnsignedWord>(19)
    let another = identity<UInt64>(20)
    let output = pair<UInt8>(decrement<UInt8>(42))
    if wide < another and output.left == 41 { 0 } else { 1 }
}
"#,
        )
        .unwrap();
        let program = elaborate(&source, &[], false).unwrap();
        core_validate::validate(&program).unwrap();
        proof::verify(&program, &mut Cache::default()).unwrap();
        let names: Vec<_> = program
            .functions
            .iter()
            .map(|item| item.name.as_str())
            .collect();
        assert_eq!(
            names,
            [
                "main",
                "identity<UInt64>",
                "pair<UInt8>",
                "decrement<UInt8>",
                "identity<UInt8>"
            ]
        );
    }

    #[test]
    fn generic_functions_reject_invalid_instantiations_and_bound_expansion() {
        for (call, expected) in [
            ("identity(1)", "requires explicit type arguments"),
            ("identity<UInt8, UInt8>(1)", "expects 1 type arguments"),
            ("identity<&Slice<UInt8>>(&\"x\")", "must be by-value types"),
            ("UInt8<Bool>(0)", "is not a generic function"),
            (
                "if subtract<Bool>(true) { 0 } else { 1 }",
                "requires integers",
            ),
            (
                "unsigned<Int16>(1)",
                "type argument for Item must satisfy UnsignedInteger",
            ),
            (
                "integer<Bool>(true)",
                "type argument for Item must satisfy Integer",
            ),
            (
                "expand<UInt8>(1)",
                "generic recursion expands type arguments",
            ),
        ] {
            let source = parse_source(&format!(
                r#"
record Wrapped<Inner> {{ tag: UInt8 }}
function identity<Item>(value: Item) -> Item {{ value }}
function subtract<Item>(value: Item) -> Item {{ value - value }}
function unsigned<Item: UnsignedInteger>(value: Item) -> UInt8 {{ 0 }}
function integer<Item: Integer>(value: Item) -> UInt8 {{ 0 }}
function expand<Item>(value: UInt8) -> UInt8 {{ expand<Wrapped<Item>>(value) }}
function main() -> UInt8 {{ {call} }}
"#
            ))
            .unwrap();
            let error = elaborate(&source, &[], false).unwrap_err();
            assert!(error.contains(expected), "{call}: {error}");
        }
    }

    #[test]
    fn private_generic_functions_keep_their_scope_and_proof_obligations() {
        let contract = parse_source(
            r#"
contract Subtract {
    function decrement(value: UInt8) -> UInt8
        requires value > 0
        ensures result == value - 1
        terminates
}
"#,
        )
        .unwrap();
        let provider = parse_source(
            r#"
implementation Decrement of Subtract {
    const STEP: UInt8 = 1

    private function decrease<Number>(value: Number) -> Number
        requires value > 0
        ensures result == value - STEP
        terminates
    {
        value - Number(STEP)
    }

    function decrement(value: UInt8) -> UInt8 { decrease<UInt8>(value) }
}
"#,
        )
        .unwrap();
        let coordinate = ("test/decrement".to_owned(), "1.0.0".to_owned());
        let binding = Binding {
            contract: &contract.contracts[0],
            contract_records: &[],
            contract_enums: &[],
            contract_constants: &[],
            provider: &provider.implementations[0],
            frame_threshold: None,
            declaring: None,
            contract_scope: &coordinate,
            provider_scope: &coordinate,
            provider_definition_id: truss::digest::Digest::from_bytes([0; 32]),
        };
        for (value, admitted) in [(42, true), (0, false)] {
            let app = parse_source(&format!(
                "function main() -> UInt8 imports S = Subtract {{ S.decrement({value}) }}"
            ))
            .unwrap();
            let program = elaborate(&app, std::slice::from_ref(&binding), false).unwrap();
            core_validate::validate(&program).unwrap();
            let checked = proof::verify(&program, &mut Cache::default());
            assert_eq!(checked.is_ok(), admitted, "{checked:?}");
            assert!(
                program
                    .functions
                    .iter()
                    .any(|item| item.name == "decrease<UInt8>")
            );
        }
    }

    #[test]
    fn nominal_resources_require_release_or_transfer_on_every_returning_path() {
        let contract = parse_source(
            r#"
contract Handles {
    opaque resource type Handle
    opaque owned type Marker
    function open(value: UInt8) -> Handle terminates
    function close(handle: Handle) -> UInt8 terminates
    function peek(handle: &Handle) -> UInt8 effects { read(handle) } terminates
    function ignore_marker(marker: Marker) -> () terminates
}
"#,
        )
        .unwrap();
        let provider = parse_source(
            r#"
implementation HandlesProvider of Handles {
    representation Handle { value: UInt8 }
    representation Marker { value: UInt8 }
    function open(value: UInt8) -> Handle { Handle { value: value } }
    function close(handle: Handle) -> UInt8 {
        let value = handle.value
        consume(handle);
        value
    }
    function peek(handle: &Handle) -> UInt8 { handle.value }
    function ignore_marker(marker: Marker) -> () {}
}
"#,
        )
        .unwrap();
        let coordinate = ("test/handles".to_owned(), "1.0.0".to_owned());
        let bindings = [Binding {
            contract: &contract.contracts[0],
            contract_records: &[],
            contract_enums: &[],
            contract_constants: &[],
            provider: &provider.implementations[0],
            frame_threshold: None,
            declaring: None,
            contract_scope: &coordinate,
            provider_scope: &coordinate,
            provider_definition_id: truss::digest::Digest::from_bytes([0; 32]),
        }];
        let valid = parse_source(
            r#"
function forward(handle: H.Handle) -> H.Handle imports H = Handles { handle }

function take(handle: H.Handle, code: UInt8) -> UInt8 imports H = Handles {
    H.close(handle);
    code
}

function returns_before_acquiring(stop: Bool) -> UInt8 imports H = Handles {
    take(if stop { return 0 } else { H.open(42) }, 1)
}

function add(left: UInt8, right: UInt8) -> UInt8 { left + right }

function returns_with_pending_number(stop: Bool) -> UInt8 {
    add(1, if stop { return 0 } else { 2 })
}

function main() -> UInt8 imports H = Handles {
    let mutable handle = H.open(42)
    handle = forward(handle)
    let mutable attempts: UInt8 = 0
    while attempts < 2 {
        let other = H.open(attempts)
        H.close(other);
        attempts = attempts + 1
    }
    if H.peek(&handle) != 42 { return H.close(handle) }
    H.close(handle)
}
"#,
        )
        .unwrap();
        let mut program = elaborate(&valid, &bindings, false).unwrap();
        core_validate::validate(&program).unwrap();
        proof::verify(&program, &mut Cache::default()).unwrap();

        // A typed core using the wrong provider identity cannot retire the handle.
        let close = program
            .functions
            .iter_mut()
            .find(|function| function.name == "close")
            .unwrap();
        close.body = ir::Block {
            statements: vec![Stmt::Eval(ir::Expr::new(Ty::Unit, ExprKind::Consume(0)))],
            tail: Some(Box::new(ir::Expr::new(
                Ty::Unsigned(8),
                ExprKind::Number(0),
            ))),
        };
        close.representation_scope = Some(1);
        let error = core_validate::validate(&program).unwrap_err();
        assert!(error.contains("private opaque representation"), "{error}");

        for (body, expected) in [
            ("H.open(0); 0", "discarded expression owns a resource"),
            (
                "let handle = H.open(0)\n0",
                "must be released or transferred before returning",
            ),
            (
                "let handle = H.open(0)\nif H.peek(&handle) == 0 { return 0 }\nH.close(handle)",
                "must be released or transferred before returning",
            ),
            (
                "let mutable handle = H.open(0)\nhandle = H.open(1)\nH.close(handle)",
                "assignment would discard the resource",
            ),
            (
                "while true { let handle = H.open(0) }\n0",
                "not balanced across the loop",
            ),
            (
                "let handle = H.open(0)\nH.close(handle); H.peek(&handle)",
                "may be uninitialized",
            ),
            (
                "let handle = H.open(0)\ntake(handle, if 1 == 1 { return 0 } else { 1 })",
                "return would discard a resource already passed as a call argument",
            ),
            (
                "take(H.open(0), if 1 == 1 { return 0 } else { 1 })",
                "return would discard a resource already passed as a call argument",
            ),
        ] {
            let app = parse_source(&format!(
                "function take(handle: H.Handle, code: UInt8) -> UInt8 imports H = Handles {{
                    H.close(handle);
                    code
                }}
                function main() -> UInt8 imports H = Handles {{ {body} }}"
            ))
            .unwrap();
            let program = elaborate(&app, &bindings, false).unwrap();
            let error = core_validate::validate(&program).unwrap_err();
            assert!(error.contains(expected), "{body}: {error}");
        }

        let unauthorised = parse_source(
            "function main() -> UInt8 imports H = Handles {
                let handle = H.open(0)
                consume(handle); 0
            }",
        )
        .unwrap();
        let error = elaborate(&unauthorised, &bindings, false).unwrap_err();
        assert!(
            error.contains("resource belonging to this provider"),
            "{error}"
        );

        for argument in ["marker", "region"] {
            let provider = parse_source(&format!(
                "implementation HandlesProvider of Handles {{
                    representation Handle {{ value: UInt8 }}
                    representation Marker {{ value: UInt8 }}
                    function open(value: UInt8) -> Handle {{ Handle {{ value: value }} }}
                    function close(handle: Handle) -> UInt8 {{ consume(handle); 0 }}
                    function peek(handle: &Handle) -> UInt8 {{ handle.value }}
                    function ignore_marker(marker: Marker) -> () {{}}
                    private function bad(marker: Marker, region: ByteRegion) -> () {{ consume({argument}) }}
                }}"
            ))
            .unwrap();
            let binding = Binding {
                provider: &provider.implementations[0],
                ..bindings[0]
            };
            let error = elaborate(&valid, &[binding], false).unwrap_err();
            assert!(
                error.contains("resource belonging to this provider"),
                "{error}"
            );
        }
    }

    #[test]
    fn byte_regions_cannot_be_discarded_from_pending_call_arguments() {
        let source = parse_source(
            r#"
external function map(capacity: UnsignedWord) -> ByteRegion
    effects { host_io } = "memory_map";
external function unmap(owner: ByteRegion) -> () effects { host_io } = "memory_unmap";
function take(owner: ByteRegion, value: UInt8) -> UInt8 effects { host_io } {
    unmap(owner)
    value
}
function main() -> UInt8 effects { host_io } {
    take(map(4), if true { return 0 } else { 1 })
}
"#,
        )
        .unwrap();
        let program = elaborate(&source, &[], false).unwrap();
        let error = core_validate::validate(&program).unwrap_err();
        assert!(
            error.contains("return would discard a resource already passed as a call argument"),
            "{error}"
        );
    }
}

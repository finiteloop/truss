// Copyright Bret Taylor

//! Ordered native symbols and local call routes for the SQLite profiles.

use crate::{elf_amd64::Syscall, host::Import, linux_sqlite_bundle::Profile};

use super::sqlite_adapters::{ADAPTERS, Adapter};

pub(super) const LIBRARY: &str = "$ORIGIN/libsqlite3.so.0";
const SYMBOLS: &[&str] = &[
    "sqlite3_open_v2",
    "sqlite3_prepare_v2",
    "sqlite3_finalize",
    "sqlite3_close_v2",
    "sqlite3_step",
    "sqlite3_bind_parameter_count",
    "sqlite3_bind_null",
    "sqlite3_bind_int64",
    "sqlite3_column_count",
    "sqlite3_column_type",
    "sqlite3_column_int64",
    "sqlite3_bind_text64",
    "sqlite3_bind_blob64",
    "sqlite3_column_text",
    "sqlite3_column_blob",
    "sqlite3_column_bytes",
    "sqlite3_open",
    "sqlite3_get_autocommit",
];

#[derive(Clone, Copy)]
pub(super) enum Destination {
    Got(usize),
    Adapter(usize),
}

pub(super) fn symbols(profile: Profile) -> &'static [&'static str] {
    match profile {
        Profile::Version => &["sqlite3_libversion_number"],
        Profile::Lifecycle => &SYMBOLS[..4],
        Profile::Query | Profile::Tool => &SYMBOLS[..17],
        Profile::Shared => SYMBOLS,
    }
}

fn required_symbols(profile: Profile) -> u32 {
    match profile {
        Profile::Version => 1,
        Profile::Tool => 1 << 16,
        _ => (1 << symbols(profile).len()) - 1,
    }
}

fn allowed_host(profile: Profile, binding: Syscall) -> bool {
    match (profile, binding) {
        (_, Syscall::ArgumentCount | Syscall::CopyArgument)
        | (Profile::Tool, Syscall::Write | Syscall::WriteDescriptor)
        | (
            Profile::Shared,
            Syscall::Map
            | Syscall::Unmap
            | Syscall::Read
            | Syscall::ReadDescriptor
            | Syscall::Close
            | Syscall::PipeCreate
            | Syscall::PipeWrite
            | Syscall::ProcessFork
            | Syscall::ProcessWait
            | Syscall::ProcessTerminate
            | Syscall::ProcessIdentity
            | Syscall::ProcessParent
            | Syscall::BlockTermination
            | Syscall::TerminationPending
            | Syscall::ProcessPause,
        ) => true,
        _ => false,
    }
}

pub(super) fn destination(profile: Profile, binding: Import) -> Option<Destination> {
    use Import::*;
    let (id, adapter) = if let Some(index) = ADAPTERS.iter().position(|a| a.binding == binding) {
        (index, Some(ADAPTERS[index]))
    } else {
        let index = match binding {
            SqliteFinalize => 2,
            SqliteClose => 3,
            SqliteStep => 4,
            SqliteParameterCount => 5,
            SqliteBindNull => 6,
            SqliteBindInteger => 7,
            SqliteColumnCount => 8,
            SqliteColumnType => 9,
            SqliteColumnInteger => 10,
            SqliteAutocommit => 17,
            _ => return None,
        };
        (index, None)
    };
    let count = symbols(profile).len();
    match adapter {
        Some(template) if valid(profile, &template) => Some(Destination::Adapter(id)),
        None if profile != Profile::Version && id < count => Some(Destination::Got(id)),
        _ => None,
    }
}

fn valid(profile: Profile, template: &Adapter) -> bool {
    profile != Profile::Version
        && template
            .calls
            .iter()
            .all(|&(_, index)| index < symbols(profile).len())
}

#[derive(Clone, Copy)]
pub(super) enum Scope {
    Sqlite(Profile),
    Tls,
}

const TLS_ENGINE_SYMBOLS: &[(Import, &str)] = &[
    (Import::TlsEngineOpen, "truss_tls_engine_open"),
    (Import::TlsEngineCall, "truss_tls_engine_call"),
    (Import::TlsEngineClose, "truss_tls_engine_close"),
];

impl Scope {
    pub(super) fn names(self) -> Vec<&'static str> {
        match self {
            Self::Sqlite(profile) => symbols(profile).to_vec(),
            Self::Tls => TLS_ENGINE_SYMBOLS.iter().map(|&(_, name)| name).collect(),
        }
    }

    pub(super) const fn dependency(self) -> &'static str {
        match self {
            Self::Sqlite(_) => LIBRARY,
            Self::Tls => "$ORIGIN/libtruss_tls_engine.so.1",
        }
    }

    pub(super) fn accepts_imports(self, imports: u32) -> bool {
        match self {
            // A shared driver may only reach memory open or file open. The
            // image still carries the complete controlled symbol table.
            Self::Sqlite(Profile::Shared) => imports & (1 | (1 << 16)) != 0,
            Self::Sqlite(profile) => {
                let required = required_symbols(profile);
                imports & required == required
            }
            Self::Tls => imports != 0, // Require at least one actual backend call.
        }
    }

    pub(super) fn allowed_host(self, binding: Syscall) -> bool {
        match self {
            Self::Sqlite(profile) => allowed_host(profile, binding),
            Self::Tls => {
                matches!(
                    binding,
                    Syscall::Read
                        | Syscall::ReadDescriptor
                        | Syscall::Write
                        | Syscall::WriteDescriptor
                        | Syscall::ArgumentCount
                        | Syscall::CopyArgument
                        | Syscall::ClockMonotonic
                        | Syscall::Close
                        | Syscall::Map
                        | Syscall::Unmap
                        | Syscall::ProcessTerminate
                        | Syscall::ProcessIdentity
                        | Syscall::BlockTermination
                        | Syscall::TerminationPending
                        | Syscall::ProcessWait
                        | Syscall::Entropy
                        | Syscall::ProcessPause
                        | Syscall::ReadAt
                        | Syscall::RegularLength
                        | Syscall::RootedOpen
                        | Syscall::PipeCreate
                        | Syscall::PipeWrite
                        | Syscall::ProcessFork
                        | Syscall::ProcessParent
                ) || matches!(
                    binding,
                    Syscall::OpenRead
                        | Syscall::OpenProfile
                        | Syscall::TcpSocket
                        | Syscall::SocketBind
                        | Syscall::SocketListen
                        | Syscall::SocketAccept
                        | Syscall::SocketConnect
                        | Syscall::SocketName
                        | Syscall::SocketReceive
                        | Syscall::SocketSend
                        | Syscall::SocketReuse
                        | Syscall::SocketIpv6Only
                        | Syscall::SocketError
                        | Syscall::SocketShutdown
                        | Syscall::SocketPoll
                        | Syscall::PollBatch
                )
            }
        }
    }

    pub(super) fn destination(self, binding: Import) -> Option<Destination> {
        match self {
            Self::Sqlite(profile) => destination(profile, binding),
            Self::Tls => TLS_ENGINE_SYMBOLS
                .iter()
                .position(|&(operation, _)| operation == binding)
                .map(Destination::Got),
        }
    }

    pub(super) const fn minimum_text_pages(self) -> usize {
        match self {
            Self::Sqlite(_) => 1,
            Self::Tls => 2,
        }
    }
}

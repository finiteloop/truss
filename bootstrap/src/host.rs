// Copyright Bret Taylor

//! Audited Darwin imports and their Truss-facing AArch64 ABI.

use crate::ir::{Element, Ty};

#[path = "security_adapter.rs"]
mod security_adapter;
pub(crate) use security_adapter::emit_security_projection;
#[path = "sqlite_adapter.rs"]
mod sqlite_adapter;
pub(crate) use sqlite_adapter::emit_sqlite_projection;
#[path = "pipe_adapter.rs"]
mod pipe_adapter;
pub(crate) use pipe_adapter::emit_pipe_projection;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Import {
    GetChar,
    PutChar,
    Write,
    Read,
    Close,
    Open,
    Mkstemp,
    Rename,
    Unlink,
    Mkdir,
    Fchmod,
    Getattrlistbulk,
    NsGetArgc,
    NsGetArgv,
    PosixSpawn,
    WaitPid,
    NsGetEnviron,
    Errno,
    Socket,
    BindIpv4,
    Listen,
    Accept,
    GetSocketNameIpv4,
    Recv,
    SendNoSignal,
    SetSocketReuse,
    SetIpv6Only,
    SetCloseOnExec,
    ProcessArgc,
    ProcessCopyArg,
    ProcessRun,
    ErrnoValue,
    OpenChecked,
    MkstempChecked,
    RenameChecked,
    UnlinkChecked,
    MkdirChecked,
    ProcessRunChecked,
    Mmap,
    MemoryMap,
    MemoryUnmap,
    ClockMonotonic,
    SocketPoll,
    SocketNonblocking,
    ProcessFork,
    ProcessWait,
    ProcessTerminate,
    ProcessExit,
    ProcessIdentity,
    ProcessParent,
    ProcessPause,
    ProcessBlockTermination,
    ProcessTerminationPending,
    RegularFileLength,
    WallClockSeconds,
    SocketShutdownWrite,
    FileReadAt,
    FileWriteAt,
    FileSync,
    FileResize,
    SocketConnect,
    SocketPendingError,
    PthreadCreate,
    PthreadJoin,
    MutexLock,
    MutexUnlock,
    MutexTryLock,
    BindIpv6,
    GetSocketNameIpv6,
    SocketConnectIpv6,
    DnsResolveIpv4,
    DnsResolveIpv6,
    GetAddrInfo,
    FreeAddrInfo,
    CfDataCreate,
    CfArrayCreateOne,
    CfRelease,
    SecCertificateCreate,
    SecKeychainOpen,
    SecIdentityFind,
    SslServerContext,
    SslMinimumTls12,
    SslSetCertificate,
    TlsSocketAllocate,
    TlsSocketRelease,
    SslAttachSocket,
    SslSetConnection,
    SslHandshake,
    SslRead,
    SslWrite,
    SslClose,
    DyldGetImageHeader,
    ProcessImageUuid,
    StoreDescriptorStat,
    StoreDescriptorPath,
    StoreOpenAt,
    StoreRenameAt,
    StoreUnlinkAt,
    StoreEffectiveUser,
    StoreExecutablePath,
    SqliteOpenMemory,
    SqlitePrepareOne,
    SqliteOpenV2,
    SqlitePrepareV2,
    SqliteFinalize,
    SqliteClose,
    SqliteStep,
    SqliteParameterCount,
    SqliteBindNull,
    SqliteBindInteger,
    SqliteBindText,
    SqliteBindBlob,
    SqliteColumnCount,
    SqliteColumnType,
    SqliteColumnInteger,
    SqliteColumnLength,
    SqliteColumnByte,
    SqliteBindText64,
    SqliteBindBlob64,
    SqliteColumnText,
    SqliteColumnBlob,
    SqliteColumnBytes,
    SqliteOpenFile,
    SqliteOpen,
    SqliteAutocommit,
    PipeCreate,
    PipeNoSignal,
    Entropy,
    LinuxGetdents64,
    LinuxProcessRun,
    LinuxStableReadAt,
    LinuxPipeWrite,
    LinuxProcessPause,
    DarwinPollBatch,
    LinuxPollBatch,
    DarwinEnvFind,
    LinuxEnvFind,
    LinuxSqliteVersion,
    EnvValueByte,
    DarwinSubprocessReplace,
    LinuxSubprocessReplace,
    LinuxSubprocessSpawnStdio,
    DarwinSubprocessSpawnStdio,
    PosixSpawnActionsInit,
    PosixSpawnActionsDup2,
    PosixSpawnActionsDestroy,
    LinuxUdpSocket,
    LinuxUnixSocket,
    BindUnix,
    SocketConnectUnix,
    DarwinUdpSendTo,
    DarwinUdpRecvMsg,
    LinuxUdpSendTo,
    LinuxUdpRecvMsg,
    SignalMask,
    SignalTakePending,
    TlsEngineOpen,
    TlsEngineCall,
    TlsEngineClose,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Library {
    LibSystem,
    CoreFoundation,
    Security,
    LibSqlite3,
    LibTlsEngine,
}

impl Library {
    pub const OPTIONAL: [Self; 4] = [
        Self::CoreFoundation,
        Self::Security,
        Self::LibSqlite3,
        Self::LibTlsEngine,
    ];

    pub const fn path(self) -> &'static str {
        match self {
            Self::LibSystem => "/usr/lib/libSystem.B.dylib",
            Self::LibSqlite3 => "/usr/lib/libsqlite3.dylib",
            Self::LibTlsEngine => "@loader_path/libtruss-tls-engine.dylib",
            Self::CoreFoundation => {
                "/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation"
            }
            Self::Security => "/System/Library/Frameworks/Security.framework/Versions/A/Security",
        }
    }

    pub const fn load_versions(self) -> (u32, u32) {
        match self {
            Self::LibSystem => (0x0001_0000, 0x0001_0000),
            Self::LibSqlite3 => (0x0198_0000, 0x0009_0000),
            Self::LibTlsEngine => (0x0001_0000, 0x0001_0000),
            Self::CoreFoundation => (0x13a3_0108, 0x0096_0000),
            Self::Security => (0xf3fc_284e, 0x0001_0000),
        }
    }

    const fn assumption_prefix(self) -> &'static str {
        match self {
            Self::LibSystem => "darwin.libSystem",
            Self::LibSqlite3 => "darwin.libsqlite3",
            Self::LibTlsEngine => "darwin.libtruss-tls-engine",
            Self::CoreFoundation => "darwin.CoreFoundation",
            Self::Security => "darwin.Security",
        }
    }
}

#[derive(Clone, Copy)]
pub enum Projection {
    CString,
    FixedSlice(usize),
    ExactSliceExtent(usize),
    VariadicWord,
}

pub struct Abi {
    pub params: &'static [Ty],
    pub result: Ty,
    pub reads: &'static [usize],
    pub writes: &'static [usize],
    /// A parameter defaults to one C argument per Truss ABI word.
    pub projections: &'static [(usize, Projection)],
}

const WORD: Ty = Ty::Unsigned(64);
const UINT32: Ty = Ty::Unsigned(32);
const MODE: Ty = Ty::Unsigned(16);
const IPV4_SOCKADDR_BYTES: usize = 16;
const IPV6_SOCKADDR_BYTES: usize = 28;
const UNIX_SOCKADDR_BYTES: usize = 106;
const BYTES: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: false,
};
const MUTABLE_BYTES: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: true,
};
const ATTRIBUTE_LIST: Ty = Ty::Slice {
    element: Element::Unsigned(32),
    mutable: false,
};

impl Import {
    pub const ALL: [Self; 159] = [
        Self::GetChar,
        Self::PutChar,
        Self::Write,
        Self::Read,
        Self::Close,
        Self::Open,
        Self::Mkstemp,
        Self::Rename,
        Self::Unlink,
        Self::Mkdir,
        Self::Fchmod,
        Self::Getattrlistbulk,
        Self::NsGetArgc,
        Self::NsGetArgv,
        Self::PosixSpawn,
        Self::WaitPid,
        Self::NsGetEnviron,
        Self::Errno,
        Self::Socket,
        Self::BindIpv4,
        Self::Listen,
        Self::Accept,
        Self::GetSocketNameIpv4,
        Self::Recv,
        Self::SendNoSignal,
        Self::SetSocketReuse,
        Self::SetIpv6Only,
        Self::SetCloseOnExec,
        Self::ProcessArgc,
        Self::ProcessCopyArg,
        Self::ProcessRun,
        Self::ErrnoValue,
        Self::OpenChecked,
        Self::MkstempChecked,
        Self::RenameChecked,
        Self::UnlinkChecked,
        Self::MkdirChecked,
        Self::ProcessRunChecked,
        Self::Mmap,
        Self::MemoryMap,
        Self::MemoryUnmap,
        Self::ClockMonotonic,
        Self::SocketPoll,
        Self::SocketNonblocking,
        Self::ProcessFork,
        Self::ProcessWait,
        Self::ProcessTerminate,
        Self::ProcessExit,
        Self::ProcessIdentity,
        Self::ProcessParent,
        Self::ProcessPause,
        Self::ProcessBlockTermination,
        Self::ProcessTerminationPending,
        Self::RegularFileLength,
        Self::WallClockSeconds,
        Self::SocketShutdownWrite,
        Self::FileReadAt,
        Self::FileWriteAt,
        Self::FileSync,
        Self::FileResize,
        Self::SocketConnect,
        Self::SocketPendingError,
        Self::PthreadCreate,
        Self::PthreadJoin,
        Self::MutexLock,
        Self::MutexUnlock,
        Self::MutexTryLock,
        Self::BindIpv6,
        Self::GetSocketNameIpv6,
        Self::SocketConnectIpv6,
        Self::DnsResolveIpv4,
        Self::DnsResolveIpv6,
        Self::GetAddrInfo,
        Self::FreeAddrInfo,
        Self::CfDataCreate,
        Self::CfArrayCreateOne,
        Self::CfRelease,
        Self::SecCertificateCreate,
        Self::SecKeychainOpen,
        Self::SecIdentityFind,
        Self::SslServerContext,
        Self::SslMinimumTls12,
        Self::SslSetCertificate,
        Self::TlsSocketAllocate,
        Self::TlsSocketRelease,
        Self::SslAttachSocket,
        Self::SslSetConnection,
        Self::SslHandshake,
        Self::SslRead,
        Self::SslWrite,
        Self::SslClose,
        Self::DyldGetImageHeader,
        Self::ProcessImageUuid,
        Self::StoreDescriptorStat,
        Self::StoreDescriptorPath,
        Self::StoreOpenAt,
        Self::StoreRenameAt,
        Self::StoreUnlinkAt,
        Self::StoreEffectiveUser,
        Self::StoreExecutablePath,
        Self::SqliteOpenMemory,
        Self::SqlitePrepareOne,
        Self::SqliteOpenV2,
        Self::SqlitePrepareV2,
        Self::SqliteFinalize,
        Self::SqliteClose,
        Self::SqliteStep,
        Self::SqliteParameterCount,
        Self::SqliteBindNull,
        Self::SqliteBindInteger,
        Self::SqliteBindText,
        Self::SqliteBindBlob,
        Self::SqliteColumnCount,
        Self::SqliteColumnType,
        Self::SqliteColumnInteger,
        Self::SqliteColumnLength,
        Self::SqliteColumnByte,
        Self::SqliteBindText64,
        Self::SqliteBindBlob64,
        Self::SqliteColumnText,
        Self::SqliteColumnBlob,
        Self::SqliteColumnBytes,
        Self::SqliteOpenFile,
        Self::SqliteOpen,
        Self::SqliteAutocommit,
        Self::PipeCreate,
        Self::PipeNoSignal,
        Self::Entropy,
        Self::LinuxGetdents64,
        Self::LinuxProcessRun,
        Self::LinuxStableReadAt,
        Self::LinuxPipeWrite,
        Self::LinuxProcessPause,
        Self::DarwinPollBatch,
        Self::LinuxPollBatch,
        Self::DarwinEnvFind,
        Self::LinuxEnvFind,
        Self::LinuxSqliteVersion,
        Self::EnvValueByte,
        Self::DarwinSubprocessReplace,
        Self::LinuxSubprocessReplace,
        Self::LinuxSubprocessSpawnStdio,
        Self::LinuxUdpSocket,
        Self::LinuxUnixSocket,
        Self::BindUnix,
        Self::SocketConnectUnix,
        Self::DarwinUdpSendTo,
        Self::DarwinUdpRecvMsg,
        Self::LinuxUdpSendTo,
        Self::LinuxUdpRecvMsg,
        Self::SignalMask,
        Self::SignalTakePending,
        Self::DarwinSubprocessSpawnStdio,
        Self::PosixSpawnActionsInit,
        Self::PosixSpawnActionsDup2,
        Self::PosixSpawnActionsDestroy,
        Self::TlsEngineOpen,
        Self::TlsEngineCall,
        Self::TlsEngineClose,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::GetChar => "getchar",
            Self::PutChar => "putchar",
            Self::Write => "write",
            Self::Read => "read",
            Self::Close => "close",
            Self::Open => "open",
            Self::Mkstemp => "mkstemp",
            Self::Rename => "rename",
            Self::Unlink => "unlink",
            Self::Mkdir => "mkdir",
            Self::Fchmod => "fchmod",
            Self::Getattrlistbulk => "getattrlistbulk",
            Self::NsGetArgc => "_NSGetArgc",
            Self::NsGetArgv => "_NSGetArgv",
            Self::PosixSpawn => "posix_spawn",
            Self::WaitPid => "waitpid",
            Self::NsGetEnviron => "_NSGetEnviron",
            Self::Errno => "__error",
            Self::Socket => "socket",
            Self::BindIpv4 => "bind_ipv4",
            Self::Listen => "listen",
            Self::Accept => "accept",
            Self::GetSocketNameIpv4 => "getsockname_ipv4",
            Self::Recv => "recv",
            Self::SendNoSignal => "send_no_signal",
            Self::SetSocketReuse => "set_socket_reuse",
            Self::SetIpv6Only => "set_ipv6_only",
            Self::SetCloseOnExec => "set_close_on_exec",
            Self::ProcessArgc => "process_argc",
            Self::ProcessCopyArg => "process_copy_arg",
            Self::ProcessRun => "process_run",
            Self::ErrnoValue => "host_errno",
            Self::OpenChecked => "open_checked",
            Self::MkstempChecked => "mkstemp_checked",
            Self::RenameChecked => "rename_checked",
            Self::UnlinkChecked => "unlink_checked",
            Self::MkdirChecked => "mkdir_checked",
            Self::ProcessRunChecked => "process_run_checked",
            Self::Mmap => "mmap",
            Self::MemoryMap => "memory_map",
            Self::MemoryUnmap => "memory_unmap",
            Self::ClockMonotonic => "monotonic_clock",
            Self::SocketPoll => "socket_poll",
            Self::SocketNonblocking => "set_socket_nonblocking",
            Self::ProcessFork => "process_fork",
            Self::ProcessWait => "process_wait",
            Self::ProcessTerminate => "process_terminate",
            Self::ProcessExit => "process_exit",
            Self::ProcessIdentity => "process_identity",
            Self::ProcessParent => "process_parent",
            Self::ProcessPause => "process_pause",
            Self::ProcessBlockTermination => "process_block_termination",
            Self::ProcessTerminationPending => "process_termination_pending",
            Self::RegularFileLength => "regular_file_length",
            Self::WallClockSeconds => "wall_clock_seconds",
            Self::SocketShutdownWrite => "socket_shutdown_write",
            Self::FileReadAt => "file_read_at",
            Self::FileWriteAt => "file_write_at",
            Self::FileSync => "file_sync",
            Self::FileResize => "file_resize",
            Self::SocketConnect => "connect_ipv4",
            Self::SocketPendingError => "socket_pending_error",
            Self::PthreadCreate => "pthread_create",
            Self::PthreadJoin => "pthread_join",
            Self::MutexLock => "os_unfair_lock_lock",
            Self::MutexUnlock => "os_unfair_lock_unlock",
            Self::MutexTryLock => "os_unfair_lock_trylock",
            Self::BindIpv6 => "bind_ipv6",
            Self::GetSocketNameIpv6 => "getsockname_ipv6",
            Self::SocketConnectIpv6 => "connect_ipv6",
            Self::DnsResolveIpv4 => "dns_resolve_ipv4",
            Self::DnsResolveIpv6 => "dns_resolve_ipv6",
            Self::GetAddrInfo => "getaddrinfo",
            Self::FreeAddrInfo => "freeaddrinfo",
            Self::CfDataCreate => "cf_data_create",
            Self::CfArrayCreateOne => "cf_array_create_one",
            Self::CfRelease => "cf_release",
            Self::SecCertificateCreate => "sec_certificate_create",
            Self::SecKeychainOpen => "sec_keychain_open",
            Self::SecIdentityFind => "sec_identity_find",
            Self::SslServerContext => "ssl_server_context",
            Self::SslMinimumTls12 => "ssl_minimum_tls12",
            Self::SslSetCertificate => "ssl_set_certificate",
            Self::TlsSocketAllocate => "tls_socket_allocate",
            Self::TlsSocketRelease => "tls_socket_release",
            Self::SslAttachSocket => "ssl_attach_socket",
            Self::SslSetConnection => "SSLSetConnection",
            Self::SslHandshake => "ssl_handshake_step",
            Self::SslRead => "ssl_receive_step",
            Self::SslWrite => "ssl_send_step",
            Self::SslClose => "ssl_close_step",
            Self::DyldGetImageHeader => "_dyld_get_image_header",
            Self::ProcessImageUuid => "process_image_uuid",
            Self::StoreDescriptorStat => "store_descriptor_stat",
            Self::StoreDescriptorPath => "store_descriptor_path",
            Self::StoreOpenAt => "store_open_at",
            Self::StoreRenameAt => "store_rename_at",
            Self::StoreUnlinkAt => "store_unlink_at",
            Self::StoreEffectiveUser => "store_effective_user",
            Self::StoreExecutablePath => "store_executable_path",
            Self::SqliteOpenMemory => "sqlite_open_memory",
            Self::SqlitePrepareOne => "sqlite_prepare_one",
            Self::SqliteOpenV2 => "sqlite3_open_v2",
            Self::SqlitePrepareV2 => "sqlite3_prepare_v2",
            Self::SqliteFinalize => "sqlite_finalize",
            Self::SqliteClose => "sqlite_close",
            Self::SqliteStep => "sqlite_step",
            Self::SqliteParameterCount => "sqlite_parameter_count",
            Self::SqliteBindNull => "sqlite_bind_null",
            Self::SqliteBindInteger => "sqlite_bind_integer",
            Self::SqliteBindText => "sqlite_bind_text",
            Self::SqliteBindBlob => "sqlite_bind_blob",
            Self::SqliteColumnCount => "sqlite_column_count",
            Self::SqliteColumnType => "sqlite_column_type",
            Self::SqliteColumnInteger => "sqlite_column_integer",
            Self::SqliteColumnLength => "sqlite_column_length",
            Self::SqliteColumnByte => "sqlite_column_byte",
            Self::SqliteBindText64 => "sqlite3_bind_text64",
            Self::SqliteBindBlob64 => "sqlite3_bind_blob64",
            Self::SqliteColumnText => "sqlite3_column_text",
            Self::SqliteColumnBlob => "sqlite3_column_blob",
            Self::SqliteColumnBytes => "sqlite3_column_bytes",
            Self::SqliteOpenFile => "sqlite_open_file",
            Self::SqliteOpen => "sqlite3_open",
            Self::SqliteAutocommit => "sqlite_autocommit",
            Self::PipeCreate => "pipe_create",
            Self::PipeNoSignal => "pipe_no_signal",
            Self::Entropy => "getentropy",
            Self::TlsEngineOpen => "truss_tls_engine_open",
            Self::TlsEngineCall => "truss_tls_engine_call",
            Self::TlsEngineClose => "truss_tls_engine_close",
            Self::LinuxGetdents64 => "linux_getdents64",
            Self::LinuxProcessRun => "linux_process_run",
            Self::LinuxStableReadAt => "linux_stable_read_at",
            Self::LinuxPipeWrite => "linux_pipe_write",
            Self::LinuxProcessPause => "linux_process_pause",
            Self::DarwinPollBatch => "darwin_poll_batch",
            Self::LinuxPollBatch => "linux_poll_batch",
            Self::DarwinEnvFind => "env_darwin_find",
            Self::LinuxEnvFind => "env_linux_find",
            Self::LinuxSqliteVersion => "linux_sqlite_version",
            Self::EnvValueByte => "env_value_byte",
            Self::DarwinSubprocessReplace => "darwin_subprocess_replace",
            Self::LinuxSubprocessReplace => "linux_subprocess_replace",
            Self::LinuxSubprocessSpawnStdio => "linux_subprocess_spawn_stdio",
            Self::DarwinSubprocessSpawnStdio => "darwin_subprocess_spawn_stdio",
            Self::PosixSpawnActionsInit => "posix_spawn_file_actions_init",
            Self::PosixSpawnActionsDup2 => "posix_spawn_file_actions_adddup2",
            Self::PosixSpawnActionsDestroy => "posix_spawn_file_actions_destroy",
            Self::LinuxUdpSocket => "linux_udp_socket",
            Self::LinuxUnixSocket => "linux_unix_socket",
            Self::BindUnix => "bind_unix",
            Self::SocketConnectUnix => "connect_unix",
            Self::DarwinUdpSendTo => "darwin_udp_sendto",
            Self::DarwinUdpRecvMsg => "darwin_udp_recvmsg",
            Self::LinuxUdpSendTo => "linux_udp_sendto",
            Self::LinuxUdpRecvMsg => "linux_udp_recvmsg",
            Self::SignalMask => "signal_mask",
            Self::SignalTakePending => "signal_take_pending",
        }
    }

    pub const fn symbol(self) -> Option<&'static str> {
        Some(match self {
            Self::GetChar => "_getchar",
            Self::PutChar => "_putchar",
            Self::Write => "_write",
            Self::Read => "_read",
            Self::Close => "_close",
            Self::Open => "_open",
            Self::Mkstemp => "_mkstemp",
            Self::Rename => "_rename",
            Self::Unlink => "_unlink",
            Self::Mkdir => "_mkdir",
            Self::Fchmod => "_fchmod",
            Self::Getattrlistbulk => "_getattrlistbulk",
            Self::NsGetArgc => "__NSGetArgc",
            Self::NsGetArgv => "__NSGetArgv",
            Self::PosixSpawn => "_posix_spawn",
            Self::WaitPid => "_waitpid",
            Self::NsGetEnviron => "__NSGetEnviron",
            Self::Errno => "___error",
            Self::Socket => "_socket",
            Self::BindIpv4 | Self::BindIpv6 | Self::BindUnix => "_bind",
            Self::Listen => "_listen",
            Self::Accept => "_accept",
            Self::GetSocketNameIpv4 | Self::GetSocketNameIpv6 => "_getsockname",
            Self::Recv => "_recv",
            Self::SendNoSignal => "_send",
            Self::SetSocketReuse | Self::SetIpv6Only => "_setsockopt",
            Self::SetCloseOnExec => "_fcntl",
            Self::Mmap => "_mmap",
            Self::MemoryUnmap => "_munmap",
            Self::ClockMonotonic => "_clock_gettime_nsec_np",
            Self::SocketPoll | Self::DarwinPollBatch => "_poll",
            Self::SocketNonblocking => "_ioctl",
            Self::ProcessFork => "_fork",
            Self::ProcessTerminate => "_kill",
            Self::ProcessExit => "__exit",
            Self::ProcessIdentity => "_getpid",
            Self::ProcessParent => "_getppid",
            Self::ProcessBlockTermination => "_sigprocmask",
            Self::ProcessTerminationPending => "_sigpending",
            Self::RegularFileLength => "_fstat",
            Self::WallClockSeconds => "_time",
            Self::SocketShutdownWrite => "_shutdown",
            Self::FileReadAt => "_pread",
            Self::FileWriteAt => "_pwrite",
            Self::FileSync => "_fsync",
            Self::FileResize => "_ftruncate",
            Self::SocketConnect | Self::SocketConnectIpv6 | Self::SocketConnectUnix => "_connect",
            Self::SocketPendingError => "_getsockopt",
            Self::PthreadCreate => "_pthread_create",
            Self::PthreadJoin => "_pthread_join",
            Self::MutexLock => "_os_unfair_lock_lock",
            Self::MutexUnlock => "_os_unfair_lock_unlock",
            Self::MutexTryLock => "_os_unfair_lock_trylock",
            Self::GetAddrInfo => "_getaddrinfo",
            Self::FreeAddrInfo => "_freeaddrinfo",
            Self::CfDataCreate => "_CFDataCreate",
            Self::CfArrayCreateOne => "_CFArrayCreate",
            Self::CfRelease => "_CFRelease",
            Self::SecCertificateCreate => "_SecCertificateCreateWithData",
            Self::SecKeychainOpen => "_SecKeychainOpen",
            Self::SecIdentityFind => "_SecIdentityCreateWithCertificate",
            Self::SslServerContext => "_SSLCreateContext",
            Self::SslMinimumTls12 => "_SSLSetProtocolVersionMin",
            Self::SslSetCertificate => "_SSLSetCertificate",
            Self::TlsSocketAllocate => "_malloc",
            Self::TlsSocketRelease => "_free",
            Self::SslAttachSocket => "_SSLSetIOFuncs",
            Self::SslSetConnection => "_SSLSetConnection",
            Self::SslHandshake => "_SSLHandshake",
            Self::SslRead => "_SSLRead",
            Self::SslWrite => "_SSLWrite",
            Self::SslClose => "_SSLClose",
            Self::DyldGetImageHeader => "__dyld_get_image_header",
            Self::StoreOpenAt => "_openat",
            Self::StoreRenameAt => "_renameat",
            Self::StoreUnlinkAt => "_unlinkat",
            Self::StoreEffectiveUser => "_geteuid",
            Self::StoreExecutablePath => "__NSGetExecutablePath",
            Self::SqliteOpenV2 => "_sqlite3_open_v2",
            Self::SqlitePrepareV2 => "_sqlite3_prepare_v2",
            Self::SqliteFinalize => "_sqlite3_finalize",
            Self::SqliteClose => "_sqlite3_close_v2",
            Self::SqliteStep => "_sqlite3_step",
            Self::SqliteParameterCount => "_sqlite3_bind_parameter_count",
            Self::SqliteBindNull => "_sqlite3_bind_null",
            Self::SqliteBindInteger => "_sqlite3_bind_int64",
            Self::SqliteBindText => return None,
            Self::SqliteBindBlob => return None,
            Self::SqliteColumnCount => "_sqlite3_column_count",
            Self::SqliteColumnType => "_sqlite3_column_type",
            Self::SqliteColumnInteger => "_sqlite3_column_int64",
            Self::SqliteColumnLength => return None,
            Self::SqliteColumnByte => return None,
            Self::SqliteBindText64 => "_sqlite3_bind_text64",
            Self::SqliteBindBlob64 => "_sqlite3_bind_blob64",
            Self::SqliteColumnText => "_sqlite3_column_text",
            Self::SqliteColumnBlob => "_sqlite3_column_blob",
            Self::SqliteColumnBytes => "_sqlite3_column_bytes",
            Self::SqliteOpenFile => return None,
            Self::SqliteOpen => "_sqlite3_open",
            Self::SqliteAutocommit => "_sqlite3_get_autocommit",
            Self::PipeCreate => "_pipe",
            Self::PipeNoSignal => return None,
            Self::Entropy => "_getentropy",
            Self::TlsEngineOpen => "_truss_tls_engine_open",
            Self::TlsEngineCall => "_truss_tls_engine_call",
            Self::TlsEngineClose => "_truss_tls_engine_close",
            Self::LinuxGetdents64
            | Self::LinuxProcessRun
            | Self::LinuxStableReadAt
            | Self::LinuxPipeWrite
            | Self::LinuxProcessPause
            | Self::LinuxPollBatch => return None,
            Self::DarwinEnvFind | Self::LinuxEnvFind | Self::EnvValueByte => return None,
            Self::DarwinSubprocessReplace
            | Self::LinuxSubprocessReplace
            | Self::LinuxSubprocessSpawnStdio
            | Self::DarwinSubprocessSpawnStdio => return None,
            Self::PosixSpawnActionsInit => "_posix_spawn_file_actions_init",
            Self::PosixSpawnActionsDup2 => "_posix_spawn_file_actions_adddup2",
            Self::PosixSpawnActionsDestroy => "_posix_spawn_file_actions_destroy",
            Self::DarwinUdpSendTo => "_sendto",
            Self::DarwinUdpRecvMsg => "_recvmsg",
            Self::LinuxUdpSocket
            | Self::LinuxUdpSendTo
            | Self::LinuxUdpRecvMsg
            | Self::LinuxUnixSocket => return None,
            Self::SignalMask => "_pthread_sigmask",
            Self::SignalTakePending => "_sigwait",
            Self::LinuxSqliteVersion => "_sqlite3_libversion_number",
            Self::SqliteOpenMemory | Self::SqlitePrepareOne => return None,
            Self::StoreDescriptorStat | Self::StoreDescriptorPath => return None,
            Self::ProcessArgc
            | Self::ProcessCopyArg
            | Self::ProcessRun
            | Self::ProcessImageUuid
            | Self::ErrnoValue
            | Self::MemoryMap
            | Self::OpenChecked
            | Self::MkstempChecked
            | Self::RenameChecked
            | Self::UnlinkChecked
            | Self::MkdirChecked
            | Self::ProcessRunChecked
            | Self::DnsResolveIpv4
            | Self::DnsResolveIpv6 => {
                return None;
            }
            Self::ProcessWait | Self::ProcessPause => return None,
        })
    }

    pub const fn library(self) -> Library {
        match self {
            Self::TlsEngineOpen | Self::TlsEngineCall | Self::TlsEngineClose => {
                Library::LibTlsEngine
            }
            Self::SqliteOpenMemory
            | Self::SqlitePrepareOne
            | Self::SqliteOpenV2
            | Self::SqlitePrepareV2
            | Self::SqliteFinalize
            | Self::SqliteClose
            | Self::SqliteStep
            | Self::SqliteParameterCount
            | Self::SqliteBindNull
            | Self::SqliteBindInteger
            | Self::SqliteBindText
            | Self::SqliteBindBlob
            | Self::SqliteColumnCount
            | Self::SqliteColumnType
            | Self::SqliteColumnInteger
            | Self::SqliteColumnLength
            | Self::SqliteColumnByte
            | Self::SqliteBindText64
            | Self::SqliteBindBlob64
            | Self::SqliteColumnText
            | Self::SqliteColumnBlob
            | Self::SqliteColumnBytes
            | Self::SqliteOpenFile
            | Self::SqliteOpen
            | Self::SqliteAutocommit => Library::LibSqlite3,
            Self::CfDataCreate | Self::CfArrayCreateOne | Self::CfRelease => {
                Library::CoreFoundation
            }
            Self::SecCertificateCreate
            | Self::SecKeychainOpen
            | Self::SecIdentityFind
            | Self::SslServerContext
            | Self::SslMinimumTls12
            | Self::SslSetCertificate
            | Self::SslAttachSocket
            | Self::SslSetConnection
            | Self::SslHandshake
            | Self::SslRead
            | Self::SslWrite
            | Self::SslClose => Library::Security,
            _ => Library::LibSystem,
        }
    }

    pub fn from_symbol(symbol: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|import| import.symbol() == Some(symbol))
    }

    pub(crate) fn trusted_store_assembly(self) -> Option<&'static str> {
        match self {
            Self::StoreDescriptorStat => Some(include_str!("trusted_store_stat.s")),
            Self::StoreDescriptorPath => Some(include_str!("trusted_store_path.s")),
            Self::StoreOpenAt => Some(include_str!("trusted_store_open.s")),
            Self::StoreRenameAt => Some(include_str!("trusted_store_rename.s")),
            Self::StoreUnlinkAt => Some(include_str!("trusted_store_unlink.s")),
            Self::StoreExecutablePath => Some(include_str!("trusted_store_executable.s")),
            _ => None,
        }
    }

    pub const fn socket_address_extent(self) -> Option<usize> {
        match self {
            Self::BindIpv4 | Self::GetSocketNameIpv4 | Self::SocketConnect => {
                Some(IPV4_SOCKADDR_BYTES)
            }
            Self::BindIpv6 | Self::GetSocketNameIpv6 | Self::SocketConnectIpv6 => {
                Some(IPV6_SOCKADDR_BYTES)
            }
            Self::BindUnix | Self::SocketConnectUnix => Some(UNIX_SOCKADDR_BYTES),
            _ => None,
        }
    }

    pub const fn dns_family(self) -> Option<u32> {
        match self {
            Self::DnsResolveIpv4 => Some(2),
            Self::DnsResolveIpv6 => Some(30),
            _ => None,
        }
    }

    /// Image metadata binds symbols. The checked adapter supplies the address
    /// family-specific premise using its source binding and actual instructions.
    pub fn symbol_assumption(self) -> String {
        let name = match self {
            Self::BindIpv4 | Self::BindIpv6 | Self::BindUnix => "bind.socket-address",
            Self::GetSocketNameIpv4 | Self::GetSocketNameIpv6 => "getsockname.socket-address",
            Self::SocketConnect | Self::SocketConnectIpv6 | Self::SocketConnectUnix => {
                "connect.socket-address"
            }
            Self::SetSocketReuse | Self::SetIpv6Only => "setsockopt.socket-option",
            _ => return self.assumption(),
        };
        format!("darwin.libSystem.{name}.v1")
    }

    pub const fn checked_path(self) -> Option<(Self, u64)> {
        Some(match self {
            Self::OpenChecked => (Self::Open, u32::MAX as u64),
            Self::MkstempChecked => (Self::Mkstemp, u32::MAX as u64),
            Self::RenameChecked => (Self::Rename, u32::MAX as u64),
            Self::UnlinkChecked => (Self::Unlink, u32::MAX as u64),
            Self::MkdirChecked => (Self::Mkdir, u32::MAX as u64),
            Self::ProcessRunChecked => (Self::ProcessRun, 256),
            _ => return None,
        })
    }

    pub fn assumption(self) -> String {
        let name = match self {
            Self::Read => "read.exclusive-byte-span",
            Self::Write => "write.shared-byte-span",
            Self::BindIpv4 => "bind.ipv4-address",
            Self::GetSocketNameIpv4 => "getsockname.ipv4-address",
            Self::BindIpv6 => "bind.ipv6-address",
            Self::BindUnix => "bind.unix-path-address",
            Self::GetSocketNameIpv6 => "getsockname.ipv6-address",
            Self::Recv => "recv.exclusive-byte-span",
            Self::SendNoSignal => "send.shared-byte-span.no-sigpipe",
            Self::DarwinUdpSendTo => "sendto",
            Self::DarwinUdpRecvMsg => "recvmsg",
            Self::SignalMask => "pthread_sigmask.selected-thread-mask",
            Self::SignalTakePending => "sigwait.selected-pending-signal",
            Self::SetSocketReuse => "setsockopt.reuse-address",
            Self::SetIpv6Only => "setsockopt.ipv6-only",
            Self::SetCloseOnExec => "fcntl.set-close-on-exec",
            Self::PipeCreate => "pipe.owned-descriptor-pair",
            Self::Entropy => "getentropy.exclusive-byte-span.kernel-entropy",
            Self::Mmap => "mmap.zeroed-private-byte-region",
            Self::MemoryUnmap => "munmap.owned-byte-region",
            Self::ClockMonotonic => "clock_gettime_nsec_np",
            Self::SocketPoll | Self::ProcessPause => "poll.bounded",
            Self::SocketNonblocking => "ioctl.nonblocking",
            Self::ProcessFork => "fork",
            Self::ProcessWait => "waitpid",
            Self::ProcessTerminate => "kill.child-termination",
            Self::ProcessExit => "_exit",
            Self::ProcessIdentity => "getpid",
            Self::ProcessParent => "getppid",
            Self::ProcessBlockTermination => "sigprocmask.termination-mask",
            Self::ProcessTerminationPending => "sigpending",
            Self::RegularFileLength => "fstat.regular-file-length",
            Self::WallClockSeconds => "time.unix-seconds",
            Self::SocketShutdownWrite => "shutdown.write-half",
            Self::FileReadAt => "pread.exclusive-byte-span",
            Self::FileWriteAt => "pwrite.shared-byte-span",
            Self::FileSync => "fsync.file-data-and-metadata",
            Self::FileResize => "ftruncate.regular-file-length",
            Self::SocketConnect => "connect.ipv4-address",
            Self::SocketConnectIpv6 => "connect.ipv6-address",
            Self::SocketConnectUnix => "connect.unix-path-address",
            Self::SocketPendingError => "getsockopt.socket-error",
            Self::PthreadCreate => "pthread_create.scoped-view",
            Self::PthreadJoin => "pthread_join.visibility",
            Self::MutexLock => "os_unfair_lock_lock.acquire",
            Self::MutexUnlock => "os_unfair_lock_unlock.release",
            Self::MutexTryLock => "os_unfair_lock_trylock.acquire",
            Self::GetAddrInfo => "getaddrinfo.owned-address-list",
            Self::FreeAddrInfo => "freeaddrinfo.release-address-list",
            Self::SqliteOpenV2 => "sqlite3_open_v2.memory-database",
            Self::SqlitePrepareV2 => "sqlite3_prepare_v2.single-statement-span",
            Self::SqliteFinalize => "sqlite3_finalize.owned-statement",
            Self::SqliteClose => "sqlite3_close_v2.owned-database",
            Self::SqliteOpen => "sqlite3_open.path-database",
            Self::SqliteAutocommit => "sqlite3_get_autocommit.transaction-state",
            Self::SqliteColumnBytes => "sqlite3_column_bytes.column-length",
            Self::SqliteColumnBlob => "sqlite3_column_blob.borrowed-blob",
            Self::SqliteColumnText => "sqlite3_column_text.borrowed-utf8",
            Self::SqliteColumnInteger => "sqlite3_column_int64.integer-value",
            Self::SqliteColumnType => "sqlite3_column_type.column-kind",
            Self::SqliteColumnCount => "sqlite3_column_count.column-count",
            Self::SqliteBindBlob64 => "sqlite3_bind_blob64.copied-byte-span",
            Self::SqliteBindText64 => "sqlite3_bind_text64.copied-utf8-span",
            Self::SqliteBindInteger => "sqlite3_bind_int64.integer-value",
            Self::SqliteBindNull => "sqlite3_bind_null.null-value",
            Self::SqliteParameterCount => "sqlite3_bind_parameter_count.parameter-count",
            Self::SqliteStep => "sqlite3_step.statement-progress",
            Self::CfDataCreate => "CFDataCreate.copied-span",
            Self::CfArrayCreateOne => "CFArrayCreate.borrowed-identity",
            Self::CfRelease => "CFRelease.owned-object",
            Self::SecCertificateCreate => "SecCertificateCreateWithData.der",
            Self::SecKeychainOpen => "SecKeychainOpen.explicit-path",
            Self::SecIdentityFind => "SecIdentityCreateWithCertificate.keychain-identity",
            Self::SslServerContext => "SSLCreateContext.server-stream",
            Self::SslMinimumTls12 => "SSLSetProtocolVersionMin.tls12",
            Self::SslSetCertificate => "SSLSetCertificate.local-identity",
            Self::TlsSocketAllocate => "malloc.tls-callback-state",
            Self::TlsSocketRelease => "free.tls-callback-state",
            Self::SslAttachSocket => "SSLSetIOFuncs.fixed-socket-callbacks",
            Self::SslSetConnection => "SSLSetConnection.live-socket-state",
            Self::SslHandshake => "SSLHandshake.nonblocking-socket",
            Self::SslRead => "SSLRead.exclusive-byte-span",
            Self::SslWrite => "SSLWrite.shared-byte-span",
            Self::SslClose => "SSLClose.nonblocking-socket",
            Self::DyldGetImageHeader => "_dyld_get_image_header.loaded-macho-commands",
            Self::StoreOpenAt => "openat",
            Self::StoreRenameAt => "renameat",
            Self::StoreUnlinkAt => "unlinkat",
            Self::StoreEffectiveUser => "geteuid",
            Self::StoreExecutablePath => "_NSGetExecutablePath",
            _ => self.name(),
        };
        format!("{}.{name}.v1", self.library().assumption_prefix())
    }

    pub const fn provider_only(self) -> bool {
        matches!(
            self,
            Self::SocketPoll
                | Self::SocketNonblocking
                | Self::ProcessFork
                | Self::ProcessWait
                | Self::ProcessTerminate
                | Self::ProcessExit
                | Self::ProcessIdentity
                | Self::ProcessParent
                | Self::ProcessPause
                | Self::ProcessBlockTermination
                | Self::ProcessTerminationPending
                | Self::RegularFileLength
                | Self::WallClockSeconds
                | Self::SocketShutdownWrite
                | Self::FileReadAt
                | Self::FileWriteAt
                | Self::FileSync
                | Self::FileResize
                | Self::SocketConnect
                | Self::SocketPendingError
                | Self::BindIpv6
                | Self::GetSocketNameIpv6
                | Self::SocketConnectIpv6
                | Self::DnsResolveIpv4
                | Self::DnsResolveIpv6
                | Self::CfDataCreate
                | Self::CfArrayCreateOne
                | Self::CfRelease
                | Self::SecCertificateCreate
                | Self::SecKeychainOpen
                | Self::SecIdentityFind
                | Self::SslServerContext
                | Self::SslMinimumTls12
                | Self::SslSetCertificate
                | Self::TlsSocketAllocate
                | Self::TlsSocketRelease
                | Self::SslAttachSocket
                | Self::SslHandshake
                | Self::SslRead
                | Self::SslWrite
                | Self::SslClose
                | Self::SqliteOpenMemory
                | Self::SqlitePrepareOne
                | Self::SqliteFinalize
                | Self::SqliteClose
                | Self::SqliteStep
                | Self::SqliteParameterCount
                | Self::SqliteBindNull
                | Self::SqliteBindInteger
                | Self::SqliteBindText
                | Self::SqliteBindBlob
                | Self::SqliteColumnCount
                | Self::SqliteColumnType
                | Self::SqliteColumnInteger
                | Self::SqliteColumnLength
                | Self::SqliteColumnByte
                | Self::SqliteOpenFile
                | Self::SqliteAutocommit
                | Self::PipeCreate
                | Self::PipeNoSignal
                | Self::Entropy
                | Self::TlsEngineOpen
                | Self::TlsEngineCall
                | Self::TlsEngineClose
                | Self::LinuxGetdents64
                | Self::LinuxProcessRun
                | Self::LinuxStableReadAt
                | Self::LinuxPipeWrite
                | Self::LinuxProcessPause
                | Self::DarwinPollBatch
                | Self::LinuxPollBatch
                | Self::DarwinEnvFind
                | Self::LinuxEnvFind
                | Self::LinuxSqliteVersion
                | Self::EnvValueByte
                | Self::DarwinSubprocessReplace
                | Self::LinuxSubprocessReplace
                | Self::LinuxSubprocessSpawnStdio
                | Self::DarwinSubprocessSpawnStdio
                | Self::LinuxUdpSocket
                | Self::LinuxUnixSocket
                | Self::BindUnix
                | Self::SocketConnectUnix
                | Self::SetIpv6Only
                | Self::DarwinUdpSendTo
                | Self::DarwinUdpRecvMsg
                | Self::LinuxUdpSendTo
                | Self::LinuxUdpRecvMsg
                | Self::SignalMask
                | Self::SignalTakePending
        )
    }

    pub const fn external_abi(self) -> Option<Abi> {
        // A direct byte slice occupies consecutive pointer and size_t
        // registers. The returned ssize_t is its unchanged 64-bit pattern.
        if let Some((operation, _)) = self.checked_path() {
            return operation.external_abi();
        }
        Some(match self {
            Self::LinuxSqliteVersion => scalar_abi(&[], UINT32),
            Self::Read | Self::LinuxGetdents64 => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[1],
                projections: &[],
            },
            Self::Write | Self::LinuxPipeWrite => Abi {
                params: &[UINT32, BYTES],
                result: WORD,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::DarwinPollBatch | Self::LinuxPollBatch => Abi {
                params: &[MUTABLE_BYTES, UINT32],
                result: UINT32,
                reads: &[0],
                writes: &[0],
                projections: &[],
            },
            Self::DarwinEnvFind | Self::LinuxEnvFind => Abi {
                params: &[BYTES],
                result: WORD,
                reads: &[0],
                writes: &[],
                projections: &[],
            },
            Self::EnvValueByte => scalar_abi(&[WORD, WORD], Ty::Unsigned(8)),
            Self::LinuxUdpSocket | Self::SignalTakePending => scalar_abi(&[UINT32], UINT32),
            Self::LinuxUnixSocket => scalar_abi(&[], UINT32),
            Self::SignalMask => scalar_abi(&[UINT32, Ty::Bool], UINT32),
            Self::DarwinUdpSendTo | Self::LinuxUdpSendTo => Abi {
                params: &[UINT32, BYTES, BYTES],
                result: WORD,
                reads: &[1, 2],
                writes: &[],
                projections: &[],
            },
            Self::DarwinUdpRecvMsg | Self::LinuxUdpRecvMsg => Abi {
                params: &[UINT32, MUTABLE_BYTES, MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[1, 2],
                projections: &[],
            },
            Self::PosixSpawnActionsInit
            | Self::PosixSpawnActionsDup2
            | Self::PosixSpawnActionsDestroy => return None,
            Self::LinuxSubprocessSpawnStdio | Self::DarwinSubprocessSpawnStdio => Abi {
                params: &[BYTES, BYTES, BYTES, WORD],
                result: UINT32,
                reads: &[0, 1, 2],
                writes: &[],
                projections: &[],
            },
            Self::DarwinSubprocessReplace | Self::LinuxSubprocessReplace => Abi {
                params: &[BYTES, BYTES, BYTES],
                result: UINT32,
                reads: &[0, 1, 2],
                writes: &[],
                projections: &[],
            },
            Self::FileReadAt | Self::LinuxStableReadAt => Abi {
                params: &[UINT32, MUTABLE_BYTES, WORD],
                result: WORD,
                reads: &[],
                writes: &[1],
                projections: &[],
            },
            Self::FileWriteAt => Abi {
                params: &[UINT32, BYTES, WORD],
                result: WORD,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::FileSync => scalar_abi(&[UINT32], UINT32),
            Self::FileResize => scalar_abi(&[UINT32, WORD], UINT32),
            Self::Close => Abi {
                params: &[UINT32],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::Open => Abi {
                params: &[BYTES, UINT32, MODE],
                result: UINT32,
                reads: &[0],
                writes: &[],
                projections: &[(0, Projection::CString), (2, Projection::VariadicWord)],
            },
            Self::Mkstemp => Abi {
                params: &[MUTABLE_BYTES],
                result: UINT32,
                reads: &[0],
                writes: &[0],
                projections: &[(0, Projection::CString)],
            },
            Self::Rename => Abi {
                params: &[BYTES, BYTES],
                result: UINT32,
                reads: &[0, 1],
                writes: &[],
                projections: &[(0, Projection::CString), (1, Projection::CString)],
            },
            Self::Unlink => Abi {
                params: &[BYTES],
                result: UINT32,
                reads: &[0],
                writes: &[],
                projections: &[(0, Projection::CString)],
            },
            Self::Mkdir => Abi {
                params: &[BYTES, MODE],
                result: UINT32,
                reads: &[0],
                writes: &[],
                projections: &[(0, Projection::CString)],
            },
            Self::Fchmod => Abi {
                params: &[UINT32, MODE],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::Getattrlistbulk => Abi {
                params: &[UINT32, ATTRIBUTE_LIST, MUTABLE_BYTES, WORD],
                result: UINT32,
                reads: &[1],
                writes: &[2],
                projections: &[(1, Projection::FixedSlice(6))],
            },
            Self::Socket => Abi {
                params: &[UINT32, UINT32, UINT32],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::DnsResolveIpv4 | Self::DnsResolveIpv6 => Abi {
                params: &[BYTES, MUTABLE_BYTES],
                result: UINT32,
                reads: &[0],
                writes: &[1],
                projections: &[],
            },
            Self::BindIpv4 | Self::SocketConnect => Abi {
                params: &[UINT32, BYTES],
                result: UINT32,
                reads: &[1],
                writes: &[],
                projections: &[(1, Projection::ExactSliceExtent(IPV4_SOCKADDR_BYTES))],
            },
            Self::BindIpv6 | Self::SocketConnectIpv6 => Abi {
                params: &[UINT32, BYTES],
                result: UINT32,
                reads: &[1],
                writes: &[],
                projections: &[(1, Projection::ExactSliceExtent(IPV6_SOCKADDR_BYTES))],
            },
            Self::BindUnix | Self::SocketConnectUnix => Abi {
                params: &[UINT32, BYTES],
                result: UINT32,
                reads: &[1],
                writes: &[],
                projections: &[(1, Projection::ExactSliceExtent(UNIX_SOCKADDR_BYTES))],
            },
            Self::Listen => Abi {
                params: &[UINT32, UINT32],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::Accept | Self::SetSocketReuse | Self::SetIpv6Only | Self::SetCloseOnExec => Abi {
                params: &[UINT32],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::GetSocketNameIpv4 => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[1],
                projections: &[(1, Projection::ExactSliceExtent(IPV4_SOCKADDR_BYTES))],
            },
            Self::GetSocketNameIpv6 => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[1],
                projections: &[(1, Projection::ExactSliceExtent(IPV6_SOCKADDR_BYTES))],
            },
            Self::SocketPendingError => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[1],
                projections: &[(1, Projection::ExactSliceExtent(4))],
            },
            Self::Recv => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[1],
                projections: &[],
            },
            Self::SendNoSignal => Abi {
                params: &[UINT32, BYTES],
                result: WORD,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::ErrnoValue => Abi {
                params: &[],
                result: UINT32,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::ClockMonotonic => Abi {
                params: &[UINT32],
                result: WORD,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::SocketPoll => scalar_abi(&[UINT32, MODE, UINT32], UINT32),
            Self::SocketNonblocking
            | Self::ProcessPause
            | Self::LinuxProcessPause
            | Self::SocketShutdownWrite => scalar_abi(&[UINT32], UINT32),
            Self::ProcessFork
            | Self::ProcessIdentity
            | Self::ProcessParent
            | Self::ProcessBlockTermination
            | Self::ProcessTerminationPending => scalar_abi(&[], UINT32),
            Self::ProcessWait => scalar_abi(&[UINT32, Ty::Bool], WORD),
            Self::ProcessTerminate => scalar_abi(&[UINT32, Ty::Bool], UINT32),
            Self::ProcessExit => scalar_abi(&[Ty::Unsigned(8)], Ty::Unit),
            Self::RegularFileLength => scalar_abi(&[UINT32], WORD),
            Self::WallClockSeconds => scalar_abi(&[], WORD),
            Self::SqliteOpenMemory => scalar_abi(&[], WORD),
            Self::PipeCreate => scalar_abi(&[], WORD),
            Self::PipeNoSignal => scalar_abi(&[UINT32], UINT32),
            Self::TlsEngineOpen => Abi {
                params: &[BYTES],
                result: WORD,
                reads: &[0],
                writes: &[],
                projections: &[],
            },
            Self::TlsEngineCall => Abi {
                params: &[WORD, UINT32, MUTABLE_BYTES],
                result: WORD,
                reads: &[2],
                writes: &[2],
                projections: &[],
            },
            Self::TlsEngineClose => scalar_abi(&[WORD], Ty::Unit),
            Self::Entropy => Abi {
                params: &[MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[0],
                projections: &[],
            },
            Self::SqlitePrepareOne => Abi {
                params: &[WORD, BYTES],
                result: WORD,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::SqliteFinalize | Self::SqliteClose => scalar_abi(&[WORD], UINT32),
            Self::SqliteStep => scalar_abi(&[WORD], UINT32),
            Self::SqliteParameterCount => scalar_abi(&[WORD], UINT32),
            Self::SqliteBindNull => scalar_abi(&[WORD, UINT32], UINT32),
            Self::SqliteBindInteger => scalar_abi(&[WORD, UINT32, Ty::Signed(64)], UINT32),
            Self::SqliteBindText => sqlite_bind_bytes_abi(),
            Self::SqliteBindBlob => sqlite_bind_bytes_abi(),
            Self::SqliteColumnCount => scalar_abi(&[WORD], UINT32),
            Self::SqliteColumnType => scalar_abi(&[WORD, UINT32], UINT32),
            Self::SqliteColumnInteger => scalar_abi(&[WORD, UINT32], Ty::Signed(64)),
            Self::SqliteColumnLength => scalar_abi(&[WORD, UINT32, Ty::Bool], UINT32),
            Self::SqliteColumnByte => scalar_abi(&[WORD, UINT32, Ty::Bool, UINT32], UINT32),
            Self::SqliteAutocommit => scalar_abi(&[WORD], UINT32),
            Self::SqliteOpenFile => Abi {
                params: &[BYTES],
                result: WORD,
                reads: &[0],
                writes: &[],
                projections: &[],
            },
            Self::CfDataCreate | Self::SecKeychainOpen => Abi {
                params: &[BYTES],
                result: WORD,
                reads: &[0],
                writes: &[],
                projections: &[],
            },
            Self::CfArrayCreateOne | Self::SecCertificateCreate => scalar_abi(&[WORD], WORD),
            Self::CfRelease => scalar_abi(&[WORD], Ty::Unit),
            Self::SecIdentityFind => scalar_abi(&[WORD, WORD], WORD),
            Self::SslServerContext => scalar_abi(&[], WORD),
            Self::SslMinimumTls12 => scalar_abi(&[WORD], UINT32),
            Self::SslSetCertificate => scalar_abi(&[WORD, WORD], UINT32),
            Self::TlsSocketAllocate => scalar_abi(&[UINT32], WORD),
            Self::TlsSocketRelease => scalar_abi(&[WORD], Ty::Unit),
            Self::SslAttachSocket => scalar_abi(&[WORD, WORD], UINT32),
            Self::SslHandshake | Self::SslClose => scalar_abi(&[WORD, WORD], WORD),
            Self::SslRead => Abi {
                params: &[WORD, WORD, MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[2],
                projections: &[],
            },
            Self::SslWrite => Abi {
                params: &[WORD, WORD, BYTES],
                result: WORD,
                reads: &[2],
                writes: &[],
                projections: &[],
            },
            Self::MemoryMap => Abi {
                params: &[WORD],
                result: Ty::ByteRegion,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::MemoryUnmap => Abi {
                params: &[Ty::ByteRegion],
                result: Ty::Unit,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::ProcessArgc => Abi {
                params: &[],
                result: WORD,
                reads: &[],
                writes: &[],
                projections: &[],
            },
            Self::ProcessCopyArg => Abi {
                params: &[WORD, MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[1],
                projections: &[],
            },
            Self::StoreEffectiveUser => scalar_abi(&[], UINT32),
            Self::StoreExecutablePath => Abi {
                params: &[MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[0],
                projections: &[],
            },
            Self::StoreDescriptorStat | Self::StoreDescriptorPath => Abi {
                params: &[UINT32, MUTABLE_BYTES],
                result: UINT32,
                reads: &[],
                writes: &[1],
                projections: &[],
            },
            Self::StoreOpenAt => Abi {
                params: &[UINT32, BYTES, UINT32, MODE],
                result: UINT32,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::StoreRenameAt => Abi {
                params: &[UINT32, BYTES, BYTES],
                result: UINT32,
                reads: &[1, 2],
                writes: &[],
                projections: &[],
            },
            Self::StoreUnlinkAt => Abi {
                params: &[UINT32, BYTES],
                result: UINT32,
                reads: &[1],
                writes: &[],
                projections: &[],
            },
            Self::ProcessImageUuid => Abi {
                params: &[MUTABLE_BYTES],
                result: WORD,
                reads: &[],
                writes: &[0],
                projections: &[],
            },
            Self::ProcessRun => Abi {
                params: &[BYTES, BYTES],
                result: UINT32,
                reads: &[0, 1],
                writes: &[],
                projections: &[(0, Projection::CString)],
            },
            Self::LinuxProcessRun => Abi {
                params: &[BYTES, BYTES],
                result: UINT32,
                reads: &[0, 1],
                writes: &[],
                projections: &[],
            },
            Self::Mmap
            | Self::SqliteOpenV2
            | Self::SqlitePrepareV2
            | Self::SqliteBindText64
            | Self::SqliteBindBlob64
            | Self::SqliteColumnText
            | Self::SqliteColumnBlob
            | Self::SqliteColumnBytes
            | Self::SqliteOpen
            | Self::GetAddrInfo
            | Self::FreeAddrInfo
            | Self::GetChar
            | Self::PutChar
            | Self::NsGetArgc
            | Self::NsGetArgv
            | Self::PosixSpawn
            | Self::DyldGetImageHeader
            | Self::WaitPid
            | Self::NsGetEnviron
            | Self::Errno
            | Self::OpenChecked
            | Self::MkstempChecked
            | Self::RenameChecked
            | Self::UnlinkChecked
            | Self::MkdirChecked
            | Self::ProcessRunChecked
            | Self::PthreadCreate
            | Self::PthreadJoin
            | Self::MutexLock
            | Self::MutexUnlock
            | Self::MutexTryLock
            | Self::SslSetConnection => return None,
        })
    }
}

const fn sqlite_bind_bytes_abi() -> Abi {
    Abi {
        params: &[WORD, UINT32, BYTES],
        result: UINT32,
        reads: &[2],
        writes: &[],
        projections: &[],
    }
}

const fn scalar_abi(params: &'static [Ty], result: Ty) -> Abi {
    Abi {
        params,
        result,
        reads: &[],
        writes: &[],
        projections: &[],
    }
}

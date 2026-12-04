// Copyright Bret Taylor

//! Static bindings for checked Linux I/O, memory mapping, clocks, and arguments.

use std::collections::BTreeMap;

use crate::asm::ObjectCode;

#[path = "linux_argv.rs"]
mod argv;
#[path = "linux_clock.rs"]
mod clock;
#[path = "linux_entropy.rs"]
mod entropy;
#[path = "linux_env.rs"]
mod environment;
#[path = "linux_fd.rs"]
mod fd;
#[path = "linux_identity.rs"]
mod identity;
#[path = "linux_pipe.rs"]
mod pipe;
#[path = "linux_poll_batch.rs"]
mod poll_batch;
#[path = "linux_process.rs"]
mod process;
#[path = "linux_publish.rs"]
mod publish;
#[path = "linux_rooted.rs"]
mod rooted;
#[path = "linux_signal.rs"]
mod signal;
#[path = "linux_spawn_stdio.rs"]
mod spawn_stdio;
#[path = "linux_store.rs"]
mod store;
#[path = "linux_tcp.rs"]
mod tcp;
#[path = "linux_threads.rs"]
mod threads;
#[path = "linux_udp.rs"]
mod udp;
#[path = "linux_workers.rs"]
mod workers;

const BL: [u8; 4] = 0x9400_0000_u32.to_le_bytes();
pub(crate) const IMAGE_IDENTITY_BYTES: usize = 16;

pub(crate) enum Scope {
    StandardIo,
    MemoryMapping,
    ClockRead,
    DescriptorIo,
    Publication,
    ProcessArguments,
    ProcessRun,
    DescriptorPath,
    ImageIdentity,
    Tcp,
    UnixSocket,
    Udp,
    Signals,
    Entropy,
    Pipe,
    ProcessWorkers,
    Rooted,
    PollBatch,
    Environment,
    SubprocessReplace,
    SubprocessStdio,
    ScopedThreads,
    Mutexes,
}

impl Scope {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::StandardIo => "standard byte I/O",
            Self::MemoryMapping => "memory mapping",
            Self::ClockRead => "clock read",
            Self::DescriptorIo => "file descriptor I/O",
            Self::Publication => "file publication",
            Self::ProcessArguments => "process argument",
            Self::ProcessRun => "process run",
            Self::DescriptorPath => "descriptor path",
            Self::ImageIdentity => "image identity",
            Self::Tcp => "TCP",
            Self::UnixSocket => "Unix stream socket",
            Self::Udp => "UDP datagram",
            Self::Signals => "signal mask and selection",
            Self::Entropy => "entropy",
            Self::Pipe => "pipe",
            Self::ProcessWorkers => "process worker",
            Self::Rooted => "rooted file",
            Self::PollBatch => "poll batch",
            Self::Environment => "process environment",
            Self::SubprocessReplace => "explicit subprocess environment",
            Self::SubprocessStdio => "exec with child stdin/stdout",
            Self::ScopedThreads => "scoped threads",
            Self::Mutexes => "mutex synchronization",
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Binding {
    Read,
    Write,
    WriteFd,
    Map,
    Unmap,
    Monotonic,
    Realtime,
    OpenFd,
    CloseFd,
    ReadFd,
    Argc,
    Argv,
    ReadAt,
    WriteAt,
    FileSync,
    FileResize,
    Stat,
    Getdents,
    RenamePath,
    UnlinkPath,
    MkdirPath,
    FileMode,
    RunProcess,
    DescriptorPath,
    StableReadAt,
    Socket,
    UnixSocket,
    Bind,
    Listen,
    Accept,
    Connect,
    SocketName,
    Receive,
    Send,
    SocketReuse,
    SocketError,
    Shutdown,
    Poll,
    Entropy,
    PipeOpen,
    PipeWrite,
    WorkerFork,
    WorkerWait,
    WorkerTerminate,
    WorkerIdentity,
    WorkerParent,
    WorkerBlockTermination,
    WorkerTerminationPending,
    WorkerPause,
    RootOpen,
    RootRename,
    RootUnlink,
    PollBatch,
    EnvironmentFind,
    SubprocessReplace,
    ImageIdentity,
    UdpSocket,
    UdpSend,
    UdpReceive,
    SignalMask,
    SignalTake,
    SpawnStdio,
    SocketIpv6Only,
    ThreadStart,
    ThreadJoin,
    MutexLock,
    MutexUnlock,
    MutexTryLock,
}

impl Binding {
    const ORDER: [Self; 68] = [
        Self::Read,
        Self::Write,
        Self::WriteFd,
        Self::Map,
        Self::Unmap,
        Self::Monotonic,
        Self::Realtime,
        Self::OpenFd,
        Self::CloseFd,
        Self::ReadFd,
        Self::Argc,
        Self::Argv,
        Self::ReadAt,
        Self::WriteAt,
        Self::FileSync,
        Self::FileResize,
        Self::Stat,
        Self::Getdents,
        Self::RenamePath,
        Self::UnlinkPath,
        Self::MkdirPath,
        Self::FileMode,
        Self::RunProcess,
        Self::DescriptorPath,
        Self::StableReadAt,
        Self::Socket,
        Self::Bind,
        Self::Listen,
        Self::Accept,
        Self::Connect,
        Self::SocketName,
        Self::Receive,
        Self::Send,
        Self::SocketReuse,
        Self::SocketError,
        Self::Shutdown,
        Self::Poll,
        Self::Entropy,
        Self::PipeOpen,
        Self::PipeWrite,
        Self::WorkerFork,
        Self::WorkerWait,
        Self::WorkerTerminate,
        Self::WorkerIdentity,
        Self::WorkerParent,
        Self::WorkerBlockTermination,
        Self::WorkerTerminationPending,
        Self::WorkerPause,
        Self::RootOpen,
        Self::RootRename,
        Self::RootUnlink,
        Self::PollBatch,
        Self::EnvironmentFind,
        Self::SubprocessReplace,
        Self::UdpSocket,
        Self::UdpSend,
        Self::UdpReceive,
        Self::SignalMask,
        Self::SignalTake,
        Self::ThreadStart,
        Self::ThreadJoin,
        Self::MutexLock,
        Self::MutexUnlock,
        Self::MutexTryLock,
        Self::ImageIdentity,
        Self::SpawnStdio,
        Self::SocketIpv6Only,
        Self::UnixSocket,
    ];

    pub(crate) fn for_symbol(symbol: &str) -> Option<Self> {
        match symbol {
            "_getchar" => Some(Self::Read),
            "_putchar" => Some(Self::Write),
            "_write" => Some(Self::WriteFd),
            "_mmap" => Some(Self::Map),
            "_munmap" => Some(Self::Unmap),
            "_clock_gettime_nsec_np" => Some(Self::Monotonic),
            "_time" => Some(Self::Realtime),
            "_open" => Some(Self::OpenFd),
            "_close" => Some(Self::CloseFd),
            "_read" => Some(Self::ReadFd),
            "__NSGetArgc" => Some(Self::Argc),
            "__NSGetArgv" => Some(Self::Argv),
            "_pread" => Some(Self::ReadAt),
            "_pwrite" => Some(Self::WriteAt),
            "_fsync" => Some(Self::FileSync),
            "_ftruncate" => Some(Self::FileResize),
            "_fstat" => Some(Self::Stat),
            "_getdents64" => Some(Self::Getdents),
            "_rename" => Some(Self::RenamePath),
            "_unlink" => Some(Self::UnlinkPath),
            "_mkdir" => Some(Self::MkdirPath),
            "_fchmod" => Some(Self::FileMode),
            "_truss_linux_process_run" => Some(Self::RunProcess),
            "_fcntl" => Some(Self::DescriptorPath),
            "_truss_linux_image_identity" => Some(Self::ImageIdentity),
            "_truss_linux_stable_read_at" => Some(Self::StableReadAt),
            "_socket" => Some(Self::Socket),
            "_truss_linux_unix_socket" => Some(Self::UnixSocket),
            "_bind" => Some(Self::Bind),
            "_listen" => Some(Self::Listen),
            "_accept" => Some(Self::Accept),
            "_connect" => Some(Self::Connect),
            "_getsockname" => Some(Self::SocketName),
            "_recv" => Some(Self::Receive),
            "_send" => Some(Self::Send),
            "_setsockopt" => Some(Self::SocketReuse),
            "_truss_ipv6_only" => Some(Self::SocketIpv6Only),
            "_getsockopt" => Some(Self::SocketError),
            "_shutdown" => Some(Self::Shutdown),
            "_poll" => Some(Self::Poll),
            "_getentropy" => Some(Self::Entropy),
            "_pipe" => Some(Self::PipeOpen),
            "_truss_linux_pipe_write" => Some(Self::PipeWrite),
            "_fork" => Some(Self::WorkerFork),
            "_waitpid" => Some(Self::WorkerWait),
            "_kill" => Some(Self::WorkerTerminate),
            "_getpid" => Some(Self::WorkerIdentity),
            "_getppid" => Some(Self::WorkerParent),
            "_sigprocmask" => Some(Self::WorkerBlockTermination),
            "_sigpending" => Some(Self::WorkerTerminationPending),
            "_truss_linux_process_pause" => Some(Self::WorkerPause),
            "_openat" => Some(Self::RootOpen),
            "_renameat" => Some(Self::RootRename),
            "_unlinkat" => Some(Self::RootUnlink),
            "_truss_linux_poll_batch" => Some(Self::PollBatch),
            "_truss_linux_env_find" => Some(Self::EnvironmentFind),
            "_truss_linux_subprocess_replace" => Some(Self::SubprocessReplace),
            "_truss_linux_subprocess_spawn_stdio" => Some(Self::SpawnStdio),
            "_truss_linux_udp_socket" => Some(Self::UdpSocket),
            "_truss_linux_udp_sendto" => Some(Self::UdpSend),
            "_truss_linux_udp_recvmsg" => Some(Self::UdpReceive),
            "_pthread_sigmask" => Some(Self::SignalMask),
            "_sigwait" => Some(Self::SignalTake),
            "_pthread_create" => Some(Self::ThreadStart),
            "_pthread_join" => Some(Self::ThreadJoin),
            "_os_unfair_lock_lock" => Some(Self::MutexLock),
            "_os_unfair_lock_unlock" => Some(Self::MutexUnlock),
            "_os_unfair_lock_trylock" => Some(Self::MutexTryLock),
            _ => None,
        }
    }

    pub(crate) fn scope(self) -> Scope {
        match self {
            Self::Read | Self::Write => Scope::StandardIo,
            Self::Map | Self::Unmap => Scope::MemoryMapping,
            Self::Monotonic | Self::Realtime => Scope::ClockRead,
            Self::WriteFd
            | Self::OpenFd
            | Self::CloseFd
            | Self::ReadFd
            | Self::ReadAt
            | Self::StableReadAt
            | Self::WriteAt
            | Self::FileSync
            | Self::FileResize
            | Self::Stat
            | Self::Getdents => Scope::DescriptorIo,
            Self::RenamePath | Self::UnlinkPath | Self::MkdirPath | Self::FileMode => {
                Scope::Publication
            }
            Self::Argc | Self::Argv => Scope::ProcessArguments,
            Self::RunProcess => Scope::ProcessRun,
            Self::DescriptorPath => Scope::DescriptorPath,
            Self::ImageIdentity => Scope::ImageIdentity,
            Self::Socket
            | Self::Bind
            | Self::Listen
            | Self::Accept
            | Self::Connect
            | Self::SocketName
            | Self::Receive
            | Self::Send
            | Self::SocketReuse
            | Self::SocketIpv6Only
            | Self::SocketError
            | Self::Shutdown
            | Self::Poll => Scope::Tcp,
            Self::Entropy => Scope::Entropy,
            Self::PipeOpen | Self::PipeWrite => Scope::Pipe,
            Self::WorkerFork
            | Self::WorkerWait
            | Self::WorkerTerminate
            | Self::WorkerIdentity
            | Self::WorkerParent
            | Self::WorkerBlockTermination
            | Self::WorkerTerminationPending
            | Self::WorkerPause => Scope::ProcessWorkers,
            Self::RootOpen | Self::RootRename | Self::RootUnlink => Scope::Rooted,
            Self::PollBatch => Scope::PollBatch,
            Self::EnvironmentFind => Scope::Environment,
            Self::SubprocessReplace => Scope::SubprocessReplace,
            Self::SpawnStdio => Scope::SubprocessStdio,
            Self::UnixSocket => Scope::UnixSocket,
            Self::UdpSocket | Self::UdpSend | Self::UdpReceive => Scope::Udp,
            Self::SignalMask | Self::SignalTake => Scope::Signals,
            Self::ThreadStart | Self::ThreadJoin => Scope::ScopedThreads,
            Self::MutexLock | Self::MutexUnlock | Self::MutexTryLock => Scope::Mutexes,
        }
    }

    pub(crate) fn words(self) -> &'static [u32] {
        match self {
            Self::Read => &[
                0xd100_43ff, // sub sp, sp, #16
                0x3900_03ff, // strb wzr, [sp] (initialize scratch even on EOF)
                0xd280_0000, // mov x0, #0
                0x9100_03e1, // mov x1, sp
                0xd280_0022, // mov x2, #1
                0xd280_07e8, // mov x8, #63 (read)
                0xd400_0001, // svc #0
                0xf100_041f, // cmp x0, #1
                0x3940_03e9, // ldrb w9, [sp]
                0x1280_0000, // movn w0, #0 (EOF/error sentinel for caller)
                0x1a80_0120, // csel w0, w9, w0, eq
                0x9100_43ff, // add sp, sp, #16
                0xd65f_03c0, // ret
            ],
            Self::Write => &[
                0xd100_43ff, // sub sp, sp, #16
                0x3900_03e0, // strb w0, [sp]
                0xd280_0020, // mov x0, #1
                0x9100_03e1, // mov x1, sp
                0xd280_0022, // mov x2, #1
                0xd280_0808, // mov x8, #64 (write)
                0xd400_0001, // svc #0
                0xf100_041f, // cmp x0, #1
                0x3940_03e9, // ldrb w9, [sp]
                0x1280_0000, // movn w0, #0 (failed write sentinel for caller)
                0x1a80_0120, // csel w0, w9, w0, eq
                0x9100_43ff, // add sp, sp, #16
                0xd65f_03c0, // ret
            ],
            Self::WriteFd => fd::WRITE,
            Self::Map => &[
                0x5280_0443, // mov w3, #34 (Linux MAP_PRIVATE | MAP_ANONYMOUS)
                0xd280_1bc8, // mov x8, #222 (mmap)
                0xd400_0001, // svc #0
                0xb13f_fc1f, // cmn x0, #4095 (carry for the raw Linux error range)
                0xda9f_3000, // csinv x0, x0, xzr, lo (normalize failure to MAP_FAILED)
                0xd65f_03c0, // ret
            ],
            Self::Unmap => &[
                0xd280_1ae8, // mov x8, #215 (munmap)
                0xd400_0001, // svc #0
                0xd65f_03c0, // ret
            ],
            Self::Monotonic => clock::MONOTONIC,
            Self::Realtime => clock::REALTIME,
            Self::OpenFd => publish::OPEN,
            Self::CloseFd => fd::CLOSE,
            Self::ReadFd => fd::READ,
            Self::Argc => argv::ARGC,
            Self::Argv => argv::ARGV,
            Self::ReadAt => fd::READ_AT,
            Self::StableReadAt => fd::STABLE_READ_AT,
            Self::WriteAt => fd::WRITE_AT,
            Self::FileSync => fd::SYNC,
            Self::FileResize => fd::RESIZE,
            Self::Stat => fd::STAT,
            Self::Getdents => fd::GETDENTS,
            Self::RenamePath => publish::RENAME,
            Self::UnlinkPath => publish::UNLINK,
            Self::MkdirPath => publish::MKDIR,
            Self::FileMode => publish::CHMOD,
            Self::RunProcess => process::RUN,
            Self::DescriptorPath => store::DESCRIPTOR_PATH,
            Self::ImageIdentity => identity::WORDS,
            Self::Socket => tcp::SOCKET,
            Self::UnixSocket => tcp::UNIX_SOCKET,
            Self::Bind => tcp::BIND,
            Self::Listen => tcp::LISTEN,
            Self::Accept => tcp::ACCEPT,
            Self::Connect => tcp::CONNECT,
            Self::SocketName => tcp::NAME,
            Self::Receive => tcp::RECEIVE,
            Self::Send => tcp::SEND,
            Self::SocketReuse => tcp::REUSE,
            Self::SocketIpv6Only => tcp::IPV6_ONLY,
            Self::SocketError => tcp::ERROR,
            Self::Shutdown => tcp::SHUTDOWN,
            Self::Poll => tcp::POLL,
            Self::Entropy => entropy::WORDS,
            Self::PipeOpen => pipe::OPEN,
            Self::PipeWrite => pipe::WRITE,
            Self::WorkerFork => workers::FORK,
            Self::WorkerWait => workers::WAIT,
            Self::WorkerTerminate => workers::TERMINATE,
            Self::WorkerIdentity => workers::IDENTITY,
            Self::WorkerParent => workers::PARENT,
            Self::WorkerBlockTermination => workers::BLOCK_TERMINATION,
            Self::WorkerTerminationPending => workers::TERMINATION_PENDING,
            Self::WorkerPause => workers::PAUSE,
            Self::RootOpen => rooted::OPEN,
            Self::RootRename => rooted::RENAME,
            Self::RootUnlink => rooted::UNLINK,
            Self::PollBatch => poll_batch::WORDS,
            Self::EnvironmentFind => environment::FIND,
            Self::SubprocessReplace => &process::REPLACE,
            Self::SpawnStdio => spawn_stdio::SPAWN,
            Self::UdpSocket => udp::SOCKET,
            Self::UdpSend => udp::SEND,
            Self::UdpReceive => udp::RECEIVE,
            Self::SignalMask => signal::MASK,
            Self::SignalTake => signal::TAKE,
            Self::ThreadStart => threads::THREAD_START,
            Self::ThreadJoin => threads::THREAD_JOIN,
            Self::MutexLock => threads::MUTEX_LOCK,
            Self::MutexUnlock => threads::MUTEX_UNLOCK,
            Self::MutexTryLock => threads::MUTEX_TRY_LOCK,
        }
    }
}

/// Byte offsets relative to the first instruction of the encoded program.
pub(crate) struct Layout {
    sites: BTreeMap<usize, Binding>,
    thunks: [Option<usize>; Binding::ORDER.len()],
    pub(crate) end: usize,
}

impl Layout {
    pub(crate) fn has_image_identity(&self) -> bool {
        self.thunks[Binding::ImageIdentity as usize].is_some()
    }

    pub(crate) fn entry_prefix(&self) -> &'static [u32] {
        if self.thunks[Binding::Argc as usize].is_some()
            || self.thunks[Binding::Argv as usize].is_some()
            || self.thunks[Binding::RunProcess as usize].is_some()
            || self.thunks[Binding::EnvironmentFind as usize].is_some()
        {
            argv::ENTRY_PREFIX
        } else {
            &[]
        }
    }

    pub(crate) fn from_code(code: &ObjectCode) -> Result<Self, String> {
        let mut sites = BTreeMap::new();
        let mut used = [false; Binding::ORDER.len()];
        for call in &code.external_calls {
            let kind = Binding::for_symbol(&call.symbol)
                .ok_or_else(|| format!("unsupported Linux host binding {}", call.symbol))?;
            let offset = call.offset as usize;
            if !offset.is_multiple_of(4)
                || code
                    .text
                    .get(offset..)
                    .and_then(|text| text.first_chunk::<4>())
                    != Some(&BL)
                || sites.insert(offset, kind).is_some()
            {
                return Err("invalid Linux runtime relocation".into());
            }
            used[kind as usize] = true;
        }

        let mut thunks = [None; Binding::ORDER.len()];
        let mut end = code.text.len();
        for kind in Binding::ORDER {
            if used[kind as usize] {
                thunks[kind as usize] = Some(end);
                end = end
                    .checked_add(4 * kind.words().len())
                    .ok_or("Linux runtime layout exceeds the address space")?;
            }
        }
        Ok(Self { sites, thunks, end })
    }

    pub(crate) fn bindings(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.sites
            .iter()
            .map(|(&site, &kind)| (site, self.thunks[kind as usize].unwrap()))
    }

    pub(crate) fn thunks(&self) -> impl Iterator<Item = (usize, Binding)> + '_ {
        Binding::ORDER
            .into_iter()
            .filter_map(|kind| self.thunks[kind as usize].map(|offset| (offset, kind)))
    }

    pub(crate) fn target(&self, offset: usize) -> Option<(usize, Binding)> {
        self.sites
            .get(&offset)
            .and_then(|&kind| self.thunks[kind as usize].map(|at| (at, kind)))
    }
}

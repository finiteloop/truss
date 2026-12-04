// Copyright Bret Taylor

//! Validate an ARM64 ELF's loader mapping, text, and local syscall bindings.

use std::ops::Range;

use truss::digest::sha256;

use crate::{asm::ObjectCode, linux_runtime};

const ELF_HEADER_SIZE: usize = 64;
const PROGRAM_HEADER_SIZE: usize = 56;
const ENTRY_SIZE: usize = 16;

pub(crate) struct VerifiedImage {
    pub(crate) entry: u64,
    pub(crate) text: Range<usize>,
    pub(crate) standard_io: bool,
    pub(crate) memory_mapping: bool,
    pub(crate) clock_read: bool,
    pub(crate) descriptor_io: bool,
    pub(crate) open_path: bool,
    pub(crate) file_operations: bool,
    pub(crate) stable_read_at: bool,
    pub(crate) descriptor_stat: bool,
    pub(crate) directory_batches: bool,
    pub(crate) publication: bool,
    pub(crate) process_arguments: bool,
    pub(crate) process_run: bool,
    pub(crate) descriptor_path: bool,
    pub(crate) image_identity: bool,
    pub(crate) tcp: bool,
    pub(crate) unix_socket: bool,
    pub(crate) udp: bool,
    pub(crate) signals: bool,
    pub(crate) entropy: bool,
    pub(crate) pipe: bool,
    pub(crate) process_workers: bool,
    pub(crate) rooted: bool,
    pub(crate) poll_batch: bool,
    pub(crate) environment: bool,
    pub(crate) subprocess_replace: bool,
    pub(crate) subprocess_stdio: bool,
    pub(crate) scoped_threads: bool,
    pub(crate) mutexes: bool,
}

#[derive(PartialEq, Eq)]
struct Segment {
    kind: u32,
    flags: u32,
    file_offset: u64,
    address: u64,
    physical_address: u64,
    file_size: u64,
    memory_size: u64,
    alignment: u64,
}

impl Segment {
    fn read(bytes: &[u8; PROGRAM_HEADER_SIZE]) -> Self {
        Self {
            kind: word(bytes, 0),
            flags: word(bytes, 4),
            file_offset: wide(bytes, 8),
            address: wide(bytes, 16),
            physical_address: wide(bytes, 24),
            file_size: wide(bytes, 32),
            memory_size: wide(bytes, 40),
            alignment: wide(bytes, 48),
        }
    }
}

pub(crate) fn verify(image: &[u8], expected: &ObjectCode) -> Result<VerifiedImage, String> {
    let runtime = linux_runtime::Layout::from_code(expected)?;
    let main = u64::from(expected.entry_offset);
    if !main.is_multiple_of(4)
        || main >= expected.text.len() as u64
        || !expected.text.len().is_multiple_of(4)
    {
        return Err("invalid encoded ELF text or entry point".into());
    }

    let (header, rest) = image
        .split_first_chunk::<ELF_HEADER_SIZE>()
        .ok_or("truncated ELF64 header")?;
    let entry = check_header(header)?;
    let (load_header, rest) = rest
        .split_first_chunk::<PROGRAM_HEADER_SIZE>()
        .ok_or("missing ELF load segment")?;
    let (stack_header, rest) = rest
        .split_first_chunk::<PROGRAM_HEADER_SIZE>()
        .ok_or("missing ELF stack segment")?;
    let load = Segment::read(load_header);
    let stack = Segment::read(stack_header);
    check_segments(&load, &stack, image.len() as u64)?;

    let entry_offset = image.len() - rest.len();
    if entry.checked_sub(load.address) != Some(entry_offset as u64) {
        return Err("ELF entry point is outside the canonical entry position".into());
    }
    let expected_prefix = runtime.entry_prefix();
    let prefix_bytes = std::mem::size_of_val(expected_prefix);
    let (prefix, rest) = rest
        .split_at_checked(prefix_bytes)
        .ok_or("truncated ELF process argument entry")?;
    for (index, &encoded) in expected_prefix.iter().enumerate() {
        if word(prefix, index * 4) != encoded {
            return Err(format!(
                "ELF process argument entry changed at offset {:#x}",
                index * 4
            ));
        }
    }
    let (stub, text) = rest
        .split_first_chunk::<ENTRY_SIZE>()
        .ok_or("truncated ELF entry sequence")?;
    if text.len() != runtime.end {
        return Err("ELF text size differs from encoded text".into());
    }
    let call_address = entry
        .checked_add(prefix_bytes as u64)
        .ok_or("ELF entry address overflows")?;
    let text_address = call_address
        .checked_add(ENTRY_SIZE as u64)
        .ok_or("encoded ELF text address overflows")?;
    let main_address = text_address
        .checked_add(main)
        .ok_or("encoded ELF entry address overflows")?;
    check_entry(stub, call_address, main_address)?;

    for (index, (linked, encoded)) in text
        .chunks_exact(4)
        .zip(expected.text.chunks_exact(4))
        .enumerate()
    {
        let offset = index * 4;
        if let Some((target, kind)) = runtime.target(offset) {
            let call = word(linked, 0);
            if bl_target(call, text_address + offset as u64) != Some(text_address + target as u64) {
                return Err(format!(
                    "ELF {} call changed at text offset {offset:#x}",
                    kind.scope().name()
                ));
            }
        } else if linked != encoded {
            return Err(format!(
                "ELF text instruction changed at text offset {offset:#x}"
            ));
        }
    }
    let mut standard_io = false;
    let mut memory_mapping = false;
    let mut clock_read = false;
    let mut descriptor_io = false;
    let mut open_path = false;
    let mut file_operations = false;
    let mut stable_read_at = false;
    let mut descriptor_stat = false;
    let mut directory_batches = false;
    let mut publication = false;
    let mut process_arguments = false;
    let mut process_run = false;
    let mut descriptor_path = false;
    let mut tcp = false;
    let mut unix_socket = false;
    let mut udp = false;
    let mut signals = false;
    let mut entropy = false;
    let mut pipe = false;
    let mut process_workers = false;
    let mut rooted = false;
    let mut poll_batch = false;
    let mut environment = false;
    let mut subprocess_replace = false;
    let mut subprocess_stdio = false;
    let mut scoped_threads = false;
    let mut mutexes = false;
    for (start, kind) in runtime.thunks() {
        match kind.scope() {
            linux_runtime::Scope::StandardIo => standard_io = true,
            linux_runtime::Scope::MemoryMapping => memory_mapping = true,
            linux_runtime::Scope::ClockRead => clock_read = true,
            linux_runtime::Scope::DescriptorIo => descriptor_io = true,
            linux_runtime::Scope::Publication => publication = true,
            linux_runtime::Scope::ProcessArguments => process_arguments = true,
            linux_runtime::Scope::ProcessRun => process_run = true,
            linux_runtime::Scope::DescriptorPath => descriptor_path = true,
            linux_runtime::Scope::ImageIdentity => (),
            linux_runtime::Scope::Tcp => tcp = true,
            linux_runtime::Scope::UnixSocket => unix_socket = true,
            linux_runtime::Scope::Udp => udp = true,
            linux_runtime::Scope::Signals => signals = true,
            linux_runtime::Scope::Entropy => entropy = true,
            linux_runtime::Scope::Pipe => pipe = true,
            linux_runtime::Scope::ProcessWorkers => process_workers = true,
            linux_runtime::Scope::Rooted => rooted = true,
            linux_runtime::Scope::PollBatch => poll_batch = true,
            linux_runtime::Scope::Environment => environment = true,
            linux_runtime::Scope::SubprocessReplace => subprocess_replace = true,
            linux_runtime::Scope::SubprocessStdio => subprocess_stdio = true,
            linux_runtime::Scope::ScopedThreads => scoped_threads = true,
            linux_runtime::Scope::Mutexes => mutexes = true,
        }
        open_path |= matches!(kind, linux_runtime::Binding::OpenFd);
        use linux_runtime::Binding::{
            FileResize, FileSync, Getdents, ReadAt, StableReadAt, Stat, WriteAt,
        };
        file_operations |= matches!(
            kind,
            ReadAt | StableReadAt | WriteAt | FileSync | FileResize
        );
        stable_read_at |= matches!(kind, StableReadAt);
        descriptor_stat |= matches!(kind, Stat);
        directory_batches |= matches!(kind, Getdents);
        let words = kind.words();
        let reserved = if matches!(kind, linux_runtime::Binding::ImageIdentity) {
            linux_runtime::IMAGE_IDENTITY_BYTES / 4
        } else {
            0
        };
        for (index, &encoded) in words[..words.len() - reserved].iter().enumerate() {
            let offset = start + 4 * index;
            if word(text, offset) != encoded {
                return Err(format!(
                    "ELF {} thunk changed at text offset {offset:#x}",
                    kind.scope().name()
                ));
            }
        }
    }
    let image_identity = runtime.has_image_identity();
    let text_end = if image_identity {
        let at = image.len() - linux_runtime::IMAGE_IDENTITY_BYTES;
        let (prefix, identity) = image.split_at(at);
        if *identity != sha256(prefix).as_bytes()[..linux_runtime::IMAGE_IDENTITY_BYTES] {
            return Err("ELF image identity does not match the linked prefix".into());
        }
        at
    } else {
        image.len()
    };
    Ok(VerifiedImage {
        entry,
        text: entry_offset + prefix_bytes + ENTRY_SIZE..text_end,
        standard_io,
        memory_mapping,
        clock_read,
        descriptor_io,
        open_path,
        file_operations,
        stable_read_at,
        descriptor_stat,
        directory_batches,
        publication,
        process_arguments,
        process_run,
        descriptor_path,
        image_identity,
        tcp,
        unix_socket,
        udp,
        signals,
        entropy,
        pipe,
        process_workers,
        rooted,
        poll_batch,
        environment,
        subprocess_replace,
        subprocess_stdio,
        scoped_threads,
        mutexes,
    })
}

fn check_header(header: &[u8; ELF_HEADER_SIZE]) -> Result<u64, String> {
    // Every field is pinned except the entry address, checked against the load mapping.
    if &header[..16] != b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
        || half(header, 16) != 2 // ET_EXEC
        || half(header, 18) != 183 // EM_AARCH64
        || word(header, 20) != 1
        || wide(header, 32) != ELF_HEADER_SIZE as u64
        || wide(header, 40) != 0 // Section table offset.
        || word(header, 48) != 0 // Machine flags.
        || half(header, 52) != ELF_HEADER_SIZE as u16
        || half(header, 54) != PROGRAM_HEADER_SIZE as u16
        || half(header, 56) != 2
        || header[58..] != [0; 6]
    // No section table.
    {
        return Err("executable does not have the canonical ARM64 ELF64 header".into());
    }
    Ok(wide(header, 24))
}

fn check_segments(load: &Segment, stack: &Segment, size: u64) -> Result<(), String> {
    const ADDRESS: u64 = 0x40_0000;
    if *load
        != (Segment {
            kind: 1,  // PT_LOAD
            flags: 5, // Read and execute.
            file_offset: 0,
            address: ADDRESS,
            physical_address: ADDRESS,
            file_size: size,
            memory_size: size,
            alignment: 65536,
        })
        || load.address.checked_add(load.memory_size).is_none()
    {
        return Err("executable does not have the canonical ELF load segment".into());
    }
    if *stack
        != (Segment {
            kind: 0x6474_e551, // PT_GNU_STACK
            flags: 6,          // Read and write.
            file_offset: 0,
            address: 0,
            physical_address: 0,
            file_size: 0,
            memory_size: 0,
            alignment: 16,
        })
    {
        return Err("executable does not have the canonical ELF stack segment".into());
    }
    Ok(())
}

fn check_entry(stub: &[u8; ENTRY_SIZE], entry: u64, main: u64) -> Result<(), String> {
    if bl_target(word(stub, 0), entry) != Some(main) {
        return Err("ELF entry branch does not call the encoded main function".into());
    }
    if word(stub, 4) != 0xd280_0ba8 // movz x8, #93 (Linux exit)
        || word(stub, 8) != 0xd400_0001 // svc #0
        || word(stub, 12) != 0xd420_0000
    // brk #0
    {
        return Err("ELF exit sequence differs from the ARM64 Linux exit sequence".into());
    }
    Ok(())
}

fn bl_target(instruction: u32, pc: u64) -> Option<u64> {
    if instruction >> 26 != 0b100101 {
        return None;
    }
    let displacement = i64::from(((instruction << 6) as i32) >> 6) * 4;
    pc.checked_add_signed(displacement)
}

fn half(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap())
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn wide(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

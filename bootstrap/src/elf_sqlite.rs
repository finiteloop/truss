// Copyright Bret Taylor

//! Scoped ARM64 Linux image for checked SQLite operations.
//!
//! The dynamic loader owns TPIDR_EL0. Capture argc, argv, and envp in a
//! separate writable page, while the relocation page is sealed by RELRO.

use crate::{
    asm::ObjectCode,
    linux_runtime::Binding,
    linux_sqlite_bundle::{Approval, Profile},
};
use truss::digest::Digest;

const BASE: u64 = 0x40_0000;
const PAGE: usize = 0x1_0000;
const PHYS: usize = 64;
const PHDR: usize = 56;
const PH_COUNT: usize = 8;
const INTERP: usize = PHYS + PH_COUNT * PHDR;
const ENTRY: usize = 576;
const TEXT: usize = ENTRY + 44;
// A forward AArch64 BL has a signed 26-bit word displacement. Keeping the
// entire executable segment below this extent also bounds every entry branch.
const MAX_DYNAMIC_TEXT: usize = 1 << 27;
const TEXT_EXTENT_ERROR: &str = "program exceeds the approved ARM64 dynamic text extent";
const STR_OFFSET: usize = 0x100;
const SYM: usize = PAGE + 0x200;
const HASH: usize = PAGE + 0x240;
const RELA: usize = PAGE + 0x260;
const GOT: usize = PAGE + 0x280;
const PINS: usize = PAGE + 0x2a0;
#[cfg(test)]
const STARTUP: usize = 2 * PAGE;
const BL: u32 = 0x9400_0000;
const INTERPRETER: &[u8] = b"/lib/ld-linux-aarch64.so.1\0";
const SYMBOL: &str = "_sqlite3_libversion_number";
const STRINGS: &[u8] = b"\0sqlite3_libversion_number\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0";
const LIFECYCLE_STRINGS: &[u8] = b"\0sqlite3_open_v2\0sqlite3_prepare_v2\0sqlite3_finalize\0sqlite3_close_v2\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0";
const LIFECYCLE_SYMBOLS: &[&str] = &[
    "_sqlite3_open_v2",
    "_sqlite3_prepare_v2",
    "_sqlite3_finalize",
    "_sqlite3_close_v2",
];
const QUERY_STRINGS: &[u8] = b"\0sqlite3_open_v2\0sqlite3_prepare_v2\0sqlite3_finalize\0sqlite3_close_v2\0sqlite3_step\0sqlite3_bind_parameter_count\0sqlite3_bind_null\0sqlite3_bind_int64\0sqlite3_column_count\0sqlite3_column_type\0sqlite3_column_int64\0sqlite3_bind_text64\0sqlite3_bind_blob64\0sqlite3_column_text\0sqlite3_column_blob\0sqlite3_column_bytes\0sqlite3_open\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0";
const QUERY_SYMBOLS: &[&str] = &[
    "_sqlite3_open_v2",
    "_sqlite3_prepare_v2",
    "_sqlite3_finalize",
    "_sqlite3_close_v2",
    "_sqlite3_step",
    "_sqlite3_bind_parameter_count",
    "_sqlite3_bind_null",
    "_sqlite3_bind_int64",
    "_sqlite3_column_count",
    "_sqlite3_column_type",
    "_sqlite3_column_int64",
    "_sqlite3_bind_text64",
    "_sqlite3_bind_blob64",
    "_sqlite3_column_text",
    "_sqlite3_column_blob",
    "_sqlite3_column_bytes",
    "_sqlite3_open",
];
const SHARED_STRINGS: &[u8] = b"\0sqlite3_open_v2\0sqlite3_prepare_v2\0sqlite3_finalize\0sqlite3_close_v2\0sqlite3_step\0sqlite3_bind_parameter_count\0sqlite3_bind_null\0sqlite3_bind_int64\0sqlite3_column_count\0sqlite3_column_type\0sqlite3_column_int64\0sqlite3_bind_text64\0sqlite3_bind_blob64\0sqlite3_column_text\0sqlite3_column_blob\0sqlite3_column_bytes\0sqlite3_open\0sqlite3_get_autocommit\0$ORIGIN/libsqlite3.so.0\0$ORIGIN\0";
const SHARED_SYMBOLS: &[&str] = &[
    "_sqlite3_open_v2",
    "_sqlite3_prepare_v2",
    "_sqlite3_finalize",
    "_sqlite3_close_v2",
    "_sqlite3_step",
    "_sqlite3_bind_parameter_count",
    "_sqlite3_bind_null",
    "_sqlite3_bind_int64",
    "_sqlite3_column_count",
    "_sqlite3_column_type",
    "_sqlite3_column_int64",
    "_sqlite3_bind_text64",
    "_sqlite3_bind_blob64",
    "_sqlite3_column_text",
    "_sqlite3_column_blob",
    "_sqlite3_column_bytes",
    "_sqlite3_open",
    "_sqlite3_get_autocommit",
];
// Keep the existing map/unmap prefix. Append these audited local adapters
// in the same order as the self-hosted dynamic linker, only when referenced.
const SHARED_WORKER_LOCAL: &[(&str, Binding)] = &[
    ("_read", Binding::ReadFd),
    ("_close", Binding::CloseFd),
    ("_kill", Binding::WorkerTerminate),
    ("_getpid", Binding::WorkerIdentity),
    ("_sigprocmask", Binding::WorkerBlockTermination),
    ("_sigpending", Binding::WorkerTerminationPending),
    ("_waitpid", Binding::WorkerWait),
    ("_truss_linux_process_pause", Binding::WorkerPause),
    ("_pipe", Binding::PipeOpen),
    ("_truss_linux_pipe_write", Binding::PipeWrite),
    ("_fork", Binding::WorkerFork),
    ("_getppid", Binding::WorkerParent),
];

const TAG_COUNT: usize = 14;
const SYMBOL_SIZE: usize = 24;
const RELA_SIZE: usize = 24;
const THUNK_SIZE: usize = 12;
const ARGUMENT_THUNKS_SIZE: usize = 20;

#[derive(Clone, Copy)]
pub(crate) struct Tables<'a> {
    pub(crate) symbols: &'static [&'static str],
    pub(crate) strings: &'static [u8],
    pub(crate) dependency: &'static [u8],
    pub(crate) data: usize,
    pub(crate) sym: usize,
    pub(crate) hash: usize,
    pub(crate) rela: usize,
    pub(crate) got: usize,
    pub(crate) pins: usize,
    pub(crate) code_limit: usize,
    pub(crate) required: u32,
    pub(crate) local: &'a [(&'static str, Binding)],
}

impl Tables<'_> {
    fn for_profile(profile: Profile) -> Self {
        match profile {
            Profile::Version => Self {
                symbols: &[SYMBOL],
                strings: STRINGS,
                dependency: b"$ORIGIN/libsqlite3.so.0\0",
                data: PAGE,
                sym: SYM,
                hash: HASH,
                rela: RELA,
                got: GOT,
                pins: PINS,
                code_limit: 4096,
                required: 1,
                local: &[],
            },
            Profile::Lifecycle => Self {
                symbols: LIFECYCLE_SYMBOLS,
                strings: LIFECYCLE_STRINGS,
                dependency: b"$ORIGIN/libsqlite3.so.0\0",
                data: PAGE,
                sym: SYM,
                hash: PAGE + 0x300,
                rela: PAGE + 0x320,
                got: PAGE + 0x390,
                pins: PAGE + 0x3c0,
                code_limit: PAGE,
                required: 15,
                local: &[],
            },
            Profile::Query | Profile::Tool => Self {
                symbols: QUERY_SYMBOLS,
                strings: QUERY_STRINGS,
                dependency: b"$ORIGIN/libsqlite3.so.0\0",
                data: PAGE,
                sym: PAGE + 0x400,
                hash: PAGE + 0x600,
                rela: PAGE + 0x660,
                got: PAGE + 0x800,
                pins: PAGE + 0x8a0,
                code_limit: PAGE,
                required: if profile == Profile::Tool {
                    1 << 16
                } else {
                    (1 << 17) - 1
                },
                local: if profile == Profile::Tool {
                    &[("_write", Binding::WriteFd)]
                } else {
                    &[]
                },
            },
            Profile::Shared => Self {
                symbols: SHARED_SYMBOLS,
                strings: SHARED_STRINGS,
                dependency: b"$ORIGIN/libsqlite3.so.0\0",
                data: 2 * PAGE,
                sym: 2 * PAGE + 0x400,
                hash: 2 * PAGE + 0x600,
                rela: 2 * PAGE + 0x660,
                got: 2 * PAGE + 0x840,
                pins: 2 * PAGE + 0x900,
                code_limit: 2 * PAGE,
                required: (1 << 18) - 1,
                local: &[("_mmap", Binding::Map), ("_munmap", Binding::Unmap)],
            },
        }
    }

    fn thunk_size(&self) -> usize {
        self.sqlite_thunk_size()
            + 4 * self
                .local
                .iter()
                .map(|(_, binding)| binding.words().len())
                .sum::<usize>()
    }

    fn text_extent(&self, text_len: usize) -> Option<usize> {
        TEXT.checked_add(text_len)?.checked_add(self.thunk_size())
    }

    pub(crate) fn grow_to_fit(mut self, text_len: usize) -> Result<Self, String> {
        let extent = self
            .text_extent(text_len)
            .filter(|extent| *extent <= MAX_DYNAMIC_TEXT)
            .ok_or(TEXT_EXTENT_ERROR)?;
        let data = self.data.max(extent.next_multiple_of(PAGE));
        let growth = data - self.data;
        self.data = data;
        self.sym += growth;
        self.hash += growth;
        self.rela += growth;
        self.got += growth;
        self.pins += growth;
        self.code_limit = data;
        Ok(self)
    }

    fn sqlite_thunk_size(&self) -> usize {
        ARGUMENT_THUNKS_SIZE + self.symbols.len() * THUNK_SIZE
    }

    fn startup(&self) -> usize {
        self.data + PAGE
    }

    fn image_len(&self) -> usize {
        self.startup() + PAGE
    }

    fn strings_at(&self) -> usize {
        self.data + STR_OFFSET
    }

    fn tags(&self) -> [(u64, u64); TAG_COUNT] {
        let needed = 1 + self
            .symbols
            .iter()
            .map(|symbol| symbol.len())
            .sum::<usize>();
        let rpath = needed + self.dependency.len();
        [
            (1, needed as u64), // The library path is anchored to the bundle.
            (15, rpath as u64), // RPATH covers the fixed transitive dependencies.
            (4, BASE + self.hash as u64),
            (5, BASE + self.strings_at() as u64),
            (6, BASE + self.sym as u64),
            (10, self.strings.len() as u64),
            (11, SYMBOL_SIZE as u64),
            (7, BASE + self.rela as u64),
            (8, (self.symbols.len() * RELA_SIZE) as u64),
            (9, RELA_SIZE as u64),
            (21, 0),
            (30, 9),            // DF_ORIGIN | DF_BIND_NOW.
            (0x6fff_fffb, 129), // DF_1_NOW | DF_1_ORIGIN.
            (0, 0),
        ]
    }

    fn thunk_offset(&self, symbol: &str) -> Option<usize> {
        match symbol {
            "__NSGetArgc" => Some(0),
            "__NSGetArgv" => Some(8),
            _ => self
                .symbols
                .iter()
                .position(|&name| name == symbol)
                .map(|index| ARGUMENT_THUNKS_SIZE + index * THUNK_SIZE)
                .or_else(|| {
                    let mut offset = self.sqlite_thunk_size();
                    for (name, binding) in self.local {
                        if *name == symbol {
                            return Some(offset);
                        }
                        offset += 4 * binding.words().len();
                    }
                    None
                }),
        }
    }
}

// Entry preserves libc's thread pointer and reads only the initial stack.
const CAPTURE_STARTUP: [u32; 7] = [
    0xf940_03e9, // ldr x9, [sp] (argc)
    0x9100_23ea, // add x10, sp, #8 (argv)
    0,           // adrp x11, private startup page
    0xa900_2969, // stp x9, x10, [x11]
    0x8b09_0d4c, // add x12, x10, x9, lsl #3
    0x9100_218c, // add x12, x12, #8 (after the argv NULL)
    0xf900_096c, // str x12, [x11, #16] (envp)
];

fn capture_startup(tables: &Tables<'_>) -> [u32; 7] {
    let mut words = CAPTURE_STARTUP;
    words[2] = adrp(11, ENTRY + 8, tables.startup());
    words
}
fn adrp(register: u32, from: usize, to: usize) -> u32 {
    let pages = (to / 4096 - from / 4096) as u32;
    0x9000_0000 | ((pages & 3) << 29) | ((pages >> 2) << 5) | register
}

fn thunks<'a>(end: usize, tables: &'a Tables<'_>) -> impl Iterator<Item = u32> + 'a {
    [
        adrp(0, end, tables.startup()),
        0xd65f_03c0,
        adrp(0, end + 8, tables.startup()),
        0x9100_2000,
        0xd65f_03c0,
    ]
    .into_iter()
    .chain((0..tables.symbols.len()).flat_map(move |index| {
        let cell = tables.got + 8 * index;
        let site = end + ARGUMENT_THUNKS_SIZE + THUNK_SIZE * index;
        [
            adrp(16, site, cell),
            0xf940_0210 | ((cell as u32 % 4096 / 8) << 10),
            0xd61f_0200,
        ]
    }))
    .chain(
        tables
            .local
            .iter()
            .flat_map(|(_, binding)| binding.words().iter().copied()),
    )
}

fn bounds(code: &ObjectCode, tables: &Tables<'_>) -> Result<usize, String> {
    let entry = code.entry_offset as usize;
    if entry >= code.text.len()
        || !entry.is_multiple_of(4)
        || !code.text.len().is_multiple_of(4)
        || tables
            .text_extent(code.text.len())
            .is_none_or(|extent| extent > tables.code_limit)
    {
        return Err(TEXT_EXTENT_ERROR.into());
    }
    let mut last = None;
    let mut seen = 0;
    for call in &code.external_calls {
        let at = call.offset as usize;
        if !at.is_multiple_of(4)
            || at >= code.text.len()
            || last.is_some_and(|before| at <= before)
            || code.text[at..at + 4] != BL.to_le_bytes()
        {
            return Err("invalid scoped Linux ELF relocation site".into());
        }
        match tables.thunk_offset(&call.symbol) {
            Some(offset)
                if (ARGUMENT_THUNKS_SIZE..tables.sqlite_thunk_size()).contains(&offset) =>
            {
                seen |= 1 << ((offset - ARGUMENT_THUNKS_SIZE) / THUNK_SIZE);
            }
            Some(_) => (),
            None => {
                return Err(format!(
                    "unsupported scoped Linux ELF host import {}",
                    call.symbol
                ));
            }
        }
        last = Some(at);
    }
    if seen == 0 || seen & tables.required != tables.required {
        return Err("scoped Linux ELF image is missing required imports".into());
    }
    Ok(TEXT + code.text.len())
}

fn segment_rows(end: usize, tables: &Tables<'_>) -> [[u64; 6]; PH_COUNT] {
    let page = PAGE as u64;
    let data = tables.data as u64;
    let state = tables.startup() as u64;
    [
        [6, 4, 64, BASE + 64, (PHDR * PH_COUNT) as u64, 8],
        [
            3,
            4,
            INTERP as u64,
            BASE + INTERP as u64,
            INTERPRETER.len() as u64,
            1,
        ],
        [1, 5, 0, BASE, (end + tables.thunk_size()) as u64, page],
        [1, 6, data, BASE + data, page, page],
        [1, 6, state, BASE + state, page, page],
        [2, 6, data, BASE + data, (TAG_COUNT * 16) as u64, 8],
        [0x6474_e551, 6, 0, 0, 0, 16],
        [0x6474_e552, 4, data, BASE + data, page, 1],
    ]
}

fn sqlite_tables<'a>(
    code: &ObjectCode,
    profile: Profile,
    local: &'a mut Vec<(&'static str, Binding)>,
) -> Tables<'a> {
    let mut tables = Tables::for_profile(profile);
    if profile == Profile::Shared {
        local.extend_from_slice(tables.local);
        local.extend(
            SHARED_WORKER_LOCAL
                .iter()
                .copied()
                .filter(|(name, _)| code.external_calls.iter().any(|call| call.symbol == *name)),
        );
        tables.local = local;
    }
    tables
}

pub(crate) fn link(
    code: &ObjectCode,
    approval: &Approval,
    source: Digest,
) -> Result<Vec<u8>, String> {
    let mut local = Vec::new();
    let tables = sqlite_tables(code, approval.profile, &mut local);
    link_scoped(
        code,
        [approval.lock, approval.package, approval.sqlite, source],
        &tables,
    )
}

pub(crate) fn link_scoped(
    code: &ObjectCode,
    pins: [Digest; 4],
    tables: &Tables<'_>,
) -> Result<Vec<u8>, String> {
    let end = bounds(code, tables)?;
    let mut image = vec![0; tables.image_len()];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (offset, size, value) in [
        (16, 2, 2),
        (18, 2, 183),
        (20, 4, 1),
        (24, 8, BASE + ENTRY as u64),
        (32, 8, 64),
        (52, 2, 64),
        (54, 2, PHDR as u64),
        (56, 2, PH_COUNT as u64),
    ] {
        put(&mut image, offset, size, value);
    }
    for (index, [kind, flags, offset, address, size, align]) in
        segment_rows(end, &tables).into_iter().enumerate()
    {
        let at = PHYS + PHDR * index;
        put(&mut image, at, 4, kind);
        put(&mut image, at + 4, 4, flags);
        for (index, value) in [offset, address, address, size, size, align]
            .into_iter()
            .enumerate()
        {
            put(&mut image, at + 8 + 8 * index, 8, value);
        }
    }
    image[INTERP..INTERP + INTERPRETER.len()].copy_from_slice(INTERPRETER);
    let exit_entry = [
        BL | (4 + code.entry_offset / 4),
        0xd280_0ba8,
        0xd400_0001,
        0xd420_0000,
    ];
    for (index, word) in capture_startup(&tables)
        .into_iter()
        .chain(exit_entry)
        .enumerate()
    {
        put(&mut image, ENTRY + 4 * index, 4, u64::from(word));
    }
    image[TEXT..end].copy_from_slice(&code.text);
    for call in &code.external_calls {
        let site = TEXT + call.offset as usize;
        let target = end + tables.thunk_offset(&call.symbol).unwrap();
        put(
            &mut image,
            site,
            4,
            u64::from(BL | ((target - site) / 4) as u32),
        );
    }
    for (index, word) in thunks(end, &tables).enumerate() {
        put(&mut image, end + 4 * index, 4, u64::from(word));
    }
    for (index, (tag, value)) in tables.tags().into_iter().enumerate() {
        put(&mut image, tables.data + 16 * index, 8, tag);
        put(&mut image, tables.data + 16 * index + 8, 8, value);
    }
    let strings = tables.strings_at();
    image[strings..strings + tables.strings.len()].copy_from_slice(tables.strings);
    put(&mut image, tables.hash, 4, 1);
    put(
        &mut image,
        tables.hash + 4,
        4,
        (tables.symbols.len() + 1) as u64,
    );
    let mut name = 1;
    for (index, symbol) in tables.symbols.iter().enumerate() {
        let symbol_at = tables.sym + SYMBOL_SIZE * (index + 1);
        put(&mut image, symbol_at, 4, name);
        image[symbol_at + 4] = 0x12; // Undefined global function.
        let relocation = tables.rela + RELA_SIZE * index;
        put(
            &mut image,
            relocation,
            8,
            BASE + (tables.got + 8 * index) as u64,
        );
        put(
            &mut image,
            relocation + 8,
            8,
            ((index as u64 + 1) << 32) | 1025,
        );
        name += symbol.len() as u64;
    }
    for (index, digest) in pins.into_iter().enumerate() {
        let at = tables.pins + 32 * index;
        image[at..at + 32].copy_from_slice(digest.as_bytes());
    }
    Ok(image)
}

fn put(bytes: &mut [u8], start: usize, width: usize, value: u64) {
    bytes[start..start + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

fn read(bytes: &[u8], start: usize, width: usize) -> u64 {
    let mut value = [0; 8];
    value[..width].copy_from_slice(&bytes[start..start + width]);
    u64::from_le_bytes(value)
}

pub(crate) fn verify(
    image: &[u8],
    code: &ObjectCode,
    approval: &Approval,
    source: Digest,
) -> Result<(), String> {
    let mut local = Vec::new();
    let tables = sqlite_tables(code, approval.profile, &mut local);
    verify_scoped(
        image,
        code,
        [approval.lock, approval.package, approval.sqlite, source],
        &tables,
    )
}

pub(crate) fn seal_sqlite_candidate(
    image: &mut [u8],
    code: &ObjectCode,
    approval: &Approval,
    source: Digest,
) -> Result<(), String> {
    let mut local = Vec::new();
    let tables = sqlite_tables(code, approval.profile, &mut local);
    let pins = [approval.lock, approval.package, approval.sqlite, source];
    seal_scoped_candidate(image, code, pins, tables)
}

pub(crate) fn verify_scoped(
    image: &[u8],
    code: &ObjectCode,
    pins: [Digest; 4],
    tables: &Tables<'_>,
) -> Result<(), String> {
    let end = bounds(code, tables)?;
    verify_scoped_header(image, end, code.entry_offset, tables)?;
    let mut calls = code.external_calls.iter().peekable();
    for (index, word) in code.text.chunks_exact(4).enumerate() {
        let site = 4 * index;
        let linked = read(image, TEXT + site, 4) as u32;
        if let Some(call) = calls.next_if(|call| call.offset as usize == site) {
            let target = TEXT + site + 4 * (linked & 0x03ff_ffff) as usize;
            if linked >> 26 != 0b100101
                || target != end + tables.thunk_offset(&call.symbol).unwrap()
            {
                return Err("unexpected scoped Linux ELF call destination".into());
            }
        } else if linked.to_le_bytes() != word {
            return Err("unexpected scoped Linux ELF text instruction".into());
        }
    }
    verify_scoped_tail(image, end, pins, tables)
}

pub(crate) fn seal_scoped_candidate(
    image: &mut [u8],
    checked: &ObjectCode,
    pins: [Digest; 4],
    tables: Tables<'_>,
) -> Result<(), String> {
    bounds(checked, &tables.grow_to_fit(checked.text.len())?)?;
    if image.len() < TEXT {
        return Err("truncated self-hosted ARM64 native candidate".into());
    }

    // C2 lowers the checked program independently. The RX extent locates
    // its code and the fixed tail, whose bindings C0 selects from the source.
    const RX_EXTENT: usize = PHYS + 2 * PHDR + 32;
    let rx_end = usize::try_from(read(image, RX_EXTENT, 8)).map_err(|_| TEXT_EXTENT_ERROR)?;
    let end = rx_end
        .checked_sub(tables.thunk_size())
        .filter(|end| *end > TEXT && end.is_multiple_of(4))
        .ok_or(TEXT_EXTENT_ERROR)?;
    let tables = tables.grow_to_fit(end - TEXT)?;

    let entry_call = read(image, ENTRY + 28, 4) as u32;
    let entry = (entry_call >> 26 == BL >> 26)
        .then_some(entry_call & 0x03ff_ffff)
        .and_then(|displacement| displacement.checked_sub(4))
        .map(|displacement| 4 * displacement)
        .filter(|&entry| (entry as usize) < end - TEXT)
        .ok_or("ARM64 native candidate entry is outside the compiler text")?;
    verify_scoped_header(image, end, entry, &tables)?;
    let zero = Digest::from_bytes([0; 32]);
    verify_scoped_tail(image, end, [zero, pins[1], zero, pins[3]], &tables)?;
    for index in [0, 2] {
        let at = tables.pins + 32 * index;
        image[at..at + 32].copy_from_slice(pins[index].as_bytes());
    }
    verify_scoped_tail(image, end, pins, &tables)
}

fn verify_scoped_header(
    image: &[u8],
    end: usize,
    entry: u32,
    tables: &Tables<'_>,
) -> Result<(), String> {
    if image.len() != tables.image_len()
        || &image[..16] != b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
        || read(image, 16, 8) != 0x0000_0001_00b7_0002
        || read(image, 24, 8) != BASE + ENTRY as u64
        || read(image, 32, 8) != 64
        || read(image, 40, 8) != 0
        || read(image, 48, 4) != 0
        || read(image, 52, 8) != 0x0000_0008_0038_0040
        || read(image, 60, 4) != 0
    {
        return Err("unexpected scoped Linux ELF header".into());
    }
    for (index, [kind, flags, offset, address, size, align]) in
        segment_rows(end, tables).into_iter().enumerate()
    {
        let at = PHYS + PHDR * index;
        if read(image, at, 4) != kind
            || read(image, at + 4, 4) != flags
            || read(image, at + 8, 8) != offset
            || read(image, at + 16, 8) != address
            || read(image, at + 24, 8) != address
            || read(image, at + 32, 8) != size
            || read(image, at + 40, 8) != size
            || read(image, at + 48, 8) != align
        {
            return Err("unexpected scoped Linux ELF segment layout".into());
        }
    }
    if &image[INTERP..INTERP + INTERPRETER.len()] != INTERPRETER {
        return Err("unexpected scoped Linux ELF interpreter".into());
    }
    let exit_entry = [BL | (4 + entry / 4), 0xd280_0ba8, 0xd400_0001, 0xd420_0000];
    if capture_startup(tables)
        .into_iter()
        .chain(exit_entry)
        .enumerate()
        .any(|(index, word)| read(image, ENTRY + 4 * index, 4) != u64::from(word))
    {
        return Err("unexpected scoped Linux ELF startup or exit".into());
    }
    Ok(())
}

fn verify_scoped_tail(
    image: &[u8],
    end: usize,
    pins: [Digest; 4],
    tables: &Tables<'_>,
) -> Result<(), String> {
    if thunks(end, tables)
        .enumerate()
        .any(|(index, word)| read(image, end + 4 * index, 4) != u64::from(word))
    {
        return Err("unexpected scoped Linux ELF thunk".into());
    }
    let strings = tables.strings_at();
    if tables
        .tags()
        .into_iter()
        .enumerate()
        .any(|(index, (tag, value))| {
            read(image, tables.data + 16 * index, 8) != tag
                || read(image, tables.data + 16 * index + 8, 8) != value
        })
        || &image[strings..strings + tables.strings.len()] != tables.strings
    {
        return Err("unexpected scoped Linux ELF dynamic linkage".into());
    }
    let count = tables.symbols.len();
    let hash_end = tables.hash + 8 + 4 * (count + 2);
    if image[tables.sym..tables.sym + SYMBOL_SIZE] != [0; SYMBOL_SIZE]
        || read(image, tables.hash, 4) != 1
        || read(image, tables.hash + 4, 4) != (count + 1) as u64
        || image[tables.hash + 8..hash_end]
            .iter()
            .any(|&byte| byte != 0)
    {
        return Err("unexpected scoped Linux ELF symbol index".into());
    }
    let mut name = 1;
    for (index, symbol) in tables.symbols.iter().enumerate() {
        let symbol_at = tables.sym + SYMBOL_SIZE * (index + 1);
        let relocation = tables.rela + RELA_SIZE * index;
        let cell = tables.got + 8 * index;
        if read(image, symbol_at, 4) != name
            || image[symbol_at + 4] != 0x12
            || image[symbol_at + 5..symbol_at + SYMBOL_SIZE] != [0; SYMBOL_SIZE - 5]
            || read(image, relocation, 8) != BASE + cell as u64
            || read(image, relocation + 8, 8) != ((index as u64 + 1) << 32) | 1025
            || read(image, relocation + 16, 8) != 0
            || read(image, cell, 8) != 0
        {
            return Err("unexpected scoped Linux ELF relocation or symbol shape".into());
        }
        name += symbol.len() as u64;
    }
    for (index, digest) in pins.into_iter().enumerate() {
        let at = tables.pins + 32 * index;
        if &image[at..at + 32] != digest.as_bytes() {
            return Err("unexpected scoped Linux ELF closure or source pin".into());
        }
    }
    for range in [
        INTERP + INTERPRETER.len()..ENTRY,
        end + tables.thunk_size()..tables.data,
        tables.data + TAG_COUNT * 16..strings,
        strings + tables.strings.len()..tables.sym,
        tables.sym + (count + 1) * SYMBOL_SIZE..tables.hash,
        hash_end..tables.rela,
        tables.rela + count * RELA_SIZE..tables.got,
        tables.got + count * 8..tables.pins,
        tables.pins + 128..tables.image_len(),
    ] {
        if image[range].iter().any(|&byte| byte != 0) {
            return Err("unexpected nonzero scoped Linux ELF reserved bytes".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::asm::ExternalCall;
    use truss::digest::sha256;

    #[test]
    fn linux_sqlite_link_verifier_rejects_startup_relocation_and_pin_changes() {
        let code = ObjectCode {
            text: [BL, BL, BL, 0xd65f_03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect(),
            entry_offset: 0,
            external_calls: [(0, SYMBOL), (4, "__NSGetArgc"), (8, "__NSGetArgv")]
                .into_iter()
                .map(|(offset, symbol)| ExternalCall {
                    offset,
                    symbol: symbol.into(),
                })
                .collect(),
        };
        let approval = Approval {
            profile: Profile::Version,
            lock: sha256(b"native"),
            package: sha256(b"package"),
            sqlite: sha256(b"sqlite"),
        };
        let source = sha256(b"source");
        let image = link(&code, &approval, source).unwrap();
        verify(&image, &code, &approval, source).unwrap();
        let mut unsealed = image.clone();
        unsealed[PINS..PINS + 32].fill(0);
        unsealed[PINS + 64..PINS + 96].fill(0);
        let mut sealed = unsealed.clone();
        seal_sqlite_candidate(&mut sealed, &code, &approval, source).unwrap();
        assert_eq!(sealed, image);
        for offset in [ENTRY + 8, TEXT + 16 + 20, RELA + 8, PINS + 32, PINS + 96] {
            let mut changed = unsealed.clone();
            changed[offset] ^= 1;
            assert!(seal_sqlite_candidate(&mut changed, &code, &approval, source).is_err());
            assert_eq!(&changed[PINS..PINS + 32], &[0; 32]);
        }
        for offset in [
            64 + 4 * PHDR + 4, // Startup segment permission.
            ENTRY + 8,         // ADRP to startup state.
            TEXT,              // External BL destination.
            TEXT + 12,         // Ordinary program code.
            TEXT + 16 + 20,    // SQLite thunk.
            PAGE + 24,         // RPATH string offset.
            RELA + 8,          // Relocation type.
            GOT,               // Initial GOT cell.
            PINS,              // Native lock identity.
            PINS + 96,         // Checked program source identity.
            STARTUP,           // Initial argument state.
        ] {
            let mut changed = image.clone();
            changed[offset] ^= 1;
            assert!(
                verify(&changed, &code, &approval, source).is_err(),
                "{offset:#x}"
            );
        }
        let mut bad_object = code;
        bad_object.external_calls[0].symbol = "_sqlite3_open".into();
        assert!(link(&bad_object, &approval, source).is_err());
    }

    #[test]
    fn linux_sqlite_lifecycle_links_exact_imports_across_instruction_pages() {
        let mut words = vec![0xd503_201f_u32; 1024];
        words[..4].fill(BL);
        words[4] = 0xd65f_03c0;
        let code = ObjectCode {
            text: words.into_iter().flat_map(u32::to_le_bytes).collect(),
            entry_offset: 0,
            external_calls: LIFECYCLE_SYMBOLS
                .iter()
                .enumerate()
                .map(|(index, &symbol)| ExternalCall {
                    offset: 4 * index as u32,
                    symbol: symbol.into(),
                })
                .collect(),
        };
        let approval = Approval {
            profile: Profile::Lifecycle,
            lock: sha256(b"native"),
            package: sha256(b"package"),
            sqlite: sha256(b"sqlite"),
        };
        let source = sha256(b"source");
        let image = link(&code, &approval, source).unwrap();
        verify(&image, &code, &approval, source).unwrap();
        let start = TEXT + code.text.len();
        assert_eq!(read(&image, start, 4), 0xf000_00e0); // Startup page from instruction page 1.
        assert_eq!(read(&image, start + 20, 4), 0xf000_0070); // GOT page from instruction page 1.
        for index in 0..4 {
            let call = read(&image, TEXT + 4 * index, 4) as u32;
            assert_eq!(
                TEXT + 4 * index + 4 * (call & 0x03ff_ffff) as usize,
                start + 20 + 12 * index
            );
            assert_eq!(
                read(&image, PAGE + 800 + 24 * index, 8),
                BASE + (PAGE + 912 + 8 * index) as u64
            );
            assert_eq!(
                read(&image, PAGE + 808 + 24 * index, 8),
                ((index as u64 + 1) << 32) | 1025
            );
        }
        for offset in [
            start,
            start + 24 + 24,
            PAGE + 808 + 24,
            PAGE + 912 + 16,
            PAGE + 960,
        ] {
            let mut changed = image.clone();
            changed[offset] ^= 1;
            assert!(
                verify(&changed, &code, &approval, source).is_err(),
                "{offset:#x}"
            );
        }
        let wrong_profile = Approval {
            profile: Profile::Version,
            ..approval
        };
        assert!(verify(&image, &code, &wrong_profile, source).is_err());
        let mut missing = code;
        missing.external_calls.pop();
        assert!(link(&missing, &approval, source).is_err());
    }

    #[test]
    fn linux_sqlite_query_verifies_expanded_scope_and_exact_imports() {
        let code = ObjectCode {
            text: QUERY_SYMBOLS
                .iter()
                .map(|_| BL)
                .chain([0xd65f_03c0])
                .flat_map(u32::to_le_bytes)
                .collect(),
            entry_offset: 0,
            external_calls: QUERY_SYMBOLS
                .iter()
                .enumerate()
                .map(|(index, &symbol)| ExternalCall {
                    offset: 4 * index as u32,
                    symbol: symbol.into(),
                })
                .collect(),
        };
        let approval = Approval {
            profile: Profile::Query,
            lock: sha256(b"native"),
            package: sha256(b"package"),
            sqlite: sha256(b"sqlite"),
        };
        let source = sha256(b"source");
        let image = link(&code, &approval, source).unwrap();
        verify(&image, &code, &approval, source).unwrap();
        assert_eq!(read(&image, PAGE + 16 * 8 + 8, 8), 17 * 24); // DT_RELASZ
        assert_eq!(read(&image, PAGE + 0x604, 4), 18); // DT_HASH chain count.
        let last = PAGE + 0x660 + 16 * 24;
        assert_eq!(read(&image, last, 8), BASE + (PAGE + 0x880) as u64);
        assert_eq!(read(&image, last + 8, 8), (17 << 32) | 1025);
        for offset in [
            PAGE + STR_OFFSET + 325, // Bundle anchor.
            PAGE + 0x400 + 24 * 17,  // The open-file symbol name offset.
            PAGE + 0x604,            // Hash extent.
            last,                    // Final GOT destination.
            PAGE + 0x880,            // Initial GOT cell.
            PAGE + 0x8a0 + 64,       // SQLite backend identity.
        ] {
            let mut changed = image.clone();
            changed[offset] ^= 1;
            assert!(
                verify(&changed, &code, &approval, source).is_err(),
                "{offset:#x}"
            );
        }
        let mut broadened = code;
        broadened.external_calls[16].symbol = "_sqlite3_get_autocommit".into();
        assert!(link(&broadened, &approval, source).is_err());
    }

    #[test]
    fn linux_sqlite_shared_worker_links_reject_rebound_calls_and_changed_thunks() {
        let mut imports = SHARED_SYMBOLS.to_vec();
        imports.extend([
            "_read",
            "_close",
            "_waitpid",
            "_pipe",
            "_truss_linux_pipe_write",
            "_fork",
        ]);
        let mut text = vec![BL; PAGE / 4 + 1];
        text[imports.len()] = 0xd65f_03c0;
        let code = ObjectCode {
            text: text.into_iter().flat_map(u32::to_le_bytes).collect(),
            entry_offset: 0,
            external_calls: imports
                .iter()
                .enumerate()
                .map(|(index, symbol)| ExternalCall {
                    offset: (index * 4) as u32,
                    symbol: symbol.to_string(),
                })
                .collect(),
        };
        let approval = Approval {
            profile: Profile::Shared,
            lock: sha256(b"native"),
            package: sha256(b"package"),
            sqlite: sha256(b"sqlite"),
        };
        let source = sha256(b"source");
        let mut local = Vec::new();
        let tables = sqlite_tables(&code, approval.profile, &mut local);
        let image = link(&code, &approval, source).unwrap();
        verify(&image, &code, &approval, source).unwrap();

        let data = 2 * PAGE;
        assert_eq!(read(&image, PHYS + 3 * PHDR + 8, 8), data as u64);
        assert_eq!(read(&image, data + 8 * 16 + 8, 8), 18 * RELA_SIZE as u64);
        assert_eq!(tables.strings, SHARED_STRINGS);
        assert_eq!(tables.local.len(), 8); // Mappings and six referenced adapters.

        let code_end = TEXT + code.text.len();
        let pipe_site = TEXT + 4 * (SHARED_SYMBOLS.len() + 3);
        let pipe_target = code_end + tables.thunk_offset("_pipe").unwrap();
        assert_eq!(
            read(&image, pipe_site, 4),
            u64::from(BL) + ((pipe_target - pipe_site) / 4) as u64
        );
        let wait_target = code_end + tables.thunk_offset("_waitpid").unwrap();
        let mut rebound = image.clone();
        put(
            &mut rebound,
            pipe_site,
            4,
            u64::from(BL) + ((wait_target - pipe_site) / 4) as u64,
        );
        assert_eq!(
            verify(&rebound, &code, &approval, source).unwrap_err(),
            "unexpected scoped Linux ELF call destination"
        );
        for symbol in ["_fork", "_truss_linux_pipe_write"] {
            let mut changed = image.clone();
            changed[code_end + tables.thunk_offset(symbol).unwrap()] ^= 1;
            assert_eq!(
                verify(&changed, &code, &approval, source).unwrap_err(),
                "unexpected scoped Linux ELF thunk"
            );
        }

        let mut forbidden = code;
        forbidden.external_calls.last_mut().unwrap().symbol = "_socket".into();
        assert_eq!(
            link(&forbidden, &approval, source).unwrap_err(),
            "unsupported scoped Linux ELF host import _socket"
        );
    }

    #[test]
    fn linux_sqlite_shared_and_tool_scope_local_thunks() {
        let code_for = |symbols: &[&str], words: usize| {
            let mut code = vec![0xd503_201f_u32; words];
            code[..symbols.len()].fill(BL);
            code[symbols.len()] = 0xd65f_03c0;
            ObjectCode {
                text: code.into_iter().flat_map(u32::to_le_bytes).collect(),
                entry_offset: 0,
                external_calls: symbols
                    .iter()
                    .enumerate()
                    .map(|(index, &symbol)| ExternalCall {
                        offset: 4 * index as u32,
                        symbol: symbol.into(),
                    })
                    .collect(),
            }
        };
        let approval = Approval {
            profile: Profile::Shared,
            lock: sha256(b"native"),
            package: sha256(b"package"),
            sqlite: sha256(b"sqlite"),
        };
        let source = sha256(b"source");
        let mut imports = SHARED_SYMBOLS.to_vec();
        imports.extend(["_mmap", "_munmap"]);
        let shared = code_for(&imports, PAGE / 4 + 1);
        let image = link(&shared, &approval, source).unwrap();
        verify(&image, &shared, &approval, source).unwrap();
        let data = 2 * PAGE;
        assert_eq!(read(&image, PHYS + 3 * PHDR + 8, 8), data as u64);
        assert_eq!(
            &image[data + 0x100 + 325..data + 0x100 + 348],
            b"sqlite3_get_autocommit\0"
        );
        let mapped = TEXT + shared.text.len() + ARGUMENT_THUNKS_SIZE + 18 * THUNK_SIZE;
        assert_eq!(read(&image, mapped + 4, 4), 0xd280_1bc8); // mmap(222).
        assert_eq!(read(&image, mapped + 24, 4), 0xd280_1ae8); // munmap(215).
        for at in [
            mapped + 4,
            mapped + 24,
            data + 0x660 + 17 * RELA_SIZE,
            ENTRY + 8,
        ] {
            let mut changed = image.clone();
            changed[at] ^= 1;
            assert!(
                verify(&changed, &shared, &approval, source).is_err(),
                "{at:#x}"
            );
        }

        let tool_approval = Approval {
            profile: Profile::Tool,
            ..approval
        };
        let tool = code_for(&["_sqlite3_open", "_write", "__NSGetArgv"], 4);
        let image = link(&tool, &tool_approval, source).unwrap();
        verify(&image, &tool, &tool_approval, source).unwrap();
        let syscall = TEXT + tool.text.len() + ARGUMENT_THUNKS_SIZE + 17 * THUNK_SIZE;
        assert_eq!(read(&image, syscall, 4), 0xd280_0808); // write(64).
        let forbidden = code_for(&["_sqlite3_open", "_unlink"], 3);
        assert!(
            link(&forbidden, &tool_approval, source)
                .unwrap_err()
                .contains("_unlink")
        );
    }
}

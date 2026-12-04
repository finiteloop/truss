// Copyright Bret Taylor

//! Check the exact native text and the relocations performed by the system linker.

use std::collections::BTreeMap;

use truss::digest::Digest;

use crate::{
    asm::{ExternalCall, ObjectCode},
    host::Import,
    macho_exec, native_evidence,
};

const HEADER_SIZE: usize = 32;
const SECTION_SIZE: usize = 80;
const SEGMENT_SIZE: usize = 72;
const NLIST_SIZE: usize = 16;
const ARM64: u32 = 0x0100_000c;
const MACH_O_64: u32 = 0xfeed_facf;
const MH_EXECUTE: u32 = 2;
const LC_SEGMENT_64: u32 = 0x19;
const LC_MAIN: u32 = 0x8000_0028;
const LC_SYMTAB: u32 = 2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
const BRANCH_MASK: u32 = 0xfc00_0000;
const BL: u32 = 0x9400_0000;

/// Exact text of a canonical executable. Whole-program verification uses
/// the import-free constructor. Scoped verification separately tracks calls
/// outside the checked text.
pub struct PureImage<'a> {
    pub text: &'a [u8],
    pub evidence: &'a [u8],
    pub entry: usize,
}

pub fn pure_image(image: &[u8]) -> Result<PureImage<'_>, String> {
    Ok(canonical_image(image, false)?.image)
}

pub struct ScopedImage<'a> {
    pub image: PureImage<'a>,
    pub external_calls: BTreeMap<usize, Import>,
}

pub fn scoped_image(image: &[u8]) -> Result<ScopedImage<'_>, String> {
    canonical_image(image, true)
}

fn canonical_image(image: &[u8], allow_imports: bool) -> Result<ScopedImage<'_>, String> {
    Ok(canonical_parts(image, allow_imports)?.scoped)
}

struct CanonicalParts<'a> {
    scoped: ScopedImage<'a>,
    object: ObjectCode,
    locals: Vec<macho_exec::LocalSymbol>,
}

pub(crate) fn bind_native_lock(image: &[u8], lock: Digest) -> Result<Vec<u8>, String> {
    let parts = canonical_parts(image, true)?;
    if !parts
        .scoped
        .external_calls
        .values()
        .copied()
        .any(native_evidence::managed_import)
    {
        return Err("native candidate has no managed native imports".into());
    }
    let original = parts.scoped.image.evidence;
    if native_evidence::split(original).1.is_some() {
        return Err("native candidate already has an embedded native lock identity".into());
    }
    let mut evidence = original.to_vec();
    native_evidence::append(&mut evidence, lock);
    macho_exec::link_with_symbols(&parts.object, &evidence, &parts.locals)
}

pub(crate) fn native_lock_binding(image: &[u8]) -> Result<Option<Digest>, String> {
    let linked = Image::read(image).ok_or("invalid arm64 Mach-O executable")?;
    Ok(linked
        .proof
        .and_then(|proof| native_evidence::split(proof.bytes).1))
}

fn canonical_parts(image: &[u8], allow_imports: bool) -> Result<CanonicalParts<'_>, String> {
    let linked = Image::read(image).ok_or("invalid arm64 Mach-O executable")?;
    let text = linked.text.ok_or("linked executable lacks __text")?;
    let evidence = linked
        .proof
        .ok_or("linked executable lacks __trussproof")?
        .bytes;
    let entry = linked
        .entry
        .and_then(|entry| entry.checked_sub(text.offset))
        .and_then(|entry| u32::try_from(entry).ok())
        .ok_or("invalid linked entry point")?;

    let mut code = text.bytes.to_vec();
    let mut external_calls = Vec::new();
    let mut external_sites = BTreeMap::new();
    if allow_imports {
        let end = text
            .address
            .checked_add(text.bytes.len() as u64)
            .ok_or("invalid text address")?;
        for (index, word) in code.as_chunks_mut::<4>().0.iter_mut().enumerate() {
            let instruction = u32::from_le_bytes(*word);
            if instruction & BRANCH_MASK != BL {
                continue;
            }
            let offset = index * 4;
            let displacement = i64::from(((instruction << 6) as i32) >> 6) * 4;
            let target = text
                .address
                .checked_add(offset as u64)
                .and_then(|pc| pc.checked_add_signed(displacement))
                .ok_or("linked call address overflows")?;
            if (text.address..end).contains(&target) {
                continue;
            }
            let import = linked
                .stub_import(target)
                .ok_or("linked call outside text does not reach an audited import")?;
            let symbol = import
                .symbol()
                .ok_or("linked call does not have a native import symbol")?;
            external_sites.insert(offset, import);
            external_calls.push(ExternalCall {
                offset: offset as u32,
                symbol: symbol.to_owned(),
            });
            *word = BL.to_le_bytes();
        }
    }
    // Reconstruct the loader's mapping independently from the proposed
    // bytes. This also closes over load commands which could make other
    // instructions run or apply runtime fixups to the checked text.
    let object = ObjectCode {
        text: code,
        entry_offset: entry,
        external_calls,
    };
    let locals = linked
        .local_symbols(text)
        .ok_or("invalid Mach-O local symbols")?;
    let canonical = if locals.is_empty() {
        macho_exec::link(&object, evidence)?
    } else {
        macho_exec::link_with_symbols(&object, evidence, &locals)?
    };
    if canonical != image {
        return Err(if allow_imports {
            "executable does not have the canonical scoped Mach-O layout"
        } else {
            "executable does not have the canonical import-free Mach-O layout"
        }
        .into());
    }
    Ok(CanonicalParts {
        scoped: ScopedImage {
            image: PureImage {
                text: text.bytes,
                evidence,
                entry: entry as usize,
            },
            external_calls: external_sites,
        },
        object,
        locals,
    })
}

pub fn verify(image: &[u8], expected: &ObjectCode, evidence: &[u8]) -> Result<(), String> {
    let linked = Image::read(image).ok_or("invalid arm64 Mach-O executable")?;
    let text = linked.text.ok_or("linked executable lacks __text")?;
    let proof = linked.proof.ok_or("linked executable lacks __trussproof")?;
    if proof.bytes != evidence {
        return Err("linked bootstrap evidence does not match the checked inputs".into());
    }
    let expected_entry = text.offset.checked_add(u64::from(expected.entry_offset));
    if linked.entry != expected_entry || expected.entry_offset as usize >= text.bytes.len() {
        return Err("linked entry point differs from the encoded entry point".into());
    }
    if expected.text.len() != text.bytes.len() || !text.bytes.len().is_multiple_of(4) {
        return Err("linked text size differs from the encoded text".into());
    }

    let mut relocations = BTreeMap::new();
    for call in &expected.external_calls {
        let offset = call.offset as usize;
        let import = Import::from_symbol(&call.symbol).ok_or("unsupported host relocation")?;
        if !offset.is_multiple_of(4)
            || offset >= expected.text.len()
            || relocations.insert(offset, import).is_some()
        {
            return Err("invalid or duplicate external relocation in encoded text".into());
        }
    }
    for (index, (encoded, linked_instruction)) in expected
        .text
        .as_chunks::<4>()
        .0
        .iter()
        .zip(text.bytes.as_chunks::<4>().0)
        .enumerate()
    {
        let offset = index * 4;
        if let Some(&import) = relocations.get(&offset) {
            let instruction = u32::from_le_bytes(*linked_instruction);
            if u32::from_le_bytes(*encoded) != BL || instruction & BRANCH_MASK != BL {
                return Err(format!(
                    "invalid linked call instruction at text offset {offset:#x}"
                ));
            }
            let displacement = i64::from(((instruction << 6) as i32) >> 6) * 4;
            let address = text
                .address
                .checked_add(offset as u64)
                .and_then(|pc| pc.checked_add_signed(displacement));
            if address.and_then(|address| linked.stub_import(address)) != Some(import) {
                let symbol = import.symbol().ok_or("unsupported host relocation")?;
                return Err(format!(
                    "linked call at text offset {offset:#x} does not resolve to {symbol}"
                ));
            }
        } else if encoded != linked_instruction {
            return Err(format!(
                "linked instruction changed at text offset {offset:#x}"
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Section<'a> {
    address: u64,
    offset: u64,
    bytes: &'a [u8],
    flags: u32,
    indirect_base: u32,
    stub_size: u32,
}

#[derive(Default)]
struct Image<'a> {
    image: &'a [u8],
    text: Option<Section<'a>>,
    proof: Option<Section<'a>>,
    stubs: Option<Section<'a>>,
    got: Option<Section<'a>>,
    got_segment: Option<u64>,
    base: Option<u64>,
    fixups: Option<&'a [u8]>,
    entry: Option<u64>,
    symbols: Option<&'a [u8]>,
    dynamic_symbols: Option<&'a [u8]>,
    libraries: Vec<&'a [u8]>,
}

impl<'a> Image<'a> {
    fn read(image: &'a [u8]) -> Option<Self> {
        if read_u32(image, 0)? != MACH_O_64
            || read_u32(image, 4)? != ARM64
            || read_u32(image, 12)? != MH_EXECUTE
        {
            return None;
        }
        let command_count = read_u32(image, 16)?;
        let mut commands = range(image, HEADER_SIZE, read_u32(image, 20)? as usize)?;
        let mut linked = Self {
            image,
            ..Default::default()
        };
        for _ in 0..command_count {
            let size = read_u32(commands, 4)? as usize;
            if size < 8 || !size.is_multiple_of(8) {
                return None;
            }
            let command = commands.get(..size)?;
            commands = commands.get(size..)?;
            match read_u32(command, 0)? {
                LC_SEGMENT_64 => linked.segment(command)?,
                LC_MAIN => set_once(&mut linked.entry, read_u64(command, 8)?)?,
                LC_SYMTAB => set_once(&mut linked.symbols, command)?,
                LC_DYSYMTAB => set_once(&mut linked.dynamic_symbols, command)?,
                LC_DYLD_CHAINED_FIXUPS => set_once(
                    &mut linked.fixups,
                    range(
                        image,
                        read_u32(command, 8)? as usize,
                        read_u32(command, 12)? as usize,
                    )?,
                )?,
                0x0c | 0x8000_0018 | 0x8000_001f | 0x20 | 0x8000_0023 => {
                    let offset = read_u32(command, 8)? as usize;
                    linked.libraries.push(string_at(command, offset)?);
                }
                _ => {}
            }
        }
        commands.is_empty().then_some(linked)
    }

    fn segment(&mut self, segment: &'a [u8]) -> Option<()> {
        let segment_name = name(segment, 8)?;
        let is_text = segment_name == b"__TEXT";
        if !is_text && segment_name != b"__DATA_CONST" {
            return Some(());
        }
        let address = read_u64(segment, 24)?;
        let offset = read_u64(segment, 40)?;
        let size = read_u64(segment, 48)?;
        let protection = read_u32(segment, 60)? & 7;
        if is_text {
            // LC_MAIN is relative to __TEXT's file offset.
            if offset != 0 || protection != 5 {
                return None;
            }
            set_once(&mut self.base, address)?;
        } else {
            if protection & 5 != 1 {
                return None;
            }
            set_once(&mut self.got_segment, address)?;
        }
        let count = read_u32(segment, 64)? as usize;
        let table = range(segment, SEGMENT_SIZE, count.checked_mul(SECTION_SIZE)?)?;
        for header in table.as_chunks::<SECTION_SIZE>().0 {
            let destination = match (is_text, name(header, 0)?) {
                (true, b"__text") => &mut self.text,
                (true, b"__trussproof") => &mut self.proof,
                (true, b"__stubs") => &mut self.stubs,
                (false, b"__got") => &mut self.got,
                _ => continue,
            };
            if name(header, 16)? != segment_name || read_u32(header, 60)? != 0 {
                return None;
            }
            let section_address = read_u64(header, 32)?;
            let section_size = read_u64(header, 40)?;
            let section_offset = u64::from(read_u32(header, 48)?);
            let relative = section_address.checked_sub(address)?;
            if offset.checked_add(relative)? != section_offset
                || relative.checked_add(section_size)? > size
            {
                return None;
            }
            let bytes = range(
                self.image,
                usize::try_from(section_offset).ok()?,
                usize::try_from(section_size).ok()?,
            )?;
            set_once(
                destination,
                Section {
                    address: section_address,
                    offset: section_offset,
                    bytes,
                    flags: read_u32(header, 64)?,
                    indirect_base: read_u32(header, 68)?,
                    stub_size: read_u32(header, 72)?,
                },
            )?;
        }
        Some(())
    }

    fn stub_import(&self, address: u64) -> Option<Import> {
        let stubs = self.stubs?;
        let within = usize::try_from(address.checked_sub(stubs.address)?).ok()?;
        let size = stubs.stub_size as usize;
        if stubs.flags & 0xff != 8
            || size == 0
            || !within.is_multiple_of(size)
            || within.checked_add(size)? > stubs.bytes.len()
        {
            return None;
        }
        if size != 12 {
            return None;
        }
        let got = self.got?;
        let adrp = read_u32(stubs.bytes, within)?;
        let load = read_u32(stubs.bytes, within + 4)?;
        let branch = read_u32(stubs.bytes, within + 8)?;
        if adrp & 0x9f00_001f != 0x9000_0010
            || load & 0xffc0_03ff != 0xf940_0210
            || branch != 0xd61f_0200
        {
            return None;
        }
        let immediate = ((adrp >> 29) & 3) | ((adrp >> 3) & 0x1f_fffc);
        let page_delta = i64::from(((immediate << 11) as i32) >> 11) * 4096;
        let got_offset = u64::from((load >> 10) & 0xfff) * 8;
        let pointer = (address & !4095)
            .checked_add_signed(page_delta)?
            .checked_add(got_offset)?;
        let got_index = usize::try_from(pointer.checked_sub(got.address)?).ok()?;
        if got.flags & 0xff != 6 || !got_index.is_multiple_of(8) || got_index >= got.bytes.len() {
            return None;
        }
        let stub_symbol = self.indirect_symbol(stubs.indirect_base as usize, within / size)?;
        let got_symbol = self.indirect_symbol(got.indirect_base as usize, got_index / 8)?;
        let fixup_symbol = self.chained_symbol(pointer)?;
        if stub_symbol != got_symbol || stub_symbol != fixup_symbol {
            return None;
        }
        let (symbol, path) = stub_symbol;
        let import = Import::from_symbol(std::str::from_utf8(symbol).ok()?)?;
        (import.library().path().as_bytes() == path).then_some(import)
    }

    fn indirect_symbol(&self, base: usize, index: usize) -> Option<(&'a [u8], &'a [u8])> {
        let indirect_index = base.checked_add(index)?;
        let dynamic = self.dynamic_symbols?;
        if indirect_index >= read_u32(dynamic, 60)? as usize {
            return None;
        }
        let indirect_start = read_u32(dynamic, 56)? as usize;
        let symbol_id = read_u32(
            self.image,
            indirect_start.checked_add(indirect_index.checked_mul(4)?)?,
        )? as usize;
        let symbols = self.symbols?;
        if symbol_id >= read_u32(symbols, 12)? as usize {
            return None;
        }
        let symbol_start = read_u32(symbols, 8)? as usize;
        let symbol = range(
            self.image,
            symbol_start.checked_add(symbol_id.checked_mul(NLIST_SIZE)?)?,
            NLIST_SIZE,
        )?;
        if symbol[4] != 1 || symbol[5] != 0 {
            return None;
        }
        let library = usize::from(symbol[7]).checked_sub(1)?;
        let path = *self.libraries.get(library)?;
        let strings = range(
            self.image,
            read_u32(symbols, 16)? as usize,
            read_u32(symbols, 20)? as usize,
        )?;
        Some((string_at(strings, read_u32(symbol, 0)? as usize)?, path))
    }

    // Local names are debug metadata. Reconstruct them to check the exact
    // image layout, and bind approved functions through linked calls instead.
    fn local_symbols(&self, text: Section<'_>) -> Option<Vec<macho_exec::LocalSymbol>> {
        let dynamic = self.dynamic_symbols?;
        if read_u32(dynamic, 8)? != 0 {
            return None;
        }
        let locals = read_u32(dynamic, 12)? as usize;
        let mut output = Vec::new();
        if locals == 0 {
            return Some(output);
        }
        let table = self.symbols?;
        if locals > read_u32(table, 12)? as usize {
            return None;
        }
        let entries = range(
            self.image,
            read_u32(table, 8)? as usize,
            locals.checked_mul(NLIST_SIZE)?,
        )?;
        let strings = range(
            self.image,
            read_u32(table, 16)? as usize,
            read_u32(table, 20)? as usize,
        )?;
        output.try_reserve_exact(locals).ok()?;
        let mut string_offset = 2;
        for entry in entries.as_chunks::<NLIST_SIZE>().0 {
            if entry[4..8] != [0x0e, 1, 0, 0] || read_u32(entry, 0)? as usize != string_offset {
                return None;
            }
            let name = std::str::from_utf8(string_at(strings, string_offset)?).ok()?;
            if !name.starts_with("_truss$") {
                return None;
            }
            string_offset = string_offset.checked_add(name.len())?.checked_add(1)?;
            let offset = read_u64(entry, 8)?.checked_sub(text.address)?;
            output.push(macho_exec::LocalSymbol {
                name: name.to_owned(),
                offset: u32::try_from(offset).ok()?,
            });
        }
        Some(output)
    }

    fn chained_symbol(&self, address: u64) -> Option<(&'a [u8], &'a [u8])> {
        let fixups = self.fixups?;
        if read_u32(fixups, 0)? != 0 || read_u32(fixups, 20)? != 1 || read_u32(fixups, 24)? != 0 {
            return None;
        }
        let starts = fixups.get(read_u32(fixups, 4)? as usize..)?;
        let segment_offset = self.got_segment?.checked_sub(self.base?)?;
        let mut segment = None;
        for entry in range(starts, 4, (read_u32(starts, 0)? as usize).checked_mul(4)?)?
            .as_chunks::<4>()
            .0
        {
            let offset = u32::from_le_bytes(*entry) as usize;
            if offset != 0 && read_u64(starts.get(offset..)?, 8)? == segment_offset {
                set_once(
                    &mut segment,
                    range(starts, offset, read_u32(starts, offset)? as usize)?,
                )?;
            }
        }
        let segment = segment?;
        let page_size = u64::from(read_u16(segment, 4)?);
        if !matches!(page_size, 4096 | 16384) || !matches!(read_u16(segment, 6)?, 2 | 6) {
            return None;
        }
        let offset = address.checked_sub(self.got_segment?)?;
        let page = offset / page_size;
        if page >= u64::from(read_u16(segment, 20)?) {
            return None;
        }
        let start = u64::from(read_u16(segment, 22 + 2 * page as usize)?);
        let page_offset = offset % page_size;
        if start > page_offset {
            return None;
        }
        let got = self.got?;
        let page_address = address.checked_sub(page_offset)?;
        let mut next = start;
        let encoded = loop {
            let offset =
                usize::try_from(page_address.checked_add(next)?.checked_sub(got.address)?).ok()?;
            let encoded = read_u64(got.bytes, offset)?;
            if next == page_offset {
                break encoded;
            }
            let stride = ((encoded >> 51) & 0xfff) * 4;
            next = next.checked_add(stride)?;
            if stride == 0 || next > page_offset {
                return None;
            }
        };
        // Only zero-addend, non-weak binds are generated for host calls.
        if encoded >> 63 != 1 || (encoded >> 24) & 0x7ff_ffff != 0 {
            return None;
        }
        let ordinal = (encoded & 0xff_ffff) as usize;
        if ordinal >= read_u32(fixups, 16)? as usize {
            return None;
        }
        let imports = read_u32(fixups, 8)? as usize;
        let import = read_u32(fixups, imports.checked_add(ordinal.checked_mul(4)?)?)?;
        let library = ((import & 0xff) as usize).checked_sub(1)?;
        if import & 0x100 != 0 {
            return None;
        }
        let path = *self.libraries.get(library)?;
        let strings = read_u32(fixups, 12)? as usize;
        Some((
            string_at(fixups, strings.checked_add((import >> 9) as usize)?)?,
            path,
        ))
    }
}

fn set_once<T>(destination: &mut Option<T>, value: T) -> Option<()> {
    destination.replace(value).is_none().then_some(())
}

fn range(bytes: &[u8], offset: usize, size: usize) -> Option<&[u8]> {
    bytes.get(offset..offset.checked_add(size)?)
}

fn read_u16(bytes: &[u8], offset: usize) -> Option<u16> {
    Some(u16::from_le_bytes(
        range(bytes, offset, 2)?.try_into().ok()?,
    ))
}

fn read_u32(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        range(bytes, offset, 4)?.try_into().ok()?,
    ))
}

fn read_u64(bytes: &[u8], offset: usize) -> Option<u64> {
    Some(u64::from_le_bytes(
        range(bytes, offset, 8)?.try_into().ok()?,
    ))
}

fn name(bytes: &[u8], offset: usize) -> Option<&[u8]> {
    let bytes = range(bytes, offset, 16)?;
    bytes.split(|&byte| byte == 0).next()
}

fn string_at(bytes: &[u8], offset: usize) -> Option<&[u8]> {
    let tail = bytes.get(offset..)?;
    let length = tail.iter().position(|&byte| byte == 0)?;
    tail.get(..length)
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod tests {
    use std::{fs, path::PathBuf, process::Command};

    use super::*;
    use crate::{asm, host::Library, macho_object};

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn rejects_a_consistent_library_rebind_of_the_same_symbol() {
        let expected =
            asm::assemble(".text\n.globl _main\n.p2align 2\n_main:\nbl _SSLCreateContext\nret\n")
                .unwrap();
        let evidence = b"unchanged evidence";
        let original = macho_exec::link(&expected, evidence).unwrap();
        verify(&original, &expected, evidence).unwrap();
        let parsed = Image::read(&original).unwrap();
        let symbols = parsed.symbols.unwrap();
        let first_undefined = read_u32(parsed.dynamic_symbols.unwrap(), 24).unwrap() as usize;
        let ordinal = read_u32(symbols, 8).unwrap() as usize + first_undefined * NLIST_SIZE + 7;
        let fixups = parsed.fixups.unwrap();
        let entry = fixups.as_ptr() as usize - original.as_ptr() as usize
            + read_u32(fixups, 8).unwrap() as usize;

        let mut changed = original.clone();
        assert_eq!((changed[ordinal], changed[entry]), (2, 2));
        changed[ordinal] = 1;
        changed[entry] = 1;
        assert!(
            verify(&changed, &expected, evidence)
                .unwrap_err()
                .contains("does not resolve")
        );
    }

    #[test]
    fn tls_engine_calls_resolve_to_their_own_macho_shim() {
        let object = asm::assemble(
            ".text\n.globl _main\n.p2align 2\n_main:\n\
             bl _truss_tls_engine_open\nbl _truss_tls_engine_call\nbl _truss_tls_engine_close\nret\n",
        )
        .unwrap();
        let evidence = b"checked TLS engine calls";
        let candidate = macho_exec::link(&object, evidence).unwrap();
        let pin = truss::digest::sha256(b"native engine package lock");
        let image = bind_native_lock(&candidate, pin).unwrap();
        assert_eq!(native_lock_binding(&image).unwrap(), Some(pin));
        assert_eq!(
            scoped_image(&image)
                .unwrap()
                .external_calls
                .into_values()
                .collect::<Vec<_>>(),
            [
                Import::TlsEngineOpen,
                Import::TlsEngineCall,
                Import::TlsEngineClose
            ],
        );
        assert_eq!(
            Image::read(&image).unwrap().libraries,
            [
                Library::LibSystem.path().as_bytes(),
                Library::LibTlsEngine.path().as_bytes(),
            ],
        );
    }

    #[test]
    fn uses_dense_library_ordinals_in_exact_framework_images() {
        for (calls, optional) in [
            ("bl _SSLCreateContext\n", vec![Library::Security]),
            (
                "bl _SSLCreateContext\nbl _CFRelease\n",
                vec![Library::CoreFoundation, Library::Security],
            ),
            (
                "bl _SSLCreateContext\nbl _sqlite3_close_v2\nbl _CFRelease\n",
                vec![
                    Library::CoreFoundation,
                    Library::Security,
                    Library::LibSqlite3,
                ],
            ),
        ] {
            let expected = asm::assemble(&format!(
                ".text\n.globl _main\n.p2align 2\n_main:\n{calls}ret\n"
            ))
            .unwrap();
            let evidence = b"checked framework calls";
            let image = macho_exec::link(&expected, evidence).unwrap();
            let libraries = Image::read(&image).unwrap().libraries;
            let paths: Vec<_> = std::iter::once(Library::LibSystem)
                .chain(optional)
                .map(|library| library.path().as_bytes())
                .collect();
            assert_eq!(libraries, paths);
            verify(&image, &expected, evidence).unwrap();
        }
    }

    #[test]
    fn detects_text_changes_and_link_redirection_with_intact_evidence() {
        let root = Scratch(std::env::temp_dir().join(format!("truss-link-{}", std::process::id())));
        fs::create_dir(&root.0).unwrap();
        let assembly = ".text\n.globl _main\n.p2align 2\n_main:\n            stp x29, x30, [sp, #-16]!\n            mov x29, sp\n            bl _getchar\n            bl _putchar\n            mov w0, #0\n            ldp x29, x30, [sp], #16\n            ret\n";
        let expected = asm::assemble(assembly).unwrap();
        let evidence = b"unchanged evidence";
        let object = root.0.join("test.o");
        let executable = root.0.join("test");
        fs::write(&object, macho_object::write(&expected, evidence).unwrap()).unwrap();
        let link = Command::new("/usr/bin/clang")
            .args(["-arch", "arm64"])
            .arg(object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(link.status.success(), "{link:?}");
        let original = fs::read(executable).unwrap();
        verify(&original, &expected, evidence).unwrap();
        let parsed = Image::read(&original).unwrap();
        let text = parsed.text.unwrap();
        let stubs = parsed.stubs.unwrap();
        let got = parsed.got.unwrap();

        let mut changed = original.clone();
        changed[text.offset as usize] ^= 1;
        assert!(
            verify(&changed, &expected, evidence)
                .unwrap_err()
                .contains("instruction changed")
        );

        let mut changed = original.clone();
        let first = text.offset as usize + expected.external_calls[0].offset as usize;
        let second = text.offset as usize + expected.external_calls[1].offset as usize;
        let other_call = read_u32(&original, second).unwrap();
        let shift = i64::from(((other_call << 6) as i32) >> 6) + (second as i64 - first as i64) / 4;
        changed[first..first + 4]
            .copy_from_slice(&(BL | (shift as u32 & !BRANCH_MASK)).to_le_bytes());
        assert!(
            verify(&changed, &expected, evidence)
                .unwrap_err()
                .contains("does not resolve")
        );

        let mut changed = original.clone();
        changed[stubs.offset as usize + 8] ^= 1;
        assert!(
            verify(&changed, &expected, evidence)
                .unwrap_err()
                .contains("does not resolve")
        );

        let mut changed = original.clone();
        changed[got.offset as usize] ^= 1;
        assert!(
            verify(&changed, &expected, evidence)
                .unwrap_err()
                .contains("does not resolve")
        );
    }
}

// Copyright Bret Taylor

//! Scoped dynamic ELF images for AMD64 Linux.

mod profile;
mod scoped;
mod sqlite_adapters;

pub(crate) use scoped::{
    link_profile, link_tls, seal_sqlite_candidate, seal_tls_candidate, verify_profile, verify_tls,
};

use crate::{elf_amd64::patch, linux_elf_dependencies::AMD64};

const BASE: u64 = 0x40_0000;
const PAGE: usize = 0x1_0000;
const PHYSICAL_HEADER: usize = 64;
const PROGRAM_HEADER: usize = 56;
const PROGRAM_HEADERS: usize = 7;
const INTERPRETER: usize = PHYSICAL_HEADER + PROGRAM_HEADER * PROGRAM_HEADERS;
const ENTRY: usize = 512;
const ENTRY_CALL: usize = ENTRY + 5;
const TEXT: usize = ENTRY + 21;
const ENTRY_PROGRAM: [u8; 21] = [
    0x31, 0xed, 0x49, 0x89, 0xe4, // xor ebp, ebp; mov r12, rsp
    0xe8, 0, 0, 0, 0, // Call main from the process-entry stack.
    0x89, 0xc7, 0xb8, 60, 0, 0, 0, // mov edi, eax; mov eax, SYS_exit
    0x0f, 0x05, 0x0f, 0x0b, // syscall; ud2
];
const DYNAMIC_TAGS: [(u64, u64); 14] = [
    (1, 0),             // DT_NEEDED.
    (15, 0),            // DT_RPATH, inherited by indirect dependencies.
    (4, 0),             // DT_HASH.
    (5, 0),             // DT_STRTAB.
    (6, 0),             // DT_SYMTAB.
    (10, 0),            // DT_STRSZ.
    (11, 24),           // DT_SYMENT.
    (7, 0),             // DT_RELA.
    (8, 0),             // DT_RELASZ.
    (9, 24),            // DT_RELAENT.
    (21, 0),            // DT_DEBUG, set by the loader after mapping.
    (30, 9),            // DF_ORIGIN | DF_BIND_NOW.
    (0x6fff_fffb, 129), // DF_1_ORIGIN | DF_1_NOW.
    (0, 0),
];

fn take(cursor: &mut usize, bytes: usize) -> usize {
    let start = *cursor;
    *cursor += bytes;
    start
}

fn put(image: &mut [u8], at: usize, width: usize, value: u64) {
    image[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

// p_type, flags, file offset, file extent, alignment.
fn segments(text_end: usize, data: usize) -> [(u32, u32, usize, usize, usize); PROGRAM_HEADERS] {
    [
        (6, 4, PHYSICAL_HEADER, PROGRAM_HEADER * PROGRAM_HEADERS, 8),
        (3, 4, INTERPRETER, AMD64.interpreter.len(), 1),
        (1, 5, 0, text_end, PAGE),
        (1, 6, data, PAGE, PAGE),
        (2, 6, data, 16 * DYNAMIC_TAGS.len(), 8),
        (0x6474_e551, 6, 0, 0, 16),
        (0x6474_e552, 4, data, PAGE, 1),
    ]
}

fn write_header(image: &mut [u8], text_end: usize, data: usize) {
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, width, value) in [
        (16, 2, 2),
        (18, 2, 62),
        (20, 4, 1),
        (24, 8, BASE + ENTRY as u64),
        (32, 8, PHYSICAL_HEADER as u64),
        (52, 2, PHYSICAL_HEADER as u64),
        (54, 2, PROGRAM_HEADER as u64),
        (56, 2, PROGRAM_HEADERS as u64),
    ] {
        put(image, at, width, value);
    }
    for (index, (kind, flags, offset, bytes, alignment)) in
        segments(text_end, data).into_iter().enumerate()
    {
        let at = PHYSICAL_HEADER + PROGRAM_HEADER * index;
        let address = if kind == 0x6474_e551 {
            0
        } else {
            BASE + offset as u64
        };
        put(image, at, 4, u64::from(kind));
        put(image, at + 4, 4, u64::from(flags));
        for (index, word) in [
            offset as u64,
            address,
            address,
            bytes as u64,
            bytes as u64,
            alignment as u64,
        ]
        .into_iter()
        .enumerate()
        {
            put(image, at + 8 + 8 * index, 8, word);
        }
    }
    image[INTERPRETER..INTERPRETER + AMD64.interpreter.len()].copy_from_slice(AMD64.interpreter);
}

fn read(bytes: &[u8], at: usize, width: usize) -> u64 {
    let mut word = [0; 8];
    word[..width].copy_from_slice(&bytes[at..at + width]);
    u64::from_le_bytes(word)
}

fn reaches(bytes: &[u8], offset: usize, width: usize, desired: usize) -> bool {
    let after = offset + width;
    let displacement = i32::from_le_bytes(bytes[after - 4..after].try_into().unwrap());
    after.checked_add_signed(displacement as isize) == Some(desired)
}

fn check_header(image: &[u8], text_end: usize, data: usize, entry: usize) -> Result<(), String> {
    if image.len() != data + PAGE
        || &image[..16] != b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
        || read(image, 16, 4) != (2 | (62 << 16))
        || read(image, 20, 4) != 1
        || read(image, 24, 8) != BASE + ENTRY as u64
        || read(image, 32, 8) != 64
        || image[40..52].iter().any(|&byte| byte != 0)
        || read(image, 52, 2) != 64
        || read(image, 54, 2) != 56
        || read(image, 56, 8) != 7
    {
        return Err("unexpected amd64 dynamic ELF header".into());
    }
    for (index, (kind, flags, start, bytes, alignment)) in
        segments(text_end, data).into_iter().enumerate()
    {
        let header = &image[64 + 56 * index..64 + 56 * (index + 1)];
        let address = if kind == 0x6474_e551 {
            0
        } else {
            BASE + start as u64
        };
        if read(header, 0, 4) != u64::from(kind)
            || read(header, 4, 4) != u64::from(flags)
            || read(header, 8, 8) != start as u64
            || read(header, 16, 8) != address
            || read(header, 24, 8) != address
            || read(header, 32, 8) != bytes as u64
            || read(header, 40, 8) != bytes as u64
            || read(header, 48, 8) != alignment as u64
        {
            return Err("changed amd64 dynamic ELF program segment".into());
        }
    }
    let interpreter_end = INTERPRETER + AMD64.interpreter.len();
    if &image[INTERPRETER..interpreter_end] != AMD64.interpreter
        || image[interpreter_end..ENTRY].iter().any(|&byte| byte != 0)
        || image[ENTRY..ENTRY_CALL + 1] != ENTRY_PROGRAM[..6]
        || !reaches(image, ENTRY_CALL, 5, TEXT + entry)
        || image[ENTRY_CALL + 5..TEXT] != ENTRY_PROGRAM[10..]
    {
        return Err("changed amd64 dynamic ELF interpreter or process entry".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        elf_amd64::{Call, CallTarget, Object, Syscall},
        host::Import,
        linux_sqlite_bundle::{Approval, Profile, TargetApproval},
        linux_tls_bundle,
        target::Target,
    };
    use truss::digest::{Digest, sha256};

    const STRTAB: usize = PAGE + 0x100;
    const SYMTAB: usize = PAGE + 0x200;
    const HASH: usize = PAGE + 0x240;
    const RELA: usize = PAGE + 0x260;
    const GOT: usize = PAGE + 0x280;
    const PINS: usize = PAGE + 0x2a0;

    fn approved_probe() -> (Object, TargetApproval, Digest) {
        let object = Object {
            text: [0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3].into(),
            entry: 0,
            functions: vec![0],
            calls: vec![
                Call {
                    offset: 0,
                    target: CallTarget::Host(Syscall::ArgumentCount),
                },
                Call {
                    offset: 5,
                    target: CallTarget::SqliteVersion,
                },
            ],
        };
        let approval = TargetApproval {
            target: Target::LinuxAmd64,
            evidence: Approval {
                profile: Profile::Version,
                lock: sha256(b"native"),
                package: sha256(b"package"),
                sqlite: sha256(b"sqlite"),
            },
        };
        (object, approval, sha256(b"source"))
    }

    #[test]
    fn amd64_sqlite_version_link_verifier_rejects_image_changes() {
        let (object, approval, source) = approved_probe();
        let image = link_profile(&object, &approval, source).unwrap();
        verify_profile(&image, &object, &approval, source).unwrap();
        let argc = TEXT + object.text.len();
        let version = argc + Syscall::ArgumentCount.thunk().len();
        for (description, offset) in [
            (
                "executable segment flags",
                PHYSICAL_HEADER + 2 * PROGRAM_HEADER + 4,
            ),
            ("interpreter", INTERPRETER),
            ("entry displacement", ENTRY_CALL + 1),
            ("SQLite call displacement", TEXT + 6),
            ("argc thunk", argc),
            ("RIP-relative GOT displacement", version + 2),
            ("segment padding", version + 6),
            ("binding policy", PAGE + 11 * 16 + 8),
            ("symbol name", STRTAB + 1),
            ("symbol type", SYMTAB + 28),
            ("hash table", HASH + 4),
            ("relocation type", RELA + 8),
            ("relocation addend", RELA + 16),
            ("GOT initial state", GOT),
            ("dependency evidence", PINS),
            ("source evidence", PINS + 3 * 32),
            ("last byte of padding", image.len() - 1),
        ] {
            let mut modified = image.clone();
            modified[offset] ^= 1;
            assert!(
                verify_profile(&modified, &object, &approval, source).is_err(),
                "{description}"
            );
        }
        assert!(verify_profile(&image[..image.len() - 1], &object, &approval, source).is_err());
        assert!(verify_profile(&image, &object, &approval, sha256(b"other source")).is_err());
    }

    #[test]
    fn amd64_candidate_seal_checks_independent_text_extent_and_changes_only_bundle_pins() {
        let (object, approval, source) = approved_probe();
        let (mut produced, _, _) = approved_probe();
        produced.text.push(0x90);
        let published = link_profile(&produced, &approval, source).unwrap();
        let mut candidate = published.clone();
        candidate[PINS..PINS + 32].fill(0);
        candidate[PINS + 64..PINS + 96].fill(0);
        seal_sqlite_candidate(&mut candidate, &object, &approval, source).unwrap();
        assert_eq!(candidate, published);
        verify_profile(&candidate, &produced, &approval, source).unwrap();
        assert!(seal_sqlite_candidate(&mut candidate, &object, &approval, source).is_err());
        assert_eq!(candidate, published);

        let mut candidate = published;
        candidate[PINS..PINS + 32].fill(0);
        candidate[PINS + 64..PINS + 96].fill(0);
        let argc = TEXT + produced.text.len();
        for offset in [
            ENTRY,
            argc,
            RELA + 8,
            PINS + 32,
            PINS + 96,
            candidate.len() - 1,
        ] {
            let mut modified = candidate.clone();
            modified[offset] ^= 1;
            let before = modified.clone();
            assert!(seal_sqlite_candidate(&mut modified, &object, &approval, source).is_err());
            assert_eq!(modified, before);
        }
    }

    #[test]
    fn amd64_sqlite_version_link_requires_approved_target_and_call_graph() {
        let (mut object, mut approval, source) = approved_probe();
        approval.target = Target::LinuxArm64;
        assert!(link_profile(&object, &approval, source).is_err());
        approval.target = Target::LinuxAmd64;
        approval.evidence.profile = Profile::Lifecycle;
        assert!(link_profile(&object, &approval, source).is_err());
        approval.evidence.profile = Profile::Version;
        object.calls[0].target = CallTarget::Host(Syscall::Write);
        assert!(link_profile(&object, &approval, source).is_err());
        object.calls.remove(0);
        object.calls[0].offset = usize::MAX;
        assert!(link_profile(&object, &approval, source).is_err());
        object.calls.clear();
        assert!(link_profile(&object, &approval, source).is_err());
    }

    #[test]
    fn amd64_rustls_engine_links_only_the_scoped_backend() {
        let mut text = [0xe8, 0, 0, 0, 0].repeat(4);
        text.push(0xc3);
        let mut object = Object {
            text,
            entry: 0,
            functions: vec![0],
            calls: vec![
                Call {
                    offset: 0,
                    target: CallTarget::Foreign(Import::TlsEngineCall),
                },
                Call {
                    offset: 5,
                    target: CallTarget::Host(Syscall::OpenProfile),
                },
                Call {
                    offset: 10,
                    target: CallTarget::Host(Syscall::SocketIpv6Only),
                },
                Call {
                    offset: 15,
                    target: CallTarget::Host(Syscall::PollBatch),
                },
            ],
        };
        let approval = linux_tls_bundle::TargetApproval {
            target: Target::LinuxAmd64,
            evidence: linux_tls_bundle::Approval {
                lock: sha256(b"native lock"),
                package: sha256(b"package lock"),
                engine: sha256(b"engine"),
            },
        };
        let source = sha256(b"source");
        let image = link_tls(&object, &approval, source).unwrap();
        verify_tls(&image, &object, &approval, source).unwrap();
        let dependency = b"$ORIGIN/libtruss_tls_engine.so.1\0";
        assert!(
            image
                .windows(dependency.len())
                .any(|bytes| bytes == dependency)
        );
        object.calls[3].target = CallTarget::Host(Syscall::FileSync);
        assert!(link_tls(&object, &approval, source).is_err());
        object.calls[3].target = CallTarget::Foreign(Import::SqliteClose);
        assert!(link_tls(&object, &approval, source).is_err());
    }

    #[test]
    fn amd64_tls_link_checks_extended_text_and_scoped_relocations() {
        let mut text = vec![0x90; 2 * PAGE + 23];
        text[..5].copy_from_slice(&[0xe8, 0, 0, 0, 0]);
        text[5] = 0xc3;
        let mut object = Object {
            text,
            entry: 0,
            functions: vec![0],
            calls: vec![Call {
                offset: 0,
                target: CallTarget::Foreign(Import::TlsEngineCall),
            }],
        };
        let approval = linux_tls_bundle::TargetApproval {
            target: Target::LinuxAmd64,
            evidence: linux_tls_bundle::Approval {
                lock: sha256(b"native lock"),
                package: sha256(b"package lock"),
                engine: sha256(b"shim"),
            },
        };
        let source = sha256(b"source");
        let image = link_tls(&object, &approval, source).unwrap();
        verify_tls(&image, &object, &approval, source).unwrap();
        let tables = 3 * PAGE;
        assert_eq!(image.len(), tables + PAGE);
        assert_eq!(read(&image, 64 + 3 * 56 + 8, 8), tables as u64);
        assert_eq!(read(&image, 64 + 3 * 56 + 32, 8), PAGE as u64);
        let call_thunk = TEXT + object.text.len() + 6;
        assert!(reaches(&image, TEXT, 5, call_thunk));
        for offset in [call_thunk + 2, tables + 0x660 + 24 + 8, tables + 0x900 + 64] {
            let mut changed = image.clone();
            changed[offset] ^= 1;
            assert!(verify_tls(&changed, &object, &approval, source).is_err());
        }
        object.calls[0].target = CallTarget::Foreign(Import::SqliteClose);
        assert!(link_tls(&object, &approval, source).is_err());
        object.calls[0].target = CallTarget::Host(Syscall::RootedUnlink);
        assert!(link_tls(&object, &approval, source).is_err());
    }
}

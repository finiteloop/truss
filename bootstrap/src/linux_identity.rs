// Copyright Bret Taylor

//! Copy a fixed identity from the final 16 bytes of this linked image.

pub(super) const WORDS: &[u32] = &[
    0xf100_403f, // cmp x1, #16
    0x5400_0103, // b.lo invalid
    0x1000_0129, // adr x9, digest
    0xa940_2d2a, // ldp x10, x11, [x9]
    0xaa0b_0149, // orr x9, x10, x11
    0xb400_0089, // cbz x9, invalid
    0xa900_2c0a, // stp x10, x11, [x0]
    0xd280_0020, // mov x0, #1
    0xd65f_03c0, // ret
    0xd280_0000, // invalid: mov x0, #0
    0xd65f_03c0, // ret
    0,
    0,
    0,
    0, // digest: reserved for the linker
];

// Copyright Bret Taylor

//! Initial Linux environment lookup under the static argv startup premise.

// Recover envp after the argc argv entries and their null terminator.
// The search admits at most 4096 entries and key spans of 1 to 255 bytes.
pub(super) const FIND: &[u32] = &[
    0xd53bd049, 0xa9400923, 0xd37df063, 0x8b030042, 0x91002042, 0xb4000381, 0xf103fc3f, 0x54000348,
    0xb4000322, 0xd2820003, 0xf9400044, 0xb40002c4, 0xd2800005, 0xeb0100bf, 0x54000102, 0x38656886,
    0x34000186, 0x38656807, 0x6b0700df, 0x54000121, 0x910004a5, 0xb4ffff1f, 0x38656886, 0x7100f4df,
    0x54000081, 0x8b050080, 0x91000400, 0xb40000ff, 0x91002042, 0xf1000463, 0x54fffd81, 0xd2800020,
    0xb400005f, 0xd2800000, 0xd65f03c0,
];

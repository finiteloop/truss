// Copyright Bret Taylor

//! Checked single-threaded Linux ARM64 process launch and exact-child wait.

// Input registers x0..x3 carry two byte spans. Private scratch contains
// two pipe descriptors, the child PID, wait status, read result, an error
// byte, and a 256-slot native argv. The child uses inherited envp from the
// kernel startup record. Its close-on-exec pipe reports a returning execve.
pub(super) const RUN: &[u32] = &[
    // run:
    0xf100_083f, // cmp x1, #2
    0x5400_0b43, // b.lo failed
    0xf140_043f, // cmp x1, #4096
    0x5400_0b08, // b.hi failed
    0x3940_0009, // ldrb w9, [x0]
    0x3400_0ac9, // cbz w9, failed
    0xd100_0429, // sub x9, x1, #1
    0x3869_6809, // ldrb w9, [x0, x9]
    0x3500_0a69, // cbnz w9, failed
    0xf140_407f, // cmp x3, #65536
    0x5400_0a28, // b.hi failed
    0xd120_83ff, // sub sp, sp, #2080
    0x9100_83ec, // add x12, sp, #32
    0xf900_0180, // str x0, [x12]
    0xd280_0029, // mov x9, #1
    0xd280_000a, // mov x10, #0
    0xb400_01a3, // cbz x3, arguments_done
    // next_argument:
    0xf103_fd3f, // cmp x9, #255
    0x5400_08c2, // b.hs restore_failure
    0x8b0a_004b, // add x11, x2, x10
    0xf829_798b, // str x11, [x12, x9, lsl #3]
    0x9100_0529, // add x9, x9, #1
    // scan_argument:
    0x386a_684d, // ldrb w13, [x2, x10]
    0x9100_054a, // add x10, x10, #1
    0xeb03_015f, // cmp x10, x3
    0x3400_006d, // cbz w13, argument_end
    0x54ff_ff83, // b.lo scan_argument
    0x1400_003d, // b restore_failure
    // argument_end:
    0x54ff_fea3, // b.lo next_argument
    // arguments_done:
    0xf829_799f, // str xzr, [x12, x9, lsl #3]
    0x9100_03e0, // mov x0, sp
    0x52a0_0101, // mov w1, #0x80000
    0xd280_0768, // mov x8, #59
    0xd400_0001, // svc #0
    0xb500_06c0, // cbnz x0, restore_failure
    0xd280_0220, // mov x0, #17
    0xd280_0001, // mov x1, #0
    0xd280_0002, // mov x2, #0
    0xd280_0003, // mov x3, #0
    0xd280_0004, // mov x4, #0
    0xd280_1b88, // mov x8, #220
    0xd400_0001, // svc #0
    0xf100_001f, // cmp x0, #0
    0x5400_04eb, // b.lt clone_failed
    0x5400_0620, // b.eq child
    0xb900_0be0, // str w0, [sp, #8]
    0xb940_07e0, // ldr w0, [sp, #4]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    // read_failure_pipe:
    0xb940_03e0, // ldr w0, [sp]
    0x9100_63e1, // add x1, sp, #24
    0xd280_0022, // mov x2, #1
    0xd280_07e8, // mov x8, #63
    0xd400_0001, // svc #0
    0xb100_101f, // cmn x0, #4
    0x54ff_ff40, // b.eq read_failure_pipe
    0xf900_0be0, // str x0, [sp, #16]
    0xb940_03e0, // ldr w0, [sp]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    // wait:
    0xb940_0be0, // ldr w0, [sp, #8]
    0x9100_33e1, // add x1, sp, #12
    0xd280_0002, // mov x2, #0
    0xd280_0003, // mov x3, #0
    0xd280_2088, // mov x8, #260
    0xd400_0001, // svc #0
    0xb100_101f, // cmn x0, #4
    0x54ff_ff20, // b.eq wait
    0xb940_0be9, // ldr w9, [sp, #8]
    0xeb09_001f, // cmp x0, x9
    0x5400_0241, // b.ne restore_failure
    0xb940_0fe0, // ldr w0, [sp, #12]
    0x1200_1809, // and w9, w0, #0x7f
    0x7101_fd3f, // cmp w9, #127
    0x54ff_fe40, // b.eq wait
    0xf940_0bea, // ldr x10, [sp, #16]
    0xb500_018a, // cbnz x10, restore_failure
    0x3500_0069, // cbnz w9, signaled
    0x5308_3c00, // ubfx w0, w0, #8, #8
    0x1400_000a, // b restore
    // signaled:
    0x1102_0120, // add w0, w9, #128
    0x1400_0008, // b restore
    // clone_failed:
    0xb940_07e0, // ldr w0, [sp, #4]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    0xb940_03e0, // ldr w0, [sp]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    // restore_failure:
    0x5280_2000, // mov w0, #256
    // restore:
    0x9120_83ff, // add sp, sp, #2080
    0xd65f_03c0, // ret
    // failed:
    0x5280_2000, // mov w0, #256
    0xd65f_03c0, // ret
    // child:
    0xb940_03e0, // ldr w0, [sp]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    0xf940_13e0, // ldr x0, [sp, #32]
    0x9100_83e1, // add x1, sp, #32
    0xd53b_d049, // mrs x9, tpidr_el0
    0xa940_2929, // ldp x9, x10, [x9]
    0x8b09_0d42, // add x2, x10, x9, lsl #3
    0x9100_2042, // add x2, x2, #8
    0xd280_1ba8, // mov x8, #221
    0xd400_0001, // svc #0
    0x3900_63ff, // strb wzr, [sp, #24]
    // write_failure_pipe:
    0xb940_07e0, // ldr w0, [sp, #4]
    0x9100_63e1, // add x1, sp, #24
    0xd280_0022, // mov x2, #1
    0xd280_0808, // mov x8, #64
    0xd400_0001, // svc #0
    0xb100_101f, // cmn x0, #4
    0x54ff_ff40, // b.eq write_failure_pipe
    0xd280_0fe0, // mov x0, #127
    0xd280_0ba8, // mov x8, #93
    0xd400_0001, // svc #0
    0xd420_0000, // brk #0
];

// Environment pointers are built in 1024 private stack bytes above the
// existing process frame. Nothing in the old inherited thunk is changed.
const REPLACE_ENTRY: [u32; 24] = [
    0xf14040bf, 0x540002a8, 0xd11003ff, 0x910003ec, 0xd2800009, 0xd280000a, 0xb40001a5, 0xf101e13f,
    0x540001a2, 0x8b0a008b, 0xf829798b, 0x91000529, 0x386a688d, 0x9100054a, 0xeb05015f, 0x3400006d,
    0x54ffff83, 0xb400009f, 0x54fffea3, 0xf829799f, 0xb400009f, 0x911003ff, 0x52802000, 0xd65f03c0,
];
pub(super) const REPLACE: [u32; REPLACE_ENTRY.len() + RUN.len()] = explicit_environment();

const fn explicit_environment() -> [u32; REPLACE_ENTRY.len() + RUN.len()] {
    let mut image = [0; REPLACE_ENTRY.len() + RUN.len()];
    let mut index = 0;
    while index < REPLACE_ENTRY.len() {
        image[index] = REPLACE_ENTRY[index];
        index += 1;
    }
    let process = index;
    while index < image.len() {
        image[index] = RUN[index - process];
        index += 1;
    }
    assert!(RUN[17] == 0xf103_fd3f && RUN[89] == 0x9120_83ff && RUN[91] == 0x5280_2000);
    assert!(RUN[98] == 0xd53b_d049 && RUN[101] == 0x9100_2042);
    image[process + 17] = 0xf101_e53f; // cmp x9, #121
    image[process + 89] = 0x9130_83ff; // add sp, sp, #3104
    image[process + 91] = 0x1400_0000 + (1 << 26) + 21 - process as u32 - 91; // b entry cleanup
    image[process + 98] = 0x9120_83e2; // add x2, sp, #2080
    image[process + 99] = 0xd503_201f;
    image[process + 100] = 0xd503_201f;
    image[process + 101] = 0xd503_201f;
    image
}

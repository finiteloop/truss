// Copyright Bret Taylor

//! Darwin ARM64 projections for the SQLite statement lifecycle.

use super::Import;

pub(crate) fn emit_sqlite_projection(code: &mut String, import: Import) -> bool {
    match import {
        Import::SqliteOpenMemory => {
            // The filename and both out-parameters in this module live only
            // on the adapter's stack. Read-write and create select SQLite's
            // in-memory database without passing a caller filesystem path.
            code.push_str(concat!(
                "    sub sp, sp, #32\n",
                "    movz x9, #27962\n",          // :m
                "    movk x9, #28005, lsl #16\n", // em
                "    movk x9, #29295, lsl #32\n", // or
                "    movk x9, #14969, lsl #48\n", // y:
                "    str x9, [sp]\n",
                "    str xzr, [sp, #8]\n",
                "    str xzr, [sp, #16]\n",
                "    add x0, sp, #0\n",
                "    add x1, sp, #16\n",
                "    movz w2, #6\n",
                "    movz x3, #0\n",
                "    bl _sqlite3_open_v2\n",
            ));
            open_result(code);
        }
        Import::SqliteOpenFile => {
            code.push_str(concat!(
                "    cmp x1, #2\n",
                "    b.lo 3f\n",
                "    sub x9, x1, #1\n",
                "    ldrb w9, [x0, x9]\n",
                "    cbnz w9, 3f\n",
                "    sub sp, sp, #32\n",
                "    str xzr, [sp, #16]\n",
                "    add x1, sp, #16\n",
                "    bl _sqlite3_open\n",
            ));
            open_result(code);
            code.push_str("    cbz xzr, 4f\n3:\n    movz x0, #0\n4:\n");
        }
        Import::SqlitePrepareOne => {
            // SQLite accepts an explicit byte count in a signed C int.
            // Require one actual statement consuming the entire byte view.
            code.push_str(concat!(
                "    cbz x2, 3f\n",
                "    lsr x9, x2, #31\n",
                "    cbnz x9, 3f\n",
                "    add x9, x1, x2\n",
                "    sub sp, sp, #32\n",
                "    str xzr, [sp]\n",
                "    str xzr, [sp, #8]\n",
                "    str x9, [sp, #16]\n",
                "    add x3, sp, #0\n",
                "    add x4, sp, #8\n",
                "    bl _sqlite3_prepare_v2\n",
                "    mov w9, w0\n",
                "    ldr x0, [sp]\n",
                "    cbz x0, 2f\n",
                "    cbnz w9, 1f\n",
                "    ldr x9, [sp, #8]\n",
                "    ldr x10, [sp, #16]\n",
                "    cmp x9, x10\n",
                "    b.eq 2f\n",
                "1:\n",
                "    bl _sqlite3_finalize\n",
                "    movz x0, #0\n",
                "2:\n",
                "    add sp, sp, #32\n",
                "    cbz xzr, 4f\n",
                "3:\n",
                "    movz x0, #0\n",
                "4:\n",
            ));
        }
        Import::SqliteBindText | Import::SqliteBindBlob => {
            // SQLite treats a null data pointer as SQL NULL. Use a nonnull
            // scratch address for empty values, and always copy before return.
            code.push_str(concat!(
                "    sub sp, sp, #16\n",
                "    cbnz x3, 1f\n",
                "    str xzr, [sp]\n",
                "    add x2, sp, #0\n",
                "1:\n",
                "    movz x4, #65535\n",
                "    movk x4, #65535, lsl #16\n",
                "    movk x4, #65535, lsl #32\n",
                "    movk x4, #65535, lsl #48\n",
            ));
            if import == Import::SqliteBindText {
                code.push_str("    movz w5, #1\n    bl _sqlite3_bind_text64\n");
            } else {
                code.push_str("    bl _sqlite3_bind_blob64\n");
            }
            code.push_str("    add sp, sp, #16\n");
        }
        Import::SqliteColumnLength | Import::SqliteColumnByte => {
            column_payload(code, import == Import::SqliteColumnByte);
        }
        _ => return false,
    }
    true
}

fn open_result(code: &mut String) {
    code.push_str(concat!(
        "    mov w9, w0\n",
        "    ldr x0, [sp, #16]\n",
        "    cbz w9, 2f\n",
        "    cbz x0, 1f\n",
        "    bl _sqlite3_close_v2\n",
        "1:\n",
        "    movz x0, #0\n",
        "2:\n",
        "    add sp, sp, #32\n",
    ));
}

fn column_payload(code: &mut String, wants_byte: bool) {
    // Select the existing value's representation before its byte count, as
    // SQLite permits conversions to invalidate a previously borrowed pointer.
    code.push_str(concat!(
        "    sub sp, sp, #32\n",
        "    str x0, [sp]\n",
        "    str x1, [sp, #8]\n",
    ));
    if wants_byte {
        code.push_str("    str x3, [sp, #16]\n");
    }
    code.push_str(concat!(
        "    cbz x2, 1f\n",
        "    bl _sqlite3_column_text\n",
        "    cbz xzr, 2f\n",
        "1:\n",
        "    bl _sqlite3_column_blob\n",
        "2:\n",
    ));
    if wants_byte {
        code.push_str("    str x0, [sp, #24]\n");
    }
    code.push_str(concat!(
        "    ldr x0, [sp]\n",
        "    ldr x1, [sp, #8]\n",
        "    bl _sqlite3_column_bytes\n",
        "    mov w0, w0\n",
    ));
    if wants_byte {
        code.push_str(concat!(
            "    ldr x9, [sp, #16]\n",
            "    cmp x9, x0\n",
            "    b.hs 3f\n",
            "    ldr x10, [sp, #24]\n",
            "    cbz x10, 3f\n",
            "    ldrb w0, [x10, x9]\n",
            "    cbz xzr, 4f\n",
            "3:\n",
            "    movz w0, #256\n",
            "4:\n",
        ));
    }
    code.push_str("    add sp, sp, #32\n");
}

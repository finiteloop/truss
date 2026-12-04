"""Recover the fixed fixture object after the C0 linked audit."""

import hashlib
import struct
import sys
from pathlib import Path


PAGE = 65536
ENTRY = 512
TEXT = 533
TAIL = 5 + 41 + 6
ARGUMENTS = (1 << 22) | (1 << 23)

image, probe, bundle, output = map(Path, sys.argv[1:])
original = image.read_bytes()
pins_at = PAGE + 672


def digest(path):
    return hashlib.sha256(path.read_bytes()).digest()


checked_pins = b"".join(
    digest(path)
    for path in (
        bundle / "package.linux-native.lock",
        probe / "package.lock",
        bundle / "libsqlite3.so.0",
    )
)
assert len(original) == 2 * PAGE
assert original[:7] == b"\x7fELF\x02\x01\x01"
assert struct.unpack_from("<H", original, 56) == (7,)
assert struct.unpack_from("<Q", original, 24) == (0x400000 + ENTRY,)
assert original[pins_at : pins_at + 96] == checked_pins
pins = original[pins_at : pins_at + 128]


def destination(data, call):
    assert data[call] == 0xE8
    return call + 5 + struct.unpack_from("<i", data, call + 1)[0]


# The audited fixture has main plus three imported wrappers. Each wrapper
# calls one thunk, and main calls each wrapper once. Scan this fixed source
# only and require the exact shape. Linked re-verification checks every byte.
main = destination(original, ENTRY + 5) - TEXT
text_end = struct.unpack_from("<Q", original, 64 + 2 * 56 + 32)[0]
assert TEXT + TAIL < text_end <= PAGE
thunks_at = text_end - TAIL
code = bytearray(original[TEXT:thunks_at])
prologue = bytes.fromhex("55 48 89 e5")
functions = tuple(offset for offset in range(len(code) - 3) if code[offset:offset + 4] == prologue)
assert len(functions) == 4 and functions[0] == 0 and functions[-1] == main
entries = (*functions, len(code), len(code) + 5, len(code) + 46)
calls = tuple(
    (offset, destination(code, offset))
    for offset in range(len(code) - 4)
    if code[offset] == 0xE8 and destination(code, offset) in entries
)
assert sorted(target for _, target in calls) == [entry for entry in entries if entry != main]
for offset, _ in calls:
    code[offset + 1 : offset + 5] = bytes(4)


def packet(name, body, entries, calls, used=0, main=0, identities=pins):
    with (output / name).open("wb") as handle:
        handle.write(struct.pack("<5Q", len(body), main, len(entries), len(calls), used))
        handle.write(identities)
        handle.write(body)
        for entry in entries:
            handle.write(struct.pack("<Q", entry))
        for site, target in calls:
            handle.write(struct.pack("<2Q", site, target))


packet("reference", code, entries, calls, ARGUMENTS, main)

# Tiny additional object without argv calls. It exits 42 for SQLite 3.40.1.
smoke = (
    bytes.fromhex("48 83 ec 08 e8 00 00 00 00 3d")
    + struct.pack("<I", 3040001)
    + bytes.fromhex("75 0a b8 2a 00 00 00 48 83 c4 08 c3 b8 01 00 00 00 48 83 c4 08 c3")
)
smoke_pins = checked_pins + hashlib.sha256(smoke).digest()
smoke_entries = (0, len(smoke))
smoke_calls = ((4, len(smoke)),)
packet("smoke", smoke, smoke_entries, smoke_calls, identities=smoke_pins)
packet("missing-version", smoke, smoke_entries, ((4, 0),))
packet("unauthorized", smoke, smoke_entries, smoke_calls, 1 << 2)
packet("undeclared-main", smoke, smoke_entries, smoke_calls, main=1)
packet("interior-thunk", smoke, (*smoke_entries, len(smoke) + 1), ((4, len(smoke) + 1),))
packet("overlap", smoke, smoke_entries, smoke_calls * 2)
packet("patched", smoke[:5] + b"\x01" + smoke[6:], smoke_entries, smoke_calls)

for name, size in (("limit", PAGE - TEXT - 6), ("over-limit", PAGE - TEXT - 5)):
    padded = smoke + b"\x90" * (size - len(smoke))
    packet(name, padded, (0, size), ((4, size),))

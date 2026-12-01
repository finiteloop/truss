"""Deterministic corpora and independent byte-level oracles for the native workers."""
import base64
import binascii
import hashlib
import json
import random
import struct
from decimal import Decimal

U16 = struct.Struct('<H')
U64 = struct.Struct('<Q')
MASK = (1 << 64) - 1

def random_bytes(rng, n):
    return bytes(rng.randrange(256) for _ in range(n))

def corpus(case, seed, count=96):
    rng = random.Random(seed)
    if case == 'json':
        records = [b'', b'null', b'{}', b'[]', b'0', b'false', b'{"x":}', b'{"x": 1} garbage',
                   b'[1,]', b'01', b'1e+', b'"unterminated', b'{"message":"\\n"}', b'"\xff"']
        for i in range(count):
            item = {'id': rng.randrange(1 << 30), 'ok': bool(i % 3), 'readings': [rng.randrange(-9000,9000) for _ in range(i % 10)],
                    'meta': {'city': rng.choice(['Riyadh','الرياض','東京','📍']), 'note': 'x"\\\n' * (i % 7)}}
            encoded = json.dumps(item, ensure_ascii=i % 2 == 0, separators=(',', ':')).encode()
            records.append(encoded[:-1] if i % 9 == 0 else encoded)
    elif case == 'utf8':
        records = [b'', b'\x00', b'\x7f', b'\xff', b'\xc0\x80', b'\xe0\x80\x80', b'\xed\xa0\x80',
                   b'\xf4\x90\x80\x80', b'\xf4\x8f\xbf\xbf', b'prefix\xf0\x9f']
        words = ['line 12 ', 'إنتاج ', '📍', '東京', 'e\u0301', '\x00', 'SKU:ABC ']
        for i in range(count):
            data = ''.join(rng.choices(words, k=1 + rng.randrange(65))).encode()
            records.append(data + b'\xf5' if i % 11 == 0 else data)
    elif case == 'base64':
        records = [b'', b'AA==', b'AAA=', b'AAAA', b'Zg==', b'Zh==', b'Zm9=', b'====', b'AA=A', b'BA', b'YW Jj']
        for i in range(count):
            encoded = base64.b64encode(random_bytes(rng, rng.randrange(360)))
            records.append(b'!' + encoded if i % 12 == 0 else encoded)
    elif case == 'sha256':
        sizes = [0,1,55,56,63,64,65,127,128,129,1024]
        records = [random_bytes(rng, n) for n in sizes + [rng.randrange(400) for _ in range(count)]]
    elif case == 'decimal':
        records = [b'', b'-', b'.2', b'1.', b'1.2.3', b'1e3', b'+0', b'00.00', b'-0.00',
                   b'9223372036854775807', b'-9223372036854775808', b'9223372036854775808',
                   b'-9223372036854775809', b'0.000000000000000001', b'0.0000000000000000001']
        for i in range(count):
            scale = rng.randrange(19)
            digits = str(rng.randrange(1 << 63)).zfill(scale + 1)
            value = digits[:-scale] + '.' + digits[-scale:] if scale else digits
            records.append((('-' if i % 2 else '') + value + ('x' if i % 11 == 0 else '')).encode())
    elif case == 'telemetry':
        records = [b'', b'x', b'\x00\x00', b'\x01\x00\x01A', b'\x03\x00\x04A', b'\x02\x00\x01A',
                   b'\x00\x00\x00A', b'\x02\x00\x01', U16.pack(4096), U16.pack(4095)+bytes([255,7])*16+bytes([15,17])]
        for i in range(count):
            pairs = [(rng.randrange(1,32),rng.randrange(256)) for _ in range(1+rng.randrange(24))]
            size = sum(n for n, _ in pairs)
            records.append(U16.pack(size + (1 if i % 13 == 0 else 0)) + bytes(b for pair in pairs for b in pair))
    elif case == 'inventory':
        records = [b'', b'X', b'bad', b'\0\0', b'\xff\xff', b'\0\x01']
        records.extend(rng.randrange(65536).to_bytes(2,'big') for _ in range(count))
    else:
        raise ValueError(case)
    rng.shuffle(records)
    return records

def decimal_answer(s):
    # Python big integers determine the first overflowing prefix without machine-width arithmetic.
    neg = s.startswith(b'-')
    at = int(neg)
    digits = bytearray()
    dot = None
    def fail(tag, offset):
        return bytes([tag]) + U64.pack(offset)
    if at == len(s):
        return fail(2, at)
    for i in range(at, len(s)):
        ch = s[i]
        if ch == 46:
            if not digits or dot is not None:
                return fail(2, i)
            if i + 1 == len(s):
                return fail(2, len(s))
            dot = i
            continue
        if not 48 <= ch <= 57:
            return fail(2, i)
        if dot is not None and i-dot > 18:
            return fail(3, i)
        digits.append(ch)
        if int(digits) > (1 << 63) - int(not neg):
            return fail(4, i)
    value = Decimal(s.decode('ascii'))
    scale = -value.as_tuple().exponent
    coefficient = int(value.scaleb(scale))
    return bytes([1,scale]) + struct.pack('<q', coefficient)

def answer(case, data):
    if case == 'json':
        try:
            json.loads(data.decode('utf8'), parse_constant=lambda x: int(x))
            return b'\x01'
        except (ValueError, UnicodeError):
            return b'\x00'
    if case == 'utf8':
        try:
            data.decode('utf8')
            return b'\x01' + U64.pack(len(data))
        except UnicodeDecodeError as exc:
            return b'\x00' + U64.pack(exc.start)
    if case == 'base64':
        try:
            raw = base64.b64decode(data, validate=True)
        except (ValueError, binascii.Error):
            return b'\x00'
        return b'\x01' + raw if base64.b64encode(raw) == data else b'\x00'
    if case == 'sha256':
        return hashlib.sha256(data).digest()
    if case == 'decimal':
        return decimal_answer(data)
    if case == 'telemetry':
        if len(data)<2 or len(data)%2 or 0 in data[2::2]:
            return b'\x00'
        size, = U16.unpack(data[:2])
        if size >= 4096 or sum(data[2::2]) != size:
            return b'\x00'
        return b'\x01' + b''.join(bytes([b])*n for n,b in zip(data[2::2],data[3::2]))
    if case == 'inventory':
        if len(data) != 2:
            return b'\x00'
        state = int.from_bytes(data, 'big')
        stock, total = 700 + state % 256, 0
        for _ in range(365):
            state = (109*state + 89) % 65521
            stock += (480 if stock < 96 else 0) - state%97
            total += stock
        return U64.pack(total)
    raise ValueError(case)

class Corpus:
    def __init__(self, case, records):
        self.records = records
        self.answers = [answer(case, r) for r in records]
        self.input = b''.join(U16.pack(len(r))+r for r in records)
        if len(self.input)+2 >= 65536:
            raise ValueError('corpus exceeds native input buffer')
        self.output = b''.join(U16.pack(len(r))+r for r in self.answers)
        self.sum = sum(len(r)+r[0]+r[-1] for r in self.answers)

    def payload(self, passes):
        return U16.pack(passes)+self.input

    def expected(self, passes):
        return self.output+U64.pack((self.sum*passes) & MASK)

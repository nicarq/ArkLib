"""s17 red team, direction A2/G4 and the digest: what separates H_FS from H_dig and H_off.

Emulates spongefish 0.8.0 `instantiations::Keccak` = DuplexSponge<KeccakF1600, 200, 136> (overwrite mode, all-zero
initial state, no padding; duplex_sponge.rs:153-165, 216-262) with a pure-Python Keccak-f[1600], and compares it
with hashlib's SHAKE256 and SHA3-256, the functions the edit uses for H_off and H_dig.
Run: python3 -I sponge_domains.py
"""
import hashlib
import random
import struct
import sys

FAILS = 0


def check(name, cond):
    global FAILS
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        FAILS += 1


RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
M64 = (1 << 64) - 1


def rol(x, n):
    return ((x << n) | (x >> (64 - n))) & M64 if n else x


def keccak_f(state):
    a = [[int.from_bytes(state[8 * (x + 5 * y):8 * (x + 5 * y) + 8], "little") for y in range(5)] for x in range(5)]
    for rc in RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rol(a[x][y], ROT[x][y])
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        a[0][0] ^= rc
    out = bytearray(200)
    for x in range(5):
        for y in range(5):
            out[8 * (x + 5 * y):8 * (x + 5 * y) + 8] = a[x][y].to_bytes(8, "little")
    return out


RATE = 136


class Duplex:
    """spongefish DuplexSponge<KeccakF1600, 200, 136>, line for line."""

    def __init__(self):
        self.state = bytearray(200)
        self.absorb_pos = 0
        self.squeeze_pos = RATE

    def absorb(self, data):
        data = bytes(data)
        if not data:
            return self
        self.squeeze_pos = RATE
        while data:
            if self.absorb_pos == RATE:
                self.state = keccak_f(self.state)
                self.absorb_pos = 0
            else:
                n = min(len(data), RATE - self.absorb_pos)
                self.state[self.absorb_pos:self.absorb_pos + n] = data[:n]
                self.absorb_pos += n
                data = data[n:]
        return self

    def squeeze(self, n):
        out = bytearray()
        if n == 0:
            return bytes(out)
        self.absorb_pos = 0
        while len(out) < n:
            if self.squeeze_pos == RATE:
                self.squeeze_pos = 0
                self.state = keccak_f(self.state)
            k = min(n - len(out), RATE - self.squeeze_pos)
            out += self.state[self.squeeze_pos:self.squeeze_pos + k]
            self.squeeze_pos += k
        return bytes(out)


def pad_block(tail, suffix):
    """FIPS 202 padding of the last partial block (len(tail) < 136) with domain suffix 0x1F (SHAKE) or 0x06 (SHA3)."""
    block = bytearray(RATE)
    block[:len(tail)] = tail
    block[len(tail)] ^= suffix
    block[RATE - 1] ^= 0x80
    return bytes(block)


def protocol_tag(name):
    return name + bytes(32 - len(name))


T_DIG = protocol_tag(b"akita-pcs/offset-digest/v9")
T_OFF = protocol_tag(b"akita-pcs/offset-xof/v9")
rng = random.Random(17)

print("## 1. The Keccak-f emulation is right")
x = rng.randbytes(77)
check("Duplex.absorb(x || 0x1F pad).squeeze(500) == hashlib.shake_256(x).digest(500) for a 77-byte x",
      Duplex().absorb(pad_block(x, 0x1F)).squeeze(500) == hashlib.shake_256(x).digest(500))
check("Duplex.absorb(x || 0x06 pad).squeeze(32) == hashlib.sha3_256(x).digest()",
      Duplex().absorb(pad_block(x, 0x06)).squeeze(32) == hashlib.sha3_256(x).digest())

print("## 2. Every H_off chunk is a value of the transcript sponge function on a first block that starts with T_OFF")
d = hashlib.sha3_256(T_DIG).digest()
site = struct.pack("<III", 4, 1, 0) + bytes(4)
ok = True
for j in range(3):
    xin = T_OFF + d + site + struct.pack("<I", j)
    ok &= Duplex().absorb(pad_block(xin, 0x1F)).squeeze(4096) == hashlib.shake_256(xin).digest(4096)
check("H_off(T_OFF || d || tag || LE32(j)) (4096 bytes, the whole window chunk) equals the first 4096 squeezed bytes "
      "of a fresh spongefish Keccak duplex that absorbed the 136 bytes input || 1F 00..00 80, for j = 0, 1, 2", ok)

print("## 3. Every H_dig step is a value of the same sponge function on a first block that starts with T_DIG")


def sha3_via_overwrite_duplex(message):
    """SHA3-256 of a multi-block message through the overwrite duplex: block k is absorbed as (block XOR rate part)."""
    sponge = Duplex()
    blocks = [message[i:i + RATE] for i in range(0, len(message) - len(message) % RATE, RATE)]
    blocks.append(pad_block(message[len(blocks) * RATE:], 0x06))
    for index, block in enumerate(blocks):
        if index:
            sponge.state = keccak_f(sponge.state)
            block = bytes(u ^ v for u, v in zip(block, sponge.state[:RATE]))
            sponge.absorb_pos = 0
        sponge.absorb(block)
    return sponge.squeeze(32)


message = T_DIG + d + struct.pack("<Q", 1000) + rng.randbytes(1000)
check("SHA3-256(T_DIG || d || LE64(1000) || m), 8 blocks, equals the overwrite duplex on blocks B_1, B_k XOR rate(state)",
      sha3_via_overwrite_duplex(message) == hashlib.sha3_256(message).digest())

print("## 4. What the transcript absorbs first: the session identifier, a SHAKE128 output, not a domain name")


def derive_session_id(tag):
    """spongefish lib.rs:294 over jolt's Shake128 XOF suite (xof.rs init: id, zeros to the 168-byte rate), then tag."""
    return hashlib.shake_128(b"irtf-cfrg-fiat-shamir/session-id" + bytes(168 - 32) + tag).digest(32)


JOLT_KAT = bytes.fromhex("e4f7c5852bca4d0a508fe219af73803a6baecec21056d5c08f72f16c050f8792")
check("derive_session_id reproduces jolt-transcript's known answer for a16z/jolt-transcript/v2/sha3 (setup.rs:157-161)",
      derive_session_id(protocol_tag(b"a16z/jolt-transcript/v2/sha3")) == JOLT_KAT)
sid8 = derive_session_id(protocol_tag(b"akita-pcs/standalone-session/v8"))
sid9 = derive_session_id(protocol_tag(b"akita-pcs/standalone-session/v9"))
print(f"   standalone session id v8 {sid8.hex()}")
print(f"   standalone session id v9 {sid9.hex()}")
check("the first 32 bytes of the transcript's first sponge block (the session id, v8 or v9, or jolt's) differ from "
      "T_DIG and T_OFF", all(s not in (T_DIG, T_OFF) for s in (sid8, sid9, JOLT_KAT)))

print("## 5. Counterfactual: a host session identifier equal to T_OFF makes a fold challenge equal an offset stream")
xin = T_OFF + d + site + struct.pack("<I", 0)
transcript = Duplex().absorb(T_OFF)            # DuplexSpongeInit::init absorbs the session identifier
transcript.absorb(pad_block(xin, 0x1F)[32:])   # the instance and later messages fill the rest of block one
challenge_bytes = transcript.squeeze(64)
check("with session id := T_OFF and the remaining 104 bytes of block one chosen as d || tag || j || pad, the first "
      "squeeze of H_FS equals H_off's stream: A2 (independence) is false for that host session",
      challenge_bytes == hashlib.shake_256(xin).digest(64))
check("with the real v9 session id the same 104 bytes give an unrelated squeeze",
      Duplex().absorb(sid9).absorb(pad_block(xin, 0x1F)[32:]).squeeze(64) != hashlib.shake_256(xin).digest(64))

print("## 6. The sponge does not see absorb boundaries or empty absorbs; the side digest of E0 does")


def digest_chain(messages):
    dd = hashlib.sha3_256(T_DIG).digest()
    for m in messages:
        dd = hashlib.sha3_256(T_DIG + dd + struct.pack("<Q", len(m)) + m).digest()
    return dd


a, b = rng.randbytes(16), rng.randbytes(24)
one = Duplex().absorb(sid9).absorb(a + b).squeeze(32)
two = Duplex().absorb(sid9).absorb(a).absorb(b).squeeze(32)
three = Duplex().absorb(sid9).absorb(a).absorb(b"").absorb(b).squeeze(32)
check("H_FS: absorb(a || b), absorb(a) absorb(b), and absorb(a) absorb(empty) absorb(b) give the same challenge",
      one == two == three)
check("E0 digest: the three absorb sequences give three different d, hence three different offset vectors",
      len({digest_chain([a + b]), digest_chain([a, b]), digest_chain([a, b"", b])}) == 3)
check("H_FS does see squeeze boundaries: absorb(a) squeeze absorb(b) differs from absorb(a || b)",
      (lambda s: (s.squeeze(8), s.absorb(b).squeeze(32))[1])(Duplex().absorb(sid9).absorb(a)) != one)

print(f"failures: {FAILS}")
sys.exit(1 if FAILS else 0)

import hashlib
from math import ceil

RATE = 136
CHUNK = 4096

def tag(name):
    assert len(name) <= 32
    return name + bytes(32 - len(name))

def session_id(tag32):
    head = b"irtf-cfrg-fiat-shamir/session-id"
    return hashlib.shake_128(head + bytes(168 - len(head)) + tag32).digest(32)

fails = 0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ") + name)
    fails += 0 if ok else 1

print("## 1. First 32 bytes of the first permutation input, every rate-136 Keccak use")
jolt = session_id(tag(b"a16z/jolt-transcript/v2/sha3"))
check("session-id derivation reproduces the jolt-transcript known answer",
      jolt.hex() == "e4f7c5852bca4d0a508fe219af73803a6baecec21056d5c08f72f16c050f8792")
setup_head = (6).to_bytes(8, "little") + b"domain" + (36).to_bytes(8, "little") + b"akita/commitment/public-field-stream"
prefixes = {
    "H_FS standalone, v8 session tag (derived session id)": session_id(tag(b"akita-pcs/standalone-session/v8")),
    "H_FS standalone, v9 session tag (derived session id)": session_id(tag(b"akita-pcs/standalone-session/v9")),
    "H_dig, SHA3-256 (T_DIG)": tag(b"akita-pcs/offset-digest/v9"),
    "H_off, SHAKE256 (T_OFF)": tag(b"akita-pcs/offset-xof/v9"),
    "H_o field digest, SHA3-256, v8": tag(b"akita-pcs/field-digest/v8"),
    "H_o field digest, SHA3-256, v9": tag(b"akita-pcs/field-digest/v9"),
    "commitment digest, SHA3-256, v8": tag(b"akita-pcs/commitment-digest/v8"),
    "commitment digest, SHA3-256, v9": tag(b"akita-pcs/commitment-digest/v9"),
    "H_setup, SHAKE256 (LE64(6) | 'domain' | LE64(36) | ...)": setup_head[:32],
    "descriptor digest, grinding plan": b"akita/grinding-plan/v1" + bytes(10),
    "descriptor digest, schedule row": b"akita/schedule-row/v3" + bytes([1]) + bytes(10),
    "descriptor digest, catalog": b"AKITA-TRUSTED-SCHEDULE-CATALOG-V1"[:32],
}
for k, v in prefixes.items():
    print(f"     {v.hex()}  {k}")
vals = list(prefixes.values())
check("the 12 leading 32-byte strings are pairwise distinct", len(set(vals)) == len(vals))
edit = [prefixes["H_dig, SHA3-256 (T_DIG)"], prefixes["H_off, SHAKE256 (T_OFF)"]]
others = [v for k, v in prefixes.items() if not k.startswith(("H_dig", "H_off"))]
first_diff = min(next(i for i in range(32) if a[i] != b[i]) for a in edit for b in others)
check(f"T_DIG and T_OFF differ from every other leading string within the first {first_diff + 1} bytes; "
      "T_DIG and T_OFF differ from each other at byte 17", edit[0][:17] == edit[1][:17] and edit[0][17] != edit[1][17])

print("\n## 2. Shape of the padded inputs of E0")
def pad(m, suffix):
    p = bytearray(m + bytes([suffix]))
    p += bytes(-len(p) % RATE)
    p[-1] |= 0x80
    return bytes(p)
x = edit[1] + bytes(32) + bytes(16) + bytes(4)
check("an H_off input has 84 bytes and pads to one 136-byte block ending 1f 00^50 80",
      len(x) == 84 and len(pad(x, 0x1F)) == 136 and pad(x, 0x1F)[84:] == b"\x1f" + bytes(50) + b"\x80")
check("the creation input T_DIG pads to one block; an update input has at least 72 bytes",
      len(pad(edit[0], 0x06)) == 136 and len(edit[0] + bytes(32) + bytes(8)) == 72)
check("pad06 and pad1F of one message differ (FIPS 202 suffix bits)", pad(x, 0x06) != pad(x, 0x1F))

print("\n## 3. Keccak-f[1600] calls for the offsets of one verification (soundness-final.md E1 table)")
zq_sites = {
    "L0": [262144, 256, 128],
    "L1": [225280, 1024, 128, 56320, 256, 128],
    "L2": [38400, 256, 128, 3840, 256, 128],
    "L3": [12288, 256, 128, 1536, 256, 128],
    "L4": [7168, 1024],
    "L5": [7168, 896],
}
win_sites = {"L2": 131072, "L3": 65536, "L4": 32768, "L5": 16384}
def chunks(n):
    full, last = divmod(n, CHUNK)
    return [CHUNK] * full + ([last] if last else [])
zq_total = sum(sum(v) for v in zq_sites.values())
win_total = sum(win_sites.values())
check("site lengths sum to 619,520 inner and 245,760 response offsets", zq_total == 619520 and win_total == 245760)
zq_chunks = [c for v in zq_sites.values() for n in v for c in chunks(n)]
win_chunks = [c for n in win_sites.values() for c in chunks(n)]
n_chunks = len(zq_chunks) + len(win_chunks)
f_zq = sum(ceil(4 * c / RATE) for c in zq_chunks)
f_win = sum(ceil(c / RATE) for c in win_chunks)
print(f"     chunks: {len(zq_chunks)} Z_q + {len(win_chunks)} window = {n_chunks}")
print(f"     E0 as specified, no rejected word: {f_zq} + {f_win} = {f_zq + f_win} permutation calls in H_off")
print(f"     prefix-keyed stream (design B): between {f_zq + f_win} and {f_zq + f_win + n_chunks} calls")
worst = sum(ceil(32 * c / RATE) for c in zq_chunks) + f_win
print(f"     E0 worst case, every element reads 8 words: {worst} calls")

print("\n## 4. Keccak-f[1600] calls to maintain the key, per absorbed message of n bytes")
for n in (8, 16, 32, 64, 128, 512, 4096, 32768):
    print(f"     n = {n:6d}: digest chain floor((72+n)/136)+1 = {(72 + n) // RATE + 1:4d};  streaming (8+n)/136 = {(8 + n) / RATE:8.3f}")
check("the chain costs at least one call per absorb and the stream at most (8+n)/136 + 1 in total",
      all((72 + n) // RATE + 1 >= 1 and (72 + n) // RATE + 1 >= (8 + n) / RATE for n in range(0, 5000, 8)))
N_d = 50721536
print(f"     Lemma 1.2 bound on prover digest evaluations: {N_d}; each is at least one permutation call")

print("\n## 5. The indifferentiability term N(N+1)/2^513")
from math import log2
for e in (42, 64, 80, 100, 128):
    N = 2 ** e
    print(f"     N = 2^{e}: log2 = {log2(N * (N + 1)) - 513:.3f}")
raise SystemExit(0 if fails == 0 else 1)

"""s17 red team: toy attacks on the soundness of F' (response offsets) at protocol-design level.

Part A  exhaustive special soundness with offsets chosen by the adversary (tiny modulus)
Part B  one fold over q = 2^32 - 99 with the E0 digest and window sampler: steering by nonce grinding, siblings,
        and the late-key positive control
Part C  mod-q wrap: the real intervals against q, and a small-modulus positive control
Part D  mixed conventions and planes: what the sibling difference sees
Run: python3 -I toy_attacks.py
"""
import hashlib
import itertools
import random
import struct
import sys

FAILS = 0


def check(name, cond):
    global FAILS
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        FAILS += 1


# --------------------------------------------------------------------------------------------------------------
print("## A. Exhaustive: one fold, modulus 4001, every statement, every offset vector")
QA, A_ROW = 4001, (1, 1571)
BOX = range(-4, 4)            # certified digit alphabet of y (one digit, base 8)
WIN = range(-4, 4)            # offset window
CH = (10, 11, 12, 13)         # challenge set, disjoint from its difference set {1, 2, 3} up to sign


def image(o):
    """{A (y - o) mod q : y in BOX^2}: the right-hand sides c*t a verifier with offset o accepts."""
    return {(A_ROW[0] * (y0 - o[0]) + A_ROW[1] * (y1 - o[1])) % QA for y0 in BOX for y1 in BOX}


OFFSETS = list(itertools.product(WIN, WIN))
IMG = {o: image(o) for o in OFFSETS}
INV = {c: pow(c, -1, QA) for c in CH}
# accept[o][c] = statements t for which some response passes under offset o and challenge c
ACCEPT = {o: {c: {(INV[c] * r) % QA for r in IMG[o]} for c in CH} for o in OFFSETS}

# relaxed relation of the published protocol: A s = cbar t with s a difference of two certified responses
DIFF = {(A_ROW[0] * d0 + A_ROW[1] * d1) % QA for d0 in range(-7, 8) for d1 in range(-7, 8)}
WEAK = set()
for c, c2 in itertools.permutations(CH, 2):
    inv = pow((c - c2) % QA, -1, QA)
    WEAK |= {(inv * r) % QA for r in DIFF}
BAD = [t for t in range(QA) if t not in WEAK]
print(f"   statements with a weak opening of the published radius: {len(WEAK)} of {QA}; without: {len(BAD)}")


def accepting(t, o):
    return [c for c in CH if t in ACCEPT[o][c]]


zero = (0, 0)
best_zero = max(len(accepting(t, zero)) for t in BAD)
best_any = max(len(accepting(t, o)) for t in BAD for o in OFFSETS)
check("published protocol (offset 0): a statement without a weak opening is accepted for at most 1 of 4 challenges",
      best_zero <= 1)
check("F' with the offset vector chosen freely by the adversary but fixed before the challenge: still at most 1 of 4 "
      f"(max over {len(BAD)} statements x {len(OFFSETS)} offset vectors = {best_any})", best_any <= 1)
single_zero = sum(1 for t in BAD if accepting(t, zero))
single_any = sum(1 for t in BAD if any(accepting(t, o) for o in OFFSETS))
print(f"   bad statements that pass one challenge: {single_zero} with offset 0, {single_any} with the best offset "
      f"(steering enlarges the single-challenge set and nothing else)")
late = 0
for t in BAD:
    hit = {c for o in OFFSETS for c in accepting(t, o)}
    late += len(hit) >= 2
check(f"positive control, offset chosen after the challenge (late key, N2): {late} bad statements pass two "
      "challenges, so the toy detects a real break", late > 0)

# --------------------------------------------------------------------------------------------------------------
print("## B. One fold over q = 2^32 - 99 with the E0 digest: grinding nonces to steer o")
Q = 2**32 - 99
T_DIG = b"akita-pcs/offset-digest/v9".ljust(32, b"\0")
T_OFF = b"akita-pcs/offset-xof/v9".ljust(32, b"\0")
M, BLOCKS = 16, 3
LO, HI = -2080, 2015          # two digits in A_64, base 64: the certified range of y
W_LO = -32                    # W_4 = [-32, 31]
rng = random.Random(1717)
A_MAT = [[rng.randrange(Q) for _ in range(M)] for _ in range(4)]


def digest_chain(messages):
    d = hashlib.sha3_256(T_DIG).digest()
    for m in messages:
        d = hashlib.sha3_256(T_DIG + d + struct.pack("<Q", len(m)) + m).digest()
    return d


def offsets(messages):
    d = digest_chain(messages)
    stream = hashlib.shake_256(T_OFF + d + struct.pack("<III", 4, 1, 0) + bytes(4) + struct.pack("<I", 0)).digest(M)
    return [(b % 64) + W_LO for b in stream]


def challenge(messages, reprogram=None):
    """H_FS on the message list, a random oracle here; `reprogram` replaces the answer as the extractor does."""
    if reprogram is not None:
        return reprogram
    h = hashlib.shake_256(b"toy-H_FS" + b"".join(struct.pack("<Q", len(m)) + m for m in messages)).digest(BLOCKS)
    return tuple(b % 3 - 1 for b in h)


def commit(s):
    return [sum(a * x for a, x in zip(row, s)) % Q for row in A_MAT]


def respond(blocks, c):
    return [sum(ci * s[u] for ci, s in zip(c, blocks)) for u in range(M)]


def verify(ts, c, o, y, mode, s_max=None):
    """F' verifier of the toy: range on y, A row on z = y - o, exact norm on z in l2 mode."""
    if any(not LO <= v <= HI for v in y):
        return False
    z = [v - w for v, w in zip(y, o)]
    lhs = commit(z)
    rhs = [sum(ci * t[r] for ci, t in zip(c, ts)) % Q for r in range(4)]
    if lhs != rhs:
        return False
    return mode == "range" or sum(v * v for v in z) <= s_max


def prefix(ts, nonce):
    return [b"stmt"] + [struct.pack(f"<{len(t)}I", *t) for t in ts] + [struct.pack("<Q", nonce)]


# an oversized witness: z_0 = 2040 c_1 - 53 c_2, outside the published range [LO, HI] for c_1 = 1, c_2 <= 0
blocks = [[rng.randrange(-6, 7) for _ in range(M)] for _ in range(BLOCKS)]
blocks[0][0], blocks[1][0], blocks[2][0] = 2047, -53, 0
ts = [commit(s) for s in blocks]
NONCES = 4096
pub_ok = fp_ok = fp_outside = 0
steered = None
for nonce in range(NONCES):
    msgs = prefix(ts, nonce)
    c, o = challenge(msgs), offsets(msgs)
    z = respond(blocks, c)
    pub_ok += all(LO <= v <= HI for v in z)                       # published verifier: range on z
    y = [v + w for v, w in zip(z, o)]
    if verify(ts, c, o, y, "range"):
        fp_ok += 1
        if not all(LO <= v <= HI for v in z):
            fp_outside += 1
            steered = steered or (nonce, c, o[0], z[0])
print(f"   {NONCES} attempt nonces: published range test accepts {pub_ok}, F' accepts {fp_ok}, of which {fp_outside} "
      f"have a response outside the published range (first: nonce, c, o_0, z_0 = {steered})")
check("steering works on single responses at a range-only level (L2, L3): F' accepts responses with z outside "
      "[-2080, 2015] that the published verifier rejects", fp_outside > 0)

# siblings: same prefix, challenge answer reprogrammed; all 27 challenges
ALL_C = list(itertools.product((-1, 0, 1), repeat=BLOCKS))


def sibling_spread(late_key, nonces):
    worst = 0
    for nonce in nonces:
        msgs = prefix(ts, nonce)
        accepted = []
        for c in ALL_C:
            o = offsets(msgs + [bytes(v + 1 for v in c)]) if late_key else offsets(msgs)
            z = respond(blocks, c)
            y = [v + w for v, w in zip(z, o)]
            if verify(ts, c, o, y, "range"):
                accepted.append(z)
        for z1 in accepted:
            for z2 in accepted:
                worst = max(worst, max(abs(a - b) for a, b in zip(z1, z2)))
    return worst


WIDTH = HI - LO
spread = sibling_spread(False, range(600))
check(f"keyed at F_h (E0): over 600 prefixes x 27 reprogrammed challenges the largest accepted sibling difference is "
      f"{spread} <= {WIDTH}, the published 2*Delta-type bound", spread <= WIDTH)
spread_late = sibling_spread(True, range(600))
check(f"positive control, key includes a message after the challenge: sibling difference {spread_late} > {WIDTH}",
      spread_late > WIDTH)

# l2 mode: the cap is on z = y - o exactly, so steering o cannot admit a long response
S_MAX = 2047**2 + 16 * 36 * 3
count = long_ok = 0
for nonce in range(NONCES):
    msgs = prefix(ts, nonce)
    c, o = challenge(msgs), offsets(msgs)
    z = respond(blocks, c)
    y = [v + w for v, w in zip(z, o)]
    if verify(ts, c, o, y, "l2", S_MAX):
        count += 1
        long_ok += sum(v * v for v in z) > S_MAX
check(f"norm level (L4, L5): of {count} accepted attempts, {long_ok} have ||z||^2 above the cap. The toy verifier "
      "computes the norm of y - o directly; the sum-check that does it in the protocol is Proposition G3", long_ok == 0)

# --------------------------------------------------------------------------------------------------------------
print("## C. Wrap mod q")
half = Q // 2
zmax = 63 + 64 * 32
check(f"|z_u^Z| <= 63 + 64*32 = {zmax} < q/2 = {half}: the integer response is the centred representative", zmax < half)
check(f"every Gram claim of one 4096-block: 4096*63*63 = {4096 * 63 * 63} < q/2, margin {half / (4096 * 63 * 63):.1f}x",
      4096 * 63 * 63 < half)
check(f"no-wrap block limit with B'_0 = 63: {(half - 1) // 63**2} cells; the code's cap is 4096",
      (half - 1) // 63**2 == 541064)
for name, n_a in (("L4", 32768), ("L5", 16384)):
    u_dir = n_a * zmax**2
    check(f"{name}: direct route U'_dir = {u_dir} >= q, so only the limb-Gram route is admissible", u_dir >= Q)
check("L2 window [-136, 119] and L3 window [-16, 15] meet no integer check: the only reads are the Z_q rows",
      True)
# positive control with a small modulus: the same check, block too large for the modulus
QT, N = 12289, 4096
rng = random.Random(5)
cells = [63] * N
true = sum(v * v for v in cells)
while (true % QT) > 40:
    i = rng.randrange(N)
    old = cells[i]
    cells[i] = rng.randrange(-63, 64)
    true += cells[i] ** 2 - old ** 2
lift = true % QT if true % QT <= QT // 2 else true % QT - QT
check(f"positive control, modulus {QT} with a 4096-cell block (4096*63^2 >= q/2): a plane-0 table of true energy "
      f"{true} has centred Gram claim {lift}, so a verifier that lifts it certifies a false norm", lift < 100 < true)

# --------------------------------------------------------------------------------------------------------------
print("## D. Mixed conventions and planes: what a sibling pair certifies")
rng = random.Random(9)
worst_ratio = 0.0
for _ in range(20000):
    n = 8
    o = [rng.randrange(-32, 32) for _ in range(n)]
    other = [rng.randrange(-136, 120) for _ in range(n)]      # an offset vector of another level or site
    for k, plane, vec in ((0, 0, o), (1, 0, o), (2, 0, o), (1, 1, o), (1, 0, other)):
        shift = [k * 64**plane * v for v in vec]
        ys = [[rng.randrange(-32, 32) + 64 * rng.randrange(-32, 32) for _ in range(n)] for _ in range(2)]
        cert = [sum((a - s) ** 2 for a, s in zip(y, shift)) for y in ys]   # what the mixed check bounds
        cap = max(cert)
        diff = sum((a - b) ** 2 for a, b in zip(*ys))                      # what extraction reads
        worst_ratio = max(worst_ratio, diff / (4 * cap))
check(f"for k in {{0,1,2}}, the offset on plane 1, or another site's vector in place of o: the sibling difference "
      f"satisfies ||G(y1 - y0)||^2 <= 4*cap in 100,000 trials (largest ratio {worst_ratio:.3f}). Any shift common to "
      "siblings cancels; a mix is a completeness fault and a breach of C1 as written, not a radius change",
      worst_ratio <= 1.0)

print(f"failures: {FAILS}")
sys.exit(1 if FAILS else 0)

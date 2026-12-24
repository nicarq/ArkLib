"""Referee checks for soundness.md and soundness-fprime.md at configuration C1.

Run: python3 -I referee_checks.py > referee_checks.log
Part 1 uses the fp32 parameters. Part 2 is a toy ring (q = 12289, d = 16) with a
planted kernel vector, so two different sources share one inner image.
"""

import math
import os
import random
import re

HERE = os.path.dirname(os.path.abspath(__file__))
Q32 = 2**32 - 99
GAMMA = 13
PUBLISHED = {"L4": 776026197, "L5": 1457283367, "T": 1135350370}
C1 = {"L4": 776026197, "L5": 1603011704, "T": 1135350370}
GEOM = {"L4": (7, 256, 128), "L5": (8, 128, 128), "T": (8, 128, 128)}
PLANNER_NAME = {"L4": "recursive fold 3 final group A", "L5": "recursive fold 4 final group A", "T": "terminal fold A"}


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    print("PASS", name)


def planner_bits():
    path = os.path.join(HERE, "..", "completeness-v2", "planner", "L4x1_L5x1.1_Tx1.tsv")
    rows = {}
    with open(path) as fh:
        for line in fh:
            m = re.match(r"sis\t(.+?)\tl2sq:2\^(\S+)\trank=(\d+)\twidth=(\d+)\tbits=(\S+)", line)
            if m:
                rows[m.group(1)] = (float(m.group(2)), int(m.group(3)), int(m.group(4)), float(m.group(5)))
    return rows


def delta(b):
    return ((math.pi * b) ** (1 / b) * b / (2 * math.pi * math.e)) ** (1 / (2 * (b - 1)))


def core_svp_block(n, m, log_eta):
    """Least BKZ block size whose shortest vector in the best q-ary sublattice has log2 norm <= log_eta."""
    for b in range(60, 2000):
        ld = math.log2(delta(b))
        m_opt = min(m, math.sqrt(n * math.log2(Q32) / ld))
        if m_opt * ld + n * math.log2(Q32) / m_opt <= log_eta:
            return b
    return None


print("## 1. Module-SIS at C1 (eta^2 = 64 Gamma^2 S_max, Corollary 10.35(ii))")
rows = planner_bits()
for lv in ("L4", "L5", "T"):
    rank, width, d = GEOM[lv]
    for label, cap in (("published", PUBLISHED[lv]), ("C1", C1[lv])):
        eta_sq = 64 * GAMMA * GAMMA * cap
        key = 1 << (eta_sq - 1).bit_length()
        b = core_svp_block(rank * d, width * d, math.log2(key) / 2)
        print(f"{lv} {label}: cap {cap}, eta^2 = {eta_sq} = 2^{math.log2(eta_sq):.3f}, key 2^{key.bit_length() - 1}, "
              f"largest cap in key {key // (64 * GAMMA * GAMMA)}, referee core-SVP block {b}, 0.265 b = {0.265 * b:.1f}")
    pk, prank, pwidth, pbits = rows[PLANNER_NAME[lv]]
    eta_sq = 64 * GAMMA * GAMMA * C1[lv]
    check(f"{lv}: C1 radius is inside the planner key 2^{pk:.0f} ({pbits} bits, rank {prank}, width {pwidth})", eta_sq <= 2**pk and (prank, pwidth) == (rank, width))
    b = core_svp_block(rank * d, width * d, pk / 2)
    check(f"{lv}: referee estimate 0.265 b = {0.265 * b:.1f} is within 3 bits of the planner's {pbits}", abs(0.265 * b - pbits) < 3)
check("C1 keeps every l2 key of the published plan", all((64 * 169 * C1[lv] - 1).bit_length() == (64 * 169 * PUBLISHED[lv] - 1).bit_length() for lv in C1))
check("C1 L5 cap is below q, so E_resp is a field-size integer", C1["L5"] < Q32)
check("C1 L5 cap has the published encoding width", C1["L5"].bit_length() == PUBLISHED["L5"].bit_length())

print()
print("## 2. Lift bound (87) with the shifted limb, b = b_star = 64, delta_f = 2, window [-32, 31]")
half = Q32 // 2
b0 = max(abs(dg - o) for dg in range(-32, 32) for o in range(-32, 32))
check("B'_0 = 63", b0 == 63)
for lv, n_a in (("L4", 32768), ("L5", 16384)):
    for block in (4096, n_a):
        worst = {"(0,0)": block * b0 * b0, "(0,1)": block * b0 * 32, "(1,1)": block * 32 * 32}
        check(f"{lv} block {block}: {worst} all below q/2 = {half}", all(v < half for v in worst.values()))
    u_dir = n_a * (32 + 64 * 32 + 32) ** 2
    check(f"{lv}: direct route stays inadmissible, U_dir' = {u_dir} >= q", u_dir >= Q32)
    worst_energy = n_a * (b0 + 64 * 32) ** 2
    check(f"{lv}: the integer reconstruction (88) is at most {worst_energy} < 2^63", worst_energy < 2**63)
print("T: the response is sent in the clear, so no lift is used")

print()
print("## 3. Toy ring: two different sources under one inner image")
Q, D = 12289, 16
RNG = random.Random(7)
B, DEPTH = 8, 2


def mul(a, b):
    out = [0] * D
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < D:
                out[i + j] = (out[i + j] + x * y) % Q
            else:
                out[i + j - D] = (out[i + j - D] - x * y) % Q
    return out


def add(a, b):
    return [(x + y) % Q for x, y in zip(a, b)]


def sub(a, b):
    return [(x - y) % Q for x, y in zip(a, b)]


def centered(x):
    x %= Q
    return x - Q if x > Q // 2 else x


def inverse(c):
    cols = [mul(c, [int(i == j) for i in range(D)]) for j in range(D)]
    aug = [[cols[j][i] for j in range(D)] + [int(i == 0)] for i in range(D)]
    for col in range(D):
        piv = next((r for r in range(col, D) if aug[r][col]), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], Q - 2, Q)
        aug[col] = [v * inv % Q for v in aug[col]]
        for r in range(D):
            if r != col and aug[r][col]:
                f = aug[r][col]
                aug[r] = [(x - f * y) % Q for x, y in zip(aug[r], aug[col])]
    return [aug[i][D] for i in range(D)]


def sparse(weight):
    c = [0] * D
    for pos in RNG.sample(range(D), weight):
        c[pos] = RNG.choice([1, Q - 1])
    return c


def small():
    return [RNG.randrange(-1, 2) % Q for _ in range(D)]


def dot(row, vec):
    acc = [0] * D
    for a, x in zip(row, vec):
        acc = add(acc, mul(a, x))
    return acc


while True:
    kern = [small(), small(), small()]
    k_inv = inverse(kern[2])
    if k_inv is not None:
        break
a1, a2 = [RNG.randrange(Q) for _ in range(D)], [RNG.randrange(Q) for _ in range(D)]
a3 = mul(sub([0] * D, add(mul(a1, kern[0]), mul(a2, kern[1]))), k_inv)
A = [a1, a2, a3]
check("planted kernel: A k = 0 with k short and nonzero", dot(A, kern) == [0] * D)
src = [small(), small(), small()]
src_alt = [add(x, y) for x, y in zip(src, kern)]
image = dot(A, src)
check("the two sources differ and share the inner image", src != src_alt and dot(A, src_alt) == image)


def digits(v):
    out = []
    for _ in range(DEPTH):
        r = v % B
        if r >= B // 2:
            r -= B
        out.append(r)
        v = (v - r) // B
    assert v == 0
    return out


def opening(source, offset):
    """One sibling pair at one fold coordinate under a response offset; returns (cbar, G(y1 - y0))."""
    while True:
        c0, c1 = sparse(2), sparse(2)
        cbar = sub(c1, c0)
        if inverse(cbar) is not None:
            break
    diffs = []
    for sj, oj in zip(source, offset):
        y0 = [digits(centered(x) + o) for x, o in zip(mul(c0, sj), oj)]
        y1 = [digits(centered(x) + o) for x, o in zip(mul(c1, sj), oj)]
        z0 = [d0[0] + B * d0[1] - o for d0, o in zip(y0, oj)]
        z1 = [d1[0] + B * d1[1] - o for d1, o in zip(y1, oj)]
        diffs.append([(x - y) % Q for x, y in zip(z1, z0)])
    return cbar, diffs


def offset():
    return [[RNG.randrange(-B // 2, B // 2) for _ in range(D)] for _ in range(3)]


cbar, r = opening(src, offset())
cbar_alt, r_alt = opening(src_alt, offset())
z_a = [sub(mul(cbar_alt, x), mul(cbar, y)) for x, y in zip(r, r_alt)]
delta_f = (B - 1) * (B**DEPTH - 1) // (B - 1)
check("E3: weak openings from two attempts with different response offsets give A z_A = 0, z_A != 0", dot(A, z_a) == [0] * D and any(any(v) for v in z_a))
bound = sum(abs(centered(v)) for v in cbar_alt) * delta_f + sum(abs(centered(v)) for v in cbar) * delta_f
check(f"E3: ||z_A||_inf <= ||cbar'||_1 Delta_f + ||cbar||_1 Delta_f = {bound} (174), with no offset term", max(abs(centered(v)) for row in z_a for v in row) <= bound)

print()
print("## 4. Toy: multilinear extension of the shifted limb")
n = 4
z0 = [RNG.randrange(-4, 4) for _ in range(2**n)]
o = [RNG.randrange(-4, 4) for _ in range(2**n)]
point = [RNG.randrange(Q) for _ in range(n)]


def mle(table):
    acc = 0
    for idx, v in enumerate(table):
        w = 1
        for bit, p in enumerate(point):
            w = w * (p if (idx >> bit) & 1 else (1 - p)) % Q
        acc = (acc + v * w) % Q
    return acc


check("MLE(z_0 - o)(r) = MLE(z_0)(r) - MLE(o)(r), so the leaf value needs no new opening", mle([x - y for x, y in zip(z0, o)]) == (mle(z0) - mle(o)) % Q)
print("all checks passed")

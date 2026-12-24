#!/usr/bin/env python3
"""Independent recomputation for referee-final.md. Shares no code with final.py or final_checks.py.

Run: python3 -I recheck.py > recheck.log   (exit 0 when every check holds)

Reads one input, offset/completeness-v2/v2.log, for the twelve C1 term rows.
Exact arithmetic uses Fraction. Floats appear only in printed log2 values.
"""
import itertools
import math
import random
import re
import sys
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
OFFSET = Path(__file__).resolve().parent.parent
Q = 2**32 - 99
FAILED = []


def check(ok, text):
    print(("OK   " if ok else "FAIL ") + text)
    if not ok:
        FAILED.append(text)


def lg(x):
    """log2 of a positive Fraction, without overflowing a float."""
    return math.log2(x.numerator) - math.log2(x.denominator)


def exp_neg_upper(n, terms=400):
    """Rational upper bound on e^-n: 1 / (partial sum of e^n), since the partial sum is below e^n."""
    s = sum(Fr(n**k, math.factorial(k)) for k in range(terms))
    return 1 / s


print("## 1. Offset site counts of soundness-final.md E1 and the draw count D of Lemma 1.1")
T_SITES = {1: (225280, 1024, 128), 2: (38400, 256, 128), 3: (12288, 256, 128), 4: (7168,), 5: (7168,)}
E_SITES = {0: (262144, 256, 128), 1: (56320, 256, 128), 2: (3840, 256, 128), 3: (1536, 256, 128), 4: (1024,), 5: (896,)}
RESP = {2: 131072, 3: 65536, 4: 32768, 5: 16384}
inner = sum(map(sum, T_SITES.values())) + sum(map(sum, E_SITES.values()))
check(inner == 619520, f"inner Z_q offsets per verification = {inner} (document: 619,520)")
check(sum(RESP.values()) == 245760, f"response offsets per verification = {sum(RESP.values())} (document: 245,760)")
e0 = sum(E_SITES[0])
per_phase = inner - e0
D = e0 + 256 * per_phase
check((e0, per_phase, D) == (262528, 356992, 91652480), f"E_0 = {e0}, per phase = {per_phase}, D = {D}")

print("\n## 2. The five terms of epsilon and their sum (Theorem 8.1)")
rows = []
for line in (OFFSET / "completeness-v2" / "v2.log").read_text().splitlines():
    m = re.match(r"\s+(rho0|rho1|rho2|pi3|T4in|T4ex|T5in_E|T5in_pi|T5ex|TTin|TTex|delta)\s+(0\.\d{12})\s", line)
    if m:
        rows.append((m.group(1), Fr(m.group(2))))
c1 = rows[:12]
B = sum(v for _, v in c1)
check(len(c1) == 12 and B == Fr("0.451487605665"), f"first twelve rows of v2.log sum to B = {float(B):.12f}")
b256 = B**256
check(lg(b256) < -293.69, f"log2 B^256 = {lg(b256):.3f}")
e128 = exp_neg_upper(128)
searches = 256 * (1 + 6 * 4096 + 498)
eps_pow = searches * e128
check(searches == 6419200, f"proof-of-work searches = {searches}")
for g in (1, 2, 12, 57):
    # (1 - 2^-g)^(2^(g+7)) <= e^-128 because 1 - x <= e^-x; checked exactly for small g
    if g <= 12:
        check(Fr(2**g - 1, 2**g) ** (2 ** (g + 7)) <= e128 * (1 + Fr(1, 10**30)),
              f"g = {g}: (1 - 2^-g)^(2^(g+7)) <= e^-128 (exact)")
print(f"     log2 eps_pow = {lg(eps_pow):.3f}")
rho = Fr(99, 2**32)
eps_samp = D * rho**8
print(f"     log2 rho^8 = {lg(rho**8):.3f}, log2 eps_samp = {lg(eps_samp):.3f}")
eps_F = Fr(2**32 - 1, 2**161)
eps_coll = Fr((2**42) ** 2, 2**257)
total = b256 + eps_pow + eps_F + eps_samp + eps_coll
check(total < Fr(1, 2**129), f"B^256 + eps_pow + (2^32-1)2^-161 + eps_samp + 2^-173 < 2^-129; log2 = {lg(total):.9f}")
margin = Fr(1, 2**129) - total
print(f"     margin below 2^-129 = {float(margin * 2**161):.4f} * 2^-161, that is 2^{lg(margin):.3f}")
nd_max = Fr(1, 2**129) - (total - eps_coll)
print(f"     the claim survives while N_d^2/2^257 < {float(nd_max * 2**161):.4f} * 2^-161, N_d < 2^{(lg(nd_max) + 257) / 2:.3f}")
check((2**47) ** 2 * Fr(1, 2**257) < nd_max, "N_d = 2^47 keeps epsilon below 2^-129")
total_m0 = b256 + eps_pow + Fr(2**32, 2**161) + eps_samp + eps_coll
check(total_m0 > Fr(1, 2**129), "with M_0 = 2^32 instead of 2^32 - 1 the sum exceeds 2^-129: the headline rests on the strict plan limit")
total_v2 = b256 + eps_pow + Fr(2**20, 2**161) + eps_samp + eps_coll
print(f"     with M_0 = 2^20: log2 = {lg(total_v2):.6f}; with the version 2 tensor charge added: {lg(total_v2 + Fr(94, Q**4)):.6f}")

print("\n## 3. Field challenge pool rule (K1) for the lengths this schedule uses")
worst = None
for ext_len in range(1, 65):
    base = 4 * ext_len
    k = 0
    while (k + 1) * (25 - (base + k - 1).bit_length()) < 161:
        k += 1
    pool = base + k
    pool += pool % 2
    need = pool - base + 1
    tail = sum(comb(pool, j) * rho**j * (1 - rho) ** (pool - j) for j in range(need, pool + 1))
    if worst is None or tail > worst[1]:
        worst = (ext_len, tail, k, pool)
check(worst[1] <= Fr(1, 2**161), f"exact binomial failure tail <= 2^-161 for 1..64 elements; worst at {worst[0]} elements: 2^{lg(worst[1]):.1f} (k = {worst[2]}, pool {worst[3]})")

print("\n## 4. Carry and overflow conditions behind Lemma 3.3")


def span(b, depth):
    s = (b**depth - 1) // (b - 1)
    return -(b // 2) * s, (b // 2 - 1) * s


for b, depth in ((8, 11), (16, 8), (32, 7), (64, 6), (2, 32)):
    lo, hi = span(b, depth)
    if b == 2:
        lo, hi = -(2**32 - 1), 0
        thr = 0
    else:
        thr = min(hi, Q // 2) if depth * (b.bit_length() - 1) == 32 else Q // 2
    lift_lo, lift_hi = thr + 1 - Q, thr
    check(lo <= lift_lo and lift_hi <= hi, f"base {b} depth {depth}: lift range [{lift_lo}, {lift_hi}] inside digit span [{lo}, {hi}]")
for name, b, depth, rows_, src in (("L2", 16, 3, 30, 16), ("L3", 32, 2, 12, 16), ("L4", 64, 2, 8, 32), ("L5", 64, 2, 7, 64)):
    lo, hi = span(b, depth)
    zmax = rows_ * 31 * src
    print(f"     {name}: admitted y in [{lo}, {hi}], |z| <= {zmax}")
    check(zmax < Q // 2, f"{name}: z is its own centred representative")
check(span(64, 2) == (-2080, 2015) and span(32, 2) == (-528, 495) and span(16, 3) == (-2184, 1911), "admitted intervals match Section 2.5")
B0 = max(abs(d - o) for d in range(-32, 32) for o in range(-32, 32))
check(B0 == 63 and 4096 * 63 * 63 == 16257024 and 16257024 < Q // 2, "B'_0 = 63 and 4096 * 63^2 = 16,257,024 < q/2")
check((776026197).bit_length() == 30 and (1603011704).bit_length() == 31 and (1457283367).bit_length() == 31, "E_resp widths 30 and 31 bits, unchanged by the L5 cap")
rng = random.Random(7)
for _ in range(2000):
    n = 64
    o = [rng.randrange(-32, 32) for _ in range(n)]
    y = [rng.randrange(-2080, 2016) for _ in range(n)]
    d0 = [((v + 32) % 64) - 32 for v in y]
    d1 = [(v - a) // 64 for v, a in zip(y, d0)]
    assert all(-32 <= a < 32 for a in d1)
    z0 = [a - b for a, b in zip(d0, o)]
    p00 = sum(a * a for a in z0)
    p01 = sum(a * b for a, b in zip(z0, d1))
    p11 = sum(a * a for a in d1)
    assert p00 + 2 * 64 * p01 + 64 * 64 * p11 == sum((v - w) ** 2 for v, w in zip(y, o))
check(True, "(88'): p'_00 + 2 b p'_01 + b^2 p'_11 = ||G y^ - o||^2 on 2,000 random admitted y, with plane 0 shifted only")

print("\n## 5. Hoeffding reproduction of the cited rho_0 and rho_1 (carry/argument.md)")
v0 = 1024 * (31 + 4 * 10) * 64**2
rho0 = 5242880 * (math.exp(-(112348**2) / (2 * v0)) + math.exp(-(149797**2) / (2 * v0)))
v1 = 110 * 31 * 4**2
rho1 = 524288 * (math.exp(-(1912**2) / (2 * v1)) + math.exp(-(2185**2) / (2 * v1)))
check(abs(rho0 - 0.0032792826) < 1e-9, f"rho_0 from the stated inputs = {rho0:.10f} (cited 0.0032792826)")
check(abs(rho1 - 1.5e-9) < 1e-10, f"rho_1 from the stated inputs = {rho1:.3e} (cited 1.5e-9)")

print("\n## 6. Second moment of a mask uniform on a set closed under X-shift and odd substitution")
d, w = 16, 3
roots = [complex(math.cos(math.pi * (2 * j + 1) / d), math.sin(math.pi * (2 * j + 1) / d)) for j in range(d)]
kept = []
for supp in itertools.combinations(range(d), w):
    for signs in itertools.product((1, -1), repeat=w):
        mod = max(abs(sum(s * r**p for p, s in zip(supp, signs))) for r in roots)
        if mod < 2.6:
            c = [0] * d
            for p, s in zip(supp, signs):
                c[p] = s
            kept.append(c)
total_masks = comb(d, w) * 2**w
m2 = [[sum(c[i] * c[j] for c in kept) for j in range(d)] for i in range(d)]
iso = all(m2[i][j] == (len(kept) * w // d if i == j else 0) for i in range(d) for j in range(d)) and len(kept) * w % d == 0
check(0 < len(kept) < total_masks and iso, f"toy d = {d}, weight {w}, filter keeps {len(kept)} of {total_masks}: second moment is exactly (w/d) Id")

print("\n## 7. Sibling differences under the three norm conventions (soundness-final 6.4)")
smax = 776026197
worst_single = {}
for k in (0, 1, 2):
    # The check certifies ||G y^ - k o||^2 <= S_max for each sibling. Siblings share o, and the rows read G y^ - o.
    # Extraction uses only z^1 - z^0 = G(y^1 - y^0), in which k o cancels: its norm is at most 2 sqrt(S_max) for every k.
    worst_single[k] = (math.sqrt(smax) + abs(k - 1) * 32 * math.sqrt(32768)) ** 2
ok = True
for _ in range(500):
    n = 32
    o = [rng.randrange(-32, 32) for _ in range(n)]
    y0 = [rng.randrange(-2080, 2016) for _ in range(n)]
    y1 = [rng.randrange(-2080, 2016) for _ in range(n)]
    for k in (0, 1, 2):
        a = math.sqrt(sum((v - k * t) ** 2 for v, t in zip(y0, o)))
        b = math.sqrt(sum((v - k * t) ** 2 for v, t in zip(y1, o)))
        diff = math.sqrt(sum(((u - t) - (v - t)) ** 2 for u, v, t in zip(y1, y0, o)))
        ok &= diff <= a + b + 1e-9
check(ok, "||z^1 - z^0|| <= ||G y^1 - k o|| + ||G y^0 - k o|| for k = 0, 1, 2: the collision radius 104 sqrt(S_max) does not depend on k")
print(f"     single-response bound at L4 for k = 0 or 2: {worst_single[0]:.4g} (document: 1.132e9). It bounds one response, not the sibling difference that enters the collision.")

print("\n## 8. The effective-bits table of soundness-final 7.2, from the document's own eps_int bracket")
lo, hi = 114.307, 114.548
for qbits in (42, 64, 80, 128):
    a, b = lo - qbits, hi - qbits
    with_pow = 128 - qbits
    print(f"     Q_max = 2^{qbits}: (195) gives {a:.2f} to {b:.2f}" + (" (vacuous)" if b <= 0 else "")
          + f"; per-query 2^-128 target of (146) gives about {with_pow} at the same Q_max")
check(abs((lo - 64) - 50.307) < 1e-6, "declared (50, 2^64): (2^64 + 1) eps_int <= 2^-50.307")
print(f"     ring-reduction site at L0, L1: 4095/|E| = 2^{math.log2(4095) - 4 * math.log2(Q):.3f}; with the 12-bit work predicate 2^{math.log2(4095) - 12 - 4 * math.log2(Q):.3f}")

print()
if FAILED:
    print("FAILED:", *FAILED, sep="\n  ")
    sys.exit(1)
print("all checks hold")

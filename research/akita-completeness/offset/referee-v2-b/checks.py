#!/usr/bin/env python3
"""Side checks: packing algebra and the 392 overlap from this folder's own pack matrix; the colex
sampler of sim.py against budget.PI; pooled Xi statistics; the final bound recomputed from the
per-term values printed in v2.log. Usage: python checks.py out"""
import json, math, random, sys
from math import log2
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parent / "budget"))
import budget as b  # noqa: E402
from sim import PK, WL, colex_mask, D  # noqa: E402

print("## packing algebra (own pack matrix from field_reduction.rs:362, width 4)")
G = PK @ PK.T
omega = np.diag(G)
print(f"PK PK^T diagonal: {np.allclose(G, np.diag(omega))}; omega = 1 exactly on {sorted(set(np.nonzero(omega == 1)[0] // 16))} (16-blocks) -> [0,16) and [64,80): "
      f"{np.array_equal(np.nonzero(omega == 1)[0], np.r_[0:16, 64:80])}")
print(f"PK^T PK = diag(w) with w_j = 1 iff j = 0 mod 4: {np.allclose(PK.T @ PK, np.diag(WL))}")
A = [sum(WL[k] * omega[(k - j) % D] for k in range(D)) for j in range(D)]
print(f"A_j = sum_k w_k omega_(k-j): set over 128 shifts = {sorted(set(A))}")

print("\n## colex sampler (sim.py) against budget.PI, 200,000 masks")
rng = random.Random(7)
cnt = np.zeros(D); n = 200000
for _ in range(n):
    cnt += colex_mask(rng) != 0
pi = np.array([float(x) for x in b.PI])
emp = cnt / n
z = (emp - pi) / np.sqrt(pi * (1 - pi) / n + 1e-300)
print(f"max |empirical - PI| = {np.max(np.abs(emp - pi)):.5f}; max |z| = {np.max(np.abs(z[pi > 0])):.2f}; positions with PI = 0 hit: {int(cnt[pi == 0].sum())}")

print("\n## pooled Xi (its law does not depend on S_2)")
xs, qs = [], []
for f in sorted(Path(sys.argv[1]).glob("*.json")):
    for c in json.loads(f.read_text())["chains"]:
        xs.append(c["Xi"])
xs = np.array(xs)
Dm = 1210582240.0
print(f"n = {len(xs)}; mean - D = {xs.mean() - Dm:+,.0f} (se {xs.std(ddof=1) / math.sqrt(len(xs)):,.0f}); sd = {xs.std(ddof=1):,.0f} "
      f"(se of sd about {xs.std(ddof=1) / math.sqrt(2 * len(xs)):,.0f}); proved sd <= {math.sqrt(55040982752412):,.0f}")

print("\n## final bound from the v2.log term values (rounded up on 1e-12)")
terms = dict(rho0=0.003279282600, rho1=0.000000001500, rho2=0.008561429385, pi3=0.119194000000, T4in=0.089525291961,
             T4ex=0.000000000001, T5in_E=0.001466622266, T5in_pi=0.229019266418, T5ex=0.000441711531, TTin=0.000000000001,
             TTex=0.000000000001, delta=0.000000000001)
from fractions import Fraction as Fr
Bsum = sum(Fr(str(v)) for v in terms.values())
print(f"sum of terms = {float(Bsum):.12f} (v2.log B <= 0.451487606)")
lb = log2(float(Bsum))
print(f"log2 B^256 = {256 * lb:.4f}; smallest N with B^N <= 2^-128: {math.ceil(128 / -lb)}")
q = 2**32 - 99
e_pow = 6419200 * math.exp(-128); e_Z = 94 / q**4; e_F = 2.0**-141
tot = 2.0 ** (256 * lb) + e_pow + e_Z + e_F
print(f"eps_pow = 2^{log2(e_pow):.4f}; eps_Z = 2^{log2(e_Z):.5f}; total = 2^{log2(tot):.6f} (< 2^-121.4454: {log2(tot) < -121.4454})")
print("spot recomputation of derived constants from v2.log inputs:")
g8, g7, g5 = (float(b.g_rows(k)) for k in (8, 7, 5))
E4, cap4, eps4 = 24558997.5, 776026197, 0.000157056
a4 = g8 * (1 - 31 * E4 / cap4); p4 = a4 - eps4; rbar = (a4 + 1 - g8) / p4
print(f"  a_4 = {a4:.9f}, p_4 = {p4:.9f}, rbar_4 = {rbar:.9f}, T_4ex = e^{-4096 * p4:.2f}")
E5, cap5, th5 = 45049062.5, 1603011704, 0.126110
x5 = g7 * (1 - 31 * E5 / cap5); p5 = x5 - th5
print(f"  x_5 = {x5:.9f}, p_5min = {p5:.9f}, T_5ex = {math.exp(-4096 * p5):.6e}, T_5in_pi = {(rbar * 0.017913084 + 0.003845529) / th5:.9f}")
xT, capT = 36098785, 1135350370
print(f"  T accept bound g_5(1 - 31 x_T/cap_T) = {g5 * (1 - 31 * xT / capT):.6f}; T_Tex = e^{-4096 * g5 * (1 - 31 * xT / capT):.2f}")
print(f"  E*_4 parts: 9,805,824 + 12,446,784.234 + 43,008 + 28,672 + 1,182,209.2 + 192,871 + 37,656 + 254,883 + 567,090 = "
      f"{9805824 + 12446784.234 + 43008 + 28672 + 1210582240 / 1024 + 192871 + 37656 + 254883 + 567090:,.1f}")

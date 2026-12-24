#!/usr/bin/env python3
"""Spot check of the V2 retry-chain rows that read the constants recomputed here (eps, g_k, even, odd, pi_3).

Inputs: my recomputed eps(E*_4) bound, g_k, even and odd(cap_L4) from constants.log and pi/; V2's printed
parameters (E*_4, E*_5, theta_5, tail_5, T_4in) from v2.log. Exact Fractions with Decimal exp. A check of the
assembly, not of the parameter search. Run: python3 -I chain_spot.py > chain_spot.log
"""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F

getcontext().prec = 50
g = {k: (1 - F(1, 2**79)) * (1 - F(91, 100000)) ** k for k in (8, 7, 5)}
eps = F(157055593, 10**12) + F(1, 10**12)      # constants.log, rounded up
even = F(1791308388, 10**11) + F(1, 10**11)    # pi/pi5shell.log, rounded up
odd = F(3845529, 10**9)                        # pi/odd.log, grid 160
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "pi"))
from gen_inputs import digit_law  # noqa: E402
# E*_4 = mu_U + mu_F + Bin_4 + 28,672 + D/1024 + (delta_F + delta_t + s + q), E*_5 = mu_5(cap_L4) + delta_5 (V2 Lemma 5.4, 7.4)
ef = {b: sum(sum(F(v * v) * p for v, p in digit_law(b, n, k).items()) for k in range(n)) for b, n in ((32, 7), (64, 6))}
e2 = {b: F(sum(v * v for v in range(-b // 2, b // 2)), b) for b in (32, 64)}
D = 31 * 392 * F(85, 4) * 4688
E4 = 512 * 224 * e2[32] + 108 * 224 * ef[32] + 192 * 224 + F(512 * 224, 4) + D / 1024 + 192871 + 37656 + 254883 + 567090
E5 = 256 * 224 * e2[64] + F(256 * 224, 4) + 64 * 224 * ef[64] + F(2 * 776026197, 4096) + 572607
th5 = F(126110, 10**6)
print(f"E*_4 = {float(E4):.6f}, E*_5 = {float(E5):.6f} (field digit laws from pi/gen_inputs.py)")
cap4, cap5 = 776026197, 1603011704
a4 = g[8] * (1 - 31 * E4 / cap4)
p4 = a4 - eps
rbar = (a4 + 1 - g[8]) / p4
x5 = g[7] * (1 - 31 * E5 / cap5)
p5 = x5 - th5
t5pi = (rbar * even + odd) / th5
T5ex = (-4096 * Dec(p5.numerator) / Dec(p5.denominator)).exp()
for name, v in (("a_4", a4), ("p_4", p4), ("rbar_4", rbar), ("x_5", x5), ("p_5min", p5), ("T_5in range state", t5pi)):
    print(f"{name:18s} {float(v):.12f}")
print(f"{'T_5ex':18s} {T5ex:.12f}")
print("v2.log: a_4 0.018801711; p_4 0.018644655; rbar_4 1.397642700; x_5 0.127995951; p_5min 0.001885951; T5in_pi 0.229019266418; T5ex 0.000441711531")

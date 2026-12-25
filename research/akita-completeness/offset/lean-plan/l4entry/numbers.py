#!/usr/bin/env python3
"""The rational constants of L4Entry.lean's numeric section, and their slack.

Usage: python3 -I numbers.py
"""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import isqrt, factorial
from pathlib import Path

getcontext().prec = 80
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "budget"))
import budget as b  # noqa: E402


def dec(x, n=20):
    x = F(x)
    return str((Decimal(x.numerator) / Decimal(x.denominator)).quantize(Decimal(10) ** -n))


def up(x, n):
    x = F(x)
    g = 10**n
    return F(-((-x.numerator * g) // x.denominator), g)


def down(x, n):
    x = F(x)
    g = 10**n
    return F((x.numerator * g) // x.denominator, g)


def sqrt_up(v, n=9):
    v = F(v)
    g = 10**n
    s = F(isqrt(v.numerator * g * g // v.denominator) + 1, g)
    assert s * s >= v
    return s


D = 128
WL, PW = b.logical_weights(), b.packed_weights()
s2 = F(85, 4)
pis = sorted(b.PI, reverse=True)
ez2 = 30 * 256 * sum(pis[:56])
s_k = [sum(PW[x] * b.PI[(k - x) % D] for x in range(D)) for k in range(D)]
Sd2 = sum((WL[k] * s_k[k]) ** 2 for k in range(D))
mf, vf, _ = b.field_stats(32, 7)

ez2_0, w_0, sd2_0 = up(ez2, 7), up(b.WSTAR, 13), up(Sd2, 6)
EQ_exact = b.WSTAR * (262528 + 229376 * (ez2 / 65536 + F(1, 4)) + 43008)
EQ_in = w_0 * (262528 + 229376 * (ez2_0 / 65536 + F(1, 4)) + 43008)
EQ0 = up(EQ_in, 7)
k_in = 4688 * 2996656 + 38304 * sd2_0
k0 = up(k_in, 4)
print("ez2_0", dec(ez2_0, 7), "W_0", dec(w_0, 13), "Sd2_0", dec(sd2_0, 6))
print("EQ exact", dec(EQ_exact, 10), "EQ from inputs", dec(EQ_in, 10), "EQ0", dec(EQ0, 7))
print("kappa exact", dec(4688 * 2996656 + 38304 * Sd2, 6), "k0", dec(k0, 4))
Dc, W1, W2 = 1210582240, 114688, 212992
r1 = sqrt_up(W1 * (Dc + EQ0))
r2 = sqrt_up(2 * s2 * s2 * k0)
r3 = sqrt_up(4 * (5 * (s2 * (38440 * EQ0))))
print("r1", dec(r1, 9), "r2", dec(r2, 9), "r3", dec(r3, 9))
Vt0 = 2 * ((Dc + EQ0) / 1024 + r1 / 32 + F(W1, 4))
VX0 = (r2 + r3) ** 2
VF = 108 * 416 * vf
V0 = up(F(23529, 4) * W2 + VF, 4)
M0 = up(2 * (1540 - mf), 8)
print("V0", dec(V0, 4), "M0", dec(M0, 8), "muF", 108 * 224 * mf)
dF, dt, sX, sQ = 192871, 37656, 254883, 567090
x0 = F(dF * dF) / (2 * (V0 + M0 * dF / 3))
f0 = down(x0 - 6, 12)
e0 = F(2718281828459, 10**12)
assert e0 <= sum(F(1, factorial(i)) for i in range(18))
lower = e0**6 * sum(f0**i / factorial(i) for i in range(14))
cF = up(1 / lower, 15)
assert 1 <= cF * lower
print("x0", dec(x0, 15), "f0", dec(f0, 12), "cF", dec(cF, 15))
tv = F(42240 * 99, 2**32)
parts = [cF, Vt0 / (Vt0 + dt * dt), VX0 / (VX0 + (1024 * sX) ** 2), EQ0 / (1024 * sQ)]
tot = sum(parts) + tv
print("parts", [dec(p, 15) for p in parts], "tv", dec(tv, 15))
print("total", dec(tot, 18), "slack", dec(F(89525291961, 10**12) - tot, 18))
e4 = F(171, 2) * W1 + 108 * 224 * mf + 43008 + F(W1, 4) + F(Dc, 1024) + dF + dt + sX + sQ
print("e4", e4, dec(e4, 9))
# paper-rounded inputs
ez2_p, w_p, sd2_p = F(10574444, 100), F(54407603, 10**6), F(12243293, 10)
EQp = up(w_p * (262528 + 229376 * (ez2_p / 65536 + F(1, 4)) + 43008), 4)
kp = 4688 * 2996656 + 38304 * sd2_p
print("paper-rounded: EQp", dec(EQp, 4), "kp", dec(kp, 4))

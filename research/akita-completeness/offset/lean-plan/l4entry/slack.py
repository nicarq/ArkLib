#!/usr/bin/env python3
"""Slack of T_4in against 0.089525291961 with the inputs L4Entry.lean uses.

Usage: python3 -I slack.py
"""
import sys
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal, getcontext

getcontext().prec = 60
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "budget"))
import budget as b  # noqa: E402

D = 128
WL = b.logical_weights()
PW = b.packed_weights()
s2 = F(85, 4)


def dec(x, n=20):
    x = F(x)
    return str((Decimal(x.numerator) / Decimal(x.denominator)).quantize(Decimal(10) ** -n))


def parts(ez2, wstar, Sd2, VLF, MLF, tailF=None, grid=10**12):
    def sq(v):
        v = F(v)
        from math import isqrt
        s = F(isqrt(v.numerator * grid * grid // v.denominator) + 1, grid)
        assert s * s >= v
        return s
    Dm = 31 * 392 * s2 * 4688
    EQ = wstar * (4688 * 56 + 1024 * 224 * (ez2 / 65536 + F(1, 4)) + 192 * 224)
    EK1 = 62 * 22568 + 4 * 416 * 960
    kG = 4688 * EK1 + (42992 - 4688) * Sd2
    var_xi = 2 * s2 * s2 * kG
    ET2 = s2 * 192200 * EQ
    sdX = sq(var_xi) + 2 * sq(ET2)
    VX = sdX * sdX
    Ez = Dm + EQ
    Vt = 2 * (Ez / 1024 + sq(114688 * Ez) / 32 + F(114688, 4))
    dF, dt, s, q = 192871, 37656, 254883, 567090
    x = F(dF * dF) / (2 * (VLF + MLF * F(dF) / 3))
    if tailF is None:
        tailF = b.exp_hi(-x)
    tv = F(42240 * 99, 2**32)
    p = dict(tv=tv, fresh=tailF, top=Vt / (Vt + dt * dt), X=VX / (VX + (1024 * s) ** 2), Q=EQ / (1024 * q))
    base = 114688 * F(171, 2) + 108 * 224 * F(2209760664406, 4294967197) + 43008 + 28672 + Dm / 1024
    return p, sum(p.values()), base + dF + dt + s + q, dict(EQ=EQ, kG=kG, var_xi=var_xi, ET2=ET2, VX=VX, Vt=Vt, x=x, Ez=Ez)


pis = sorted(b.PI, reverse=True)
ez2 = 30 * 256 * sum(pis[:56])
s_k = [sum(PW[x] * b.PI[(k - x) % D] for x in range(D)) for k in range(D)]
Sd2 = sum((WL[k] * s_k[k]) ** 2 for k in range(D))
mf, vf, laws = b.field_stats(32, 7)
VLF = 212992 * F(23529, 4) + 108 * 416 * vf
MLF = max(F(341), 2 * (1540 - mf))
print("exact VLF", dec(VLF, 6), "MLF", dec(MLF, 9))
p, tot, e4, aux = parts(ez2, b.WSTAR, Sd2, VLF, MLF)
print("exact inputs:", {k: dec(v, 15) for k, v in p.items()}, "total", dec(tot, 18), "E4*", dec(e4, 9), e4)
for k, v in aux.items():
    print("  ", k, dec(v, 12))
TARGET = F(89525291961, 10**12)
print("slack exact", dec(TARGET - tot, 18))
for (e, w, sd, v, m, g) in [
    (F(10574444, 100), F(54407603, 10**6), F(12243293, 10), 2838639496, 2051, 10**12),
    (F(105744439823, 10**6), F(544076026541, 10**10), F(1224329299221, 10**6), 2838639496, 2051, 10**12),
    (F(105744439823, 10**6), F(544076026541, 10**10), F(1224329299221, 10**6), 2838639496, 2051, 10**6),
    (F(105744439823, 10**6), F(544076026541, 10**10), F(1224329299221, 10**6), 2838639496, 2051, 10**3),
]:
    p, tot, e4, aux = parts(e, w, sd, v, m, grid=g)
    print("rounded inputs", dec(e, 6), dec(w, 10), dec(sd, 6), v, m, g, "total", dec(tot, 18), "slack", dec(TARGET - tot, 18),
          "x", dec(aux["x"], 15), "fresh", dec(p["fresh"], 15))

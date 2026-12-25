#!/usr/bin/env python3
"""Exact rational replay of the Lean certificate `PsiQ` of TopRows.lean (slice 2).

Prints, for h = 0.043, 0.046, 0.047, the rational bound that the Lean file evaluates, the literals
used there, and the mkparams.py value of Psi for comparison. Run: python3 -I psi_cert.py
"""
import sys
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "budget"))
import budget as b  # noqa: E402

GRID = 2 ** 80


def rnd(x):
    x = F(x)
    return F(-((-x.numerator * GRID) // x.denominator), GRID)


def t8(y):
    return (1 + y + y**2 / 2 + y**3 / 6 + y**4 / 24 + y**5 / 120 + y**6 / 720 + y**7 / 5040
            + y**8 * 9 / (40320 * 8))


def exp_u(x):
    assert 0 <= x <= 16
    return t8(F(x) / 16) ** 16


def kappa(fx, a, kk):
    return 256 * (1 - F(kk, a)) * len(fx) + max(F(0), F(kk, a) - F(31, 126)) * 14336


def w_q(bq):
    return sum(comb(a, kk) * exp_u(rnd(bq * kappa(fx, a, kk))) for fx, a, kk, _ in b.CYL) / 2**98


def cert(h):
    bq = rnd((exp_u(128 * h * h) - 1) / 256)
    gq = bq * 31 / 126
    eq = rnd(112 * gq + 208 * gq * gq)
    xq = 2 * ((gq + 2 * gq * gq) / 32768) * 26664960
    assert xq < 1
    r = F(isqrt(10**48 * (1 - xq).denominator // (1 - xq).numerator) + 2, 10**24)
    assert r * r * (1 - xq) >= 1
    val = w_q(bq) ** 2 * exp_u(eq) * r
    return bq, r, val, xq


if __name__ == "__main__":
    for n in (43, 46, 47):
        h = F(n, 1000)
        bq, r, val, xq = cert(h)
        lit = F(-((-val.numerator * 10**6) // val.denominator), 10**6)
        print(f"h={n}/1000 bq={bq.numerator}/{bq.denominator} r={r.numerator}/{r.denominator} x={float(xq):.6f} "
              f"PsiQ={float(val):.9f} literal={lit}")

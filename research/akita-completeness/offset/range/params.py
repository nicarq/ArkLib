#!/usr/bin/env python3
"""Rational enclosures for tail.c: every number written is an upper bound, as a hex double.

Usage: python3 params.py OUT  ->  OUT/params_l3.txt, OUT/params_l5.txt
Per-coefficient bound used by tail.c, for a coefficient z = sum of independent Rademacher
terms with squared-weight sum V given the supports (signs independent of ranks, stream.rs:10):
  Pr[z >= x | supp] <= c* Pfbar(x / sqrt V)                    (Bentkus-Dzindzalieta 2015, Thm 1.1)
  Pfbar(x/sqrt v) e^{-lam v} <= K(x, lam)  for all v > 0
so Pr[z >= x] <= c* K(x, lam) E_supp[e^{lam V}] for every lam > 0.
K: g(v) = ln Pfbar(x/sqrt v) - lam v is concave (ln Pfbar concave nonincreasing, x/sqrt v convex).
For v1 < v2 with g'(v1) >= 0 >= g'(v2), sup g <= g(v1) + g'(v1)(v2 - v1). The signs and g'(v1)
use the hazard bounds y/(1 - y^-2 + 3y^-4) <= phi/Pfbar <= y/(1 - y^-2), and
Pfbar(y) <= phi(y)(1/y - 1/y^3 + 3/y^5), all rational in v once y^2 = x^2/v.
"""
import math
import sys
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "budget"))
import budget as b  # noqa: E402

PI_LO = F(314159265358979, 10**14)
PI_HI = F(314159265358980, 10**14)


def up(v):
    v = F(v)
    f = float(v)
    if F(f) < v:
        f = math.nextafter(f, math.inf)
    assert F(f) >= v
    return f.hex()


def sqrt_lo(v):
    v = F(v)
    s = F(isqrt(v.numerator * 10**30 // v.denominator), 10**15)
    assert s * s <= v
    return s


def sqrt_hi(v):
    v = F(v)
    s = F(isqrt(v.numerator * 10**30 // v.denominator) + 1, 10**15)
    assert s * s >= v
    return s


def exp_hi(x):
    return b.exp_enc(F(x))[1]


def c_star_hi():
    """c* = 1/(4 Pfbar(sqrt 2)) = 1/(2 erfc 1); erf 1 = (2/sqrt pi) sum (-1)^n / (n! (2n+1))."""
    s = F(0)
    for n in range(0, 41):
        s += F((-1) ** n, math.factorial(n) * (2 * n + 1))
    assert 40 % 2 == 0
    erf_hi = 2 * s / sqrt_lo(PI_LO)
    return 1 / (2 * (1 - erf_hi))


def k_hi(x, lam):
    x, lam = F(x), F(lam)

    def dlo(v):
        w = F(v) / (x * x)
        return x * x / (2 * F(v) ** 2 * (1 - w + 3 * w * w)) - lam

    def dhi(v):
        w = F(v) / (x * x)
        return x * x / (2 * F(v) ** 2 * (1 - w)) - lam

    def last_true(pred, lo, hi):
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if pred(mid) else (lo, mid)
        return lo

    top = int(x * x) // 2
    v1 = last_true(lambda v: dlo(v) >= 0, 1, top)
    v2 = last_true(lambda v: dhi(v) > 0, 1, top) + 1
    assert dlo(v1) >= 0 >= dhi(v2) and v1 < v2 < top
    v1, v2 = F(v1), F(v2)
    w1 = v1 / (x * x)
    dhi1 = dhi(v1)
    pfbar = exp_hi(-x * x / (2 * v1)) / sqrt_lo(2 * PI_LO) * (sqrt_hi(v1) / x) * (1 - w1 + 3 * w1 * w1)
    return pfbar * exp_hi(-lam * v1 + dhi1 * (v2 - v1))


def k_mills(x, lam):
    """Earlier closed form (Mills ratio and AM-GM), kept for the comparison line."""
    v0 = F(round((1 + math.sqrt(1 + 8 * float(lam) * x * x)) / (4 * float(lam))))
    pre = sqrt_hi(v0) * exp_hi(F(-1, 2)) / (x * sqrt_lo(2 * PI_LO))
    return pre * exp_hi(-x * sqrt_lo(2 * lam - 1 / v0))


def write(path, lams, xs, amax, extra):
    cs = c_star_hi()
    lines = [f"cstar {up(cs)}", f"nlam {len(lams)}", f"amax {amax}", f"nx {len(xs)} x0 {xs[0]}"]
    for lam in lams:
        lines.append("lam " + " ".join(up(exp_hi(lam * a * a)) for a in range(amax + 1)))
    for x in xs:
        lines.append("K " + " ".join(up(k_hi(x, lam)) for lam in lams))
    lines += extra
    Path(path).write_text("\n".join(lines) + "\n")
    return cs


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    l3_lams = [F(k, 10**4) for k in (6, 7, 8, 9, 10, 11, 12, 13, 14, 16)]
    cyl = [f"cyl {len(b.CYL)}"]
    for fx, a, kk, w in b.CYL:
        cyl.append(f"c {a} {kk} {up(w)} {up(F(1, comb(a, kk)))} {len(fx)} " + " ".join(str(f) for f in fx))
    cs = write(out / "params_l3.txt", l3_lams, list(range(481, 545)), 16, cyl)
    l5_lams = [F(k, 10**5) for k in (8, 10, 12, 14, 16, 19, 22, 26, 30, 35)]
    write(out / "params_l5.txt", l5_lams, list(range(1985, 2113)), 64, [f"invC {up(F(1, comb(128, 31)))}"])
    print(f"c* <= {float(cs):.6f} (Bentkus-Dzindzalieta optimal constant 3.178...)")
    for x, lam in ((496, F(1, 1000)), (529, F(11, 10**4)), (2016, F(14, 10**5))):
        print(f"K({x}, {float(lam)}) <= {float(k_hi(x, lam)):.4e} (Mills closed form {float(k_mills(x, lam)):.4e})")


if __name__ == "__main__":
    main()

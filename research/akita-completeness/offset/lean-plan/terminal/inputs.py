"""Exact inputs of the terminal rows (completeness.md 7.9, completeness-v2.md 7.4, 7.6, 7.7)."""
import sys
from fractions import Fraction as F
from math import isqrt

sys.path.insert(0, sys.argv[1])
import budget as b

Q = 2**32 - 99
lo, hi = b.field_range(64, 6)
n, s1, s2 = b.digit_moments(lo, hi, 64, 6)
assert n == Q
mf, vf, laws = b.field_stats(64, 6)
fmax = sum(max(v * v for v in law) for law in laws)
print("field range", lo, hi)
print("S1 = sum f =", s1)
print("S2 = sum f^2 =", s2)
print("fmax (sum of per-digit maxima) =", fmax, [max(v * v for v in law) for law in laws])
print("E f =", float(mf), "Var f =", float(vf), "2(fmax - Ef) =", float(2 * (fmax - mf)))
e2, v2 = b.uniform_digit(64)
print("E l^2 =", e2, "Var l^2 =", v2, float(v2))
print("sum l^2 =", sum(l * l for l in range(-32, 32)), "sum l^4 =", sum(l**4 for l in range(-32, 32)))


def stage(polys, rings, cap, name):
    w1, w2 = 224, 416
    mean = polys * w1 * e2 + F(polys * w1, 4) + rings * w1 * mf + F(2 * cap, 4096)
    print(name, "mean =", float(mean), "field var part =", float(rings * w2 * vf))
    return mean


mT = stage(128, 63, 1603011704, "T")
m5 = stage(256, 64, 776026197, "L5")
print("x_T - m* =", float(36098785 - mT), " E*_5 = mu_5 + 572607 =", float(m5 + 572607))


def var_check(polys, rings, cap, target, name, digits=12):
    """Rational form of the variance bound used in Terminal.lean:
    s^2 W2 + (s/64)(lam W2 + 4 cap/lam) + 4 cap/4096 + rings*416*Var f <= target,
    with s = rv + 1/2, rv^2 >= Var l^2 and lam > 0 rational."""
    from decimal import Decimal, getcontext, ROUND_CEILING
    getcontext().prec = 60
    W2 = polys * 416
    rv = F(int((Decimal(373737) / 4).sqrt() * 10**digits) + 1, 10**digits)
    assert rv * rv >= v2
    lam = F(int((Decimal(4 * cap) / W2).sqrt() * 10**6), 10**6)
    s = rv + F(1, 2)
    R = s * s * W2 + s / 64 * (lam * W2 + F(4 * cap) / lam) + F(4 * cap, 4096)
    tot = R + rings * 416 * vf
    print(name, "rv =", rv, "lam =", lam, "total =", float(tot), "target - total =", float(target - tot))
    assert tot <= target
    mresp = 2 * (1024 - e2) + 2 * (2 * F(isqrt(cap) + 1) / 64 + 1)
    print(name, "response unit bound <=", float(mresp), "field unit bound =", float(2 * (fmax - mf)))


var_check(128, 63, 1603011704, 17413516453, "T")
var_check(256, 64, 776026197, 22595696813, "L5")

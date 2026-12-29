from fractions import Fraction as F
from math import ceil

from plainprice import B, leading, rates, residual
from signtier import root

assert __debug__
s = F(".2326")
c = F(".00223")
d = 1 / s - 1
l = F("23.5")
f = F("3.05")
h = F(".335")


def bound(v):
    assert all(b >= s and z >= 0 for b, z in rates)
    assert 15 <= v <= 31
    extra = c * (v / s - 64)
    eta = c * (64 + (d * d - 1) * v)
    g = f + d * h
    assert extra >= 0
    a = l * (1 + extra)
    gap = a - g
    assert gap > 0
    return a + l * h * eta / gap


def arcs():
    vals = []
    for k in range(32):
        r = F(22, 7) * min(k, 32 - k) / 32
        b = r - r**3 / 6 + r**5 / 120
        den = F("3.14159") / 32 - F(22, 7) ** 3 / (32**3 * 6)
        h = min(F(k), F(k, 2) + b / (2 * den))
        vals.append(h + F(".16") * max(0, 16 * s - h))
    from itertools import combinations_with_replacement

    u = max(
        sum(vals[i] for i in a)
        for a in combinations_with_replacement(range(32), 4)
        if sum(a) == 31
    )
    print(float(u))
    return u


if __name__ == "__main__":
    v = arcs()
    assert v / s * c - 64 * c >= 0
    print(float(bound(v)))
    assert F(".00188") / c >= F(".84")
    for w in [v, 29, 26, 23, 20, 18, 16]:
        lam = F(ceil(100 * bound(w)), 100)
        out = []
        for j in [77, 86, 92, 98, 105]:
            t = F(j, 1000)
            tr = 229 + 2 * d * h
            f2 = 158 + 4 * d * f * h + 2 * d * d * h * h
            assert f + d * h < 5
            y = leading(t, lam) + 12 * t + B * t * tr + residual(t, 5) * f2
            out.append(ceil(y * 100) / 100)
        print(float(w), float(lam), *out, flush=True)


def shift(t, u):
    from projection import lg

    m = 2 * B * t
    q = 1 - m * f
    omega = 64 * c * h
    gap = 1 - m * l * (1 - 64 * F(".00188")) - m * m * l * omega / q
    if gap <= 0:
        return None
    r = 31 * h
    cost = 12 * t + B * t * 229 + residual(t, 5) * 158 + lg(1 / gap)
    val = cost + t * r / q + t * l / gap * (root(u) + m * root(omega * r) / q) ** 2
    return ceil(100 * val) / 100


if __name__ == "__main__":
    for u in [F(0), F(".1"), F(".25"), F(".5"), F(1), F("1.5"), 31 * c * arcs()]:
        print(float(u), *[shift(F(j, 1000), u) for j in [77, 86]])

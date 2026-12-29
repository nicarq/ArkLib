from fractions import Fraction as F
from functools import cache
from math import ceil, floor

from dualcert import adj
from projection import lg
from signtier import root, upper

assert __debug__
T = F(".105")
Y = F("52")
CUT = 1140
K = F(".00125")
C = F(".0024")
D = F(".24")
FMAX = F("3.05")
profiles = {1: (273, 194, 55), 2: (229, 158, 42)}
activities = [F(i, 1000) for i in range(180, 331, 5)]
den = 10**35


def expup(x):
    return F(ceil(den * upper(F(ceil(x * 10**7), 10**7))), den)


def projection():
    a = F(".235")
    p = a / (1 + a)
    g = adj(a) + (p / 2 + F(1, 1230)) * CUT + p * (1 - 3 * p) * K * CUT**2 / 24
    assert 1 - F(22, 7) ** 2 / 2048 > F(".995")
    assert g + 108 + lg(F(32)) < F(".995") * CUT * Y / root(CUT * Y)


@cache
def price(n, y, a, x):
    tr, f2, v = profiles[n]
    w = 2 * F(".283") * FMAX * T
    heat = f2 * (lg(1 / (1 - w)) - w) / (2 * FMAX**2)
    p = a / (1 + a)
    lo = max(0, p * (1 - (C * y + 6 * T * D) / 40))
    hi = 1 / (4 * (1 - a * a)) + F(2, 1230)
    slope = (
        T * FMAX * ((hi - lo) ** 2 / 4 + F(".0315") * ((hi + lo) / 2) ** 2) / (1 - w)
    )
    return (
        heat
        + adj(a)
        + (p / 2 + F(1, 1230)) * (x + 2 * T * tr)
        + p * (1 - 3 * p) * (K * x * x + 12 * T * x * D + 12 * T * T * v) / 24
        + slope * x
    )


@cache
def binends(n, x, y):
    a = min(activities, key=lambda a: price(n, y, a, F(x + y, 2)))
    return price(n, y, a, x), price(n, y, a, y)


def cost(n, lam):
    u = 4 * T * lam
    h = u * Y / 4
    a = binends(n, CUT, CUT)[0]
    tail = expup(a - CUT * Y / root(CUT * Y) + h) * (1 + 2 * root(F(22, 7) * h))
    out = 0
    step = 20
    for x in range(0, CUT, step):
        y = x + step
        b, c = binends(n, x, y)
        out += step * (expup(b - x / u) + expup(c - y / u)) / (2 * u)
    return F(ceil(100 * lg(out + tail)), 100)


if __name__ == "__main__":
    projection()
    assert 2 * F(".2625") * T * 18 < 1
    for m, threshold in [(1, 133000), (2, 104000)]:
        u = F(224 * (threshold + 512 * 56 * m), 10**6)
        assert F(".2625") * T * u < 1
        print("low", m, threshold, float(lg(1 / (1 - F(".2625") * T * u))))

    for n in [2, 1]:
        for l in [18, 19, 20, 20.5, 21, 21.5, 22, 22.5, 23, 23.5, 24, 25, 26]:
            val = cost(n, F(l))
            print(n, l, float(val), floor((16 - val) / T), flush=True)

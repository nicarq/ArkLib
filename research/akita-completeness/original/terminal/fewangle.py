from fractions import Fraction as F
from functools import cache
from math import ceil

from fewplane import (
    CUT,
    FMAX,
    C,
    D,
    K,
    activities,
    adj,
    expup,
    lg,
    profiles,
    root,
    upper,
)
from law import exp

assert __debug__
Y = 51
J = F(".015")
pi = F(22, 7)


def gamma(a):
    return F("1.3") if a <= F(".26") else F(".9")


def verify():
    for a in [F(".26"), F(".33")]:
        b = gamma(a)
        for i in range(280, 1100):
            x = F(i, 100)
            y = x + F(1, 100)
            u = (exp(y, True) + upper(-y)) / 2
            assert max(F(1), (1 + a * u) ** 2 / (u * (1 + a) ** 2)) <= exp(
                (x - b) ** 2 / 10, False
            )
        assert (F("11") - b) ** 2 / 10 >= F("11") - 2
        assert (1 + a * exp(F("11"), True)) ** 2 < (1 + a) ** 2 * exp(F(20), False)
        assert (exp(F("2.8"), True) + upper(F("-2.8"))) * a * a < 2
    for a in activities:
        p = a / (1 + a)
        a1 = 126 * a / (123 * (1 + a) ** 3)
        p1 = a1 / (1 + a1)
        assert p1 <= p <= F(1, 4) and 15 * p1 - 30 * p1 * p1 >= 1
        assert max(0, 3 * (p + p1) - 1) * (C * CUT + 12 * F(".105") * D) <= 24 * F(
            ".05"
        )


@cache
def angular(x):
    term = acc = F(1)
    for i in range(1, 24):
        term *= x * x / (4 * i * i)
        acc += term
    assert x < 5
    return F(ceil(10**16 * (acc + term) / exp(x, False)), 10**16)


def penalty(a, b):
    p = a / (1 + a)
    a1 = 126 * a / (123 * (1 + a) ** 3)
    p1 = a1 / (1 + a1)
    return J * (p / 2 + F(".45") * (p - p1)) * b / 2


def quartic(a):
    p = a / (1 + a)
    return p * (1 - 3 * p) / 24 + 1 / (1230 * 16 * gamma(a) ** 2)


def projection():
    a = F(".235")
    p = a / (1 + a)
    g = adj(a) + p * CUT / 2 + quartic(a) * K * CUT**2
    r = root(F(CUT * Y))
    frac = angular(penalty(a, CUT)) * 6 * pi * root(r) / 5
    assert g + 108 + lg(frac) < F(CUT * Y) / r


@cache
def price(n, y, a, x, t):
    tr, f2, v = profiles[n]
    w = 2 * F(".283") * FMAX * t
    heat = f2 * (lg(1 / (1 - w)) - w) / (2 * FMAX**2)
    p = a / (1 + a)
    lo = max(0, p * (1 - (C * y + 6 * t * D) / 40))
    hi = 1 / (4 * (1 - a * a)) + F(2, 1230)
    slope = (
        t * FMAX * ((hi - lo) ** 2 / 4 + F(".0315") * ((hi + lo) / 2) ** 2) / (1 - w)
    )
    return (
        heat
        + adj(a)
        + p * (x + 2 * t * tr) / 2
        + quartic(a) * (K * x * x + 12 * t * x * D + 12 * t * t * v)
        + slope * x
    )


@cache
def ends(n, x, y, t):
    a = min(activities, key=lambda a: price(n, y, a, F(x + y, 2), t))

    def val(b):
        return price(n, y, a, b, t), angular(penalty(a, b))

    return val(x), val(y)


def cost(n, lam, t):
    u = 4 * t * lam
    h = u * Y / 4
    a, d = ends(n, CUT, CUT, t)[0]
    tail = expup(a - F(CUT * Y) / root(F(CUT * Y)) + h) * (1 + 2 * root(pi * h)) * d
    out = 0
    step = 20
    for x in range(0, CUT, step):
        y = x + step
        (b, q), (c, w) = ends(n, x, y, t)
        out += step * (q * expup(b - x / u) + w * expup(c - y / u)) / (2 * u)
    return F(ceil(100 * lg(out + tail)), 100)


if __name__ == "__main__":
    verify()
    projection()
    for n in [2, 1]:
        for l in [18, 19, 20, 20.5, 21, 21.5, 22, 22.5, 23, 23.5, 24, 25, 26]:
            print(
                n,
                l,
                *[float(cost(n, F(l), F(j, 1000))) for j in [77, 86, 92, 98, 102, 105]],
                flush=True,
            )

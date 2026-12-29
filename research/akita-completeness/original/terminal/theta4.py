from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, floor

from dirprice import (
    bounds,
    caps,
    four,
    grades,
    levels,
    lg,
    lower,
    power,
    price,
    product,
    spectrum,
)
from law import exp
from thetaenum import counts

assert __debug__
p = F(".38")
r = F(".391")
pi = F("3.14159")


def checkcos():
    for j in range(316):
        x = F(j, 100)
        c = sum((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(11))
        y = 2 * F("3.14160") - x
        assert 1 / exp(r * x * x / 2, True) + 1 / exp(
            r * y * y / 2, True
        ) > 1 - p + p * c + F(2, 80000)


def down(x):
    u = lg(x) - F(1, 10**5)
    assert exp(u, True) <= x
    return u


@cache
def score(energy, t, dim=4):
    h = 1 + 4 * r * t * dim
    s = 2 * pi * pi * r
    assert s > h
    a = 2 / (exp(s, False) - 1)
    b = 2 / (exp(s / h, False) - 1)
    slope = (b - a) / down(h)
    assert slope < F(1, 2)
    d = 2 * r * t * F(energy, dim)
    det = F(128 * dim**2, energy) * (down(1 + d) + 3 * down(1 + 2 * d)) / 4
    return 11 * (
        (F(1, 2) - slope) * det - 128 * a - lg(1 / (2**98 * p**31 * (1 - p) ** 97))
    )


def threshold(e, x, dim=4):
    return max(
        floor((score(e, t, dim) - x - 22) / t)
        for t in [F(k, 100) for k in range(10, 26)]
    )


def replacement(x):
    b, _, data = grades[x]
    V, m = caps(x)
    D = {(1,) * (4 - i) + (2,) * i: item[0] for i, item in enumerate(data)}
    old = four(V, m, b, D)
    T = D[(1,) * 4]
    thresholds = [max(T, threshold(e, x)) for e in (28, 32, 36)] + [T]
    D[(1,) * 4] = thresholds[0]
    new = four(V, m, b, D)
    for h in product(range(1, 7), repeat=4):
        if sum(h) > 9:
            continue
        k = lower(h, b)
        y = D.get(tuple(sorted(h)), 0) if sum(h) > 4 else 0
        cost = 0
        for i, c in enumerate((4200, 800, 16)):
            lo = max(thresholds[i + 1] + k, y)
            hi = max(thresholds[i] + k, y)
            if hi > lo:
                cost += F(c * 112**2, 4) * (power(lo) - power(hi) + F(1, 10**32))
        for i in h:
            cost *= spectrum(1)[i]
        new += cost
    return thresholds, old, ceil(new)


millions = (34, 36, 41, 55, 83, 138, 244, 423, 665, 920, 1201)


def check():
    checkcos()
    assert 8 * 128**4 < exp(F(22), False)
    for c in counts().values():
        for e, l in ((28, 4200), (32, 800), (36, 16)):
            assert sum(v for j, v in c.items() if j > e) <= l
    for x, (k, v, f), m in zip(levels, bounds, millions, strict=True):
        th, a, b = replacement(x)
        assert price(x)[6] - a + b <= m * 10**6
        print(x, th, a, b, m, flush=True)


if __name__ == "__main__":
    check()

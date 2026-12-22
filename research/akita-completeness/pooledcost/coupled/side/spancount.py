from math import comb
from fractions import Fraction as F
from functools import cache
from parity import window
from lowprofile import DENSITY, BAD, ceilq


@cache
def bound(n, s):
    return ceilq(window(n, s) * DENSITY + BAD)


@cache
def subset(u, v, n):
    a = 0 if u > v else 4 * (v - u + 1)
    b = max(0, 12 * (v - u - 3))
    assert a <= 32 and b <= 48
    return F(
        sum(
            comb(32 - a, i) * comb(48 - b, j) * (128 - 2 * i - 4 * j) ** n
            for i in range(33 - a)
            for j in range(49 - b)
        ),
        2 ** (80 - a - b) * 128**n,
    )


def bands(n):
    z = subset(1, 0, n)
    vals = {
        (u, v): subset(u, v, n)
        - subset(u + 1, v, n)
        - subset(u, v - 1, n)
        + subset(u + 1, v - 1, n)
        for u in range(8)
        for v in range(u, 8)
    }
    assert sum(vals.values()) + z == 1 and min(vals.values()) >= 0
    return z, vals


def choices():
    for k in range(16):
        assert any(16 <= (8 * k - 16 * a) % 128 <= 104 for a in range(6))


@cache
def cost(kind, u, v):
    if kind == 0:
        return max(bound(16, (s + t) % 128) for s in range(0, 128, 8) for t in (u, v))
    if kind == 1:
        return max(bound(16 - v + u, s + u) for s in range(16, 105, 8))
    return max(bound(16 - v + u, (s + u) % 128) for s in range(0, 128, 8))


def moments(n):
    choices()
    out = [[] for _ in range(3)]
    for r in range(n + 1):
        z, dist = bands(r)
        for kind in range(3):
            out[kind].append(
                z + sum(w * cost(kind, u, v) for (u, v), w in dist.items())
            )
    return out

import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
import itertools

from certificate import P, exp_up

assert __debug__
q = 2**32 - 99
eta = Q(2**32, q)
A = [
    (Q(x, 10**9), Q(y, 100))
    for x, y in [
        (0, 0),
        (1000, 141),
        (2000, 290),
        (3000, 452),
        (4000, 628),
        (4666, 753),
        (5000, 819),
        (5534, 929),
        (6000, 1029),
        (6240, 1083),
        (6500, 1142),
        (7000, 1260),
        (7500, 1385),
        (8000, 1515),
        (8500, 1652),
        (9000, 1799),
    ]
]
assert Q(1000000002, 10**9) * eta ** (236 * 128) < Q(1001, 1000)
assert 12 * 10 + 2 * 10 + 90 + 4 + 2 == 236
assert 12 + 2 + 7 + 1 + 1 == 23


def logup(x):
    assert x >= 1
    a, b = 0, 10**9
    while b - a > 1:
        k = (a + b) // 2
        if x * exp_up(Q(-k, 10**7)) <= P:
            b = k
        else:
            a = k
    assert x * exp_up(Q(-b, 10**7)) <= P
    return Q(b, 10**7)


@cache
def digit(s):
    return sum(exp_up(s * (i * i - Q(43, 2))) for i in range(-8, 8)) * Q(1, 16 * P)


def opening(s):
    x = eta**4 * digit(1680 * s) ** 32
    return logup(x + Q(81, q**4) * exp_up(240 * 9520 * s) / P)


def images(s):
    return Q(1, 1000) + Q(1888, 23) * (
        32 * logup(digit(23 * s)) + 96 * logup(digit(46 * s))
    )


def high(s, e, L):
    u = Q(21, 40) * s * L / 42325
    assert 0 < u < 1
    return (
        Q(1, 100)
        + s * (224 * 1024 * 27925 + Q(294, 5) * e * logup(1 / (1 - u)) / u) / 42325
    )


def low(s, table=A):
    for (t, x), (u, y) in itertools.pairwise(table):
        if 0 <= s <= u:
            return x + (y - x) * (s - t) / (u - t)
    raise ArithmeticError


def cost(T, e, L, w, h, p=Q(217, 4), table=A):
    t = Q(T, 10**9)
    s = p * t
    w, h = Q(w, 100), Q(h, 100)
    r = 1 - w - h
    assert r > 0
    b = 1024 * 9632 + 4816 * (1888 + 240) + 224 * 192 + 56 * 512
    return (
        w * low(s / w, table),
        h * high(s / h, e * 10**6, L * 10**6),
        r * images(s / r),
        opening(s),
        s * b - t * 1090000000,
    )


if __name__ == "__main__":
    jobs = [
        (85, 180, 800, 73, 12, 1148),
        (92, 180, 800, 73, 12, 1276),
        (94, 180, 800, 73, 12, 1314),
        (96, 180, 800, 74, 12, 1351),
        (98, 180, 800, 74, 12, 1391),
        (105, 180, 800, 73, 13, 1533),
        (115, 180, 800, 74, 13, 1746),
        (115, 160, 400, 78, 8, 1675),
        (115, 200, 1000, 72, 15, 1794),
        (115, 220, 1500, 70, 19, 1881),
    ]
    for T, e, L, w, h, C in jobs:
        z = cost(T, e, L, w, h)
        print(T, e, L, w, h, *[round(float(j), 6) for j in z], float(sum(z)), C)
        assert sum(z) <= Q(C, 100)

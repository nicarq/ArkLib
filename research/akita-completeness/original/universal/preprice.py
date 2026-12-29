import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
import itertools

from tiles import TABLE, UNIT

assert __debug__


def f(i):
    t = (i + 8) // 16
    z = (t + 8) // 16
    return (t - 16 * z) ** 2 + z * z


def hull():
    a = []
    for i in range(2185):
        x, y = i * i, max(f(i) if i <= 1911 else 0, f(-i))
        while len(a) > 1:
            (r, s), (t, u) = a[-2:]
            if (y - u) * (t - r) < (x - t) * (u - s):
                break
            a.pop()
        a.append((x, y))
    assert a[-1][1] == 128
    if a[-1][1] == a[-2][1]:
        a.pop()
    assert all(a[i][1] < a[i + 1][1] for i in range(len(a) - 1))
    for i in range(-2184, 1912):
        for (x, y), (v, w) in itertools.pairwise(a):
            assert (f(i) - y) * (v - x) <= (i * i - x) * (w - y)
    return a


P = hull()


def inverse(k, s):
    if k == 0:
        return 0
    return max(
        224 * s * x + (k - 224 * s * y) * (v - x) // (w - y)
        for (x, y), (v, w) in itertools.pairwise(P)
    )


@cache
def kernel(E, a, s):
    u = (s * 224 * 128 + 49) // 50
    vals = [
        TABLE[min(len(TABLE) - 1, (E + 49) // 50 + i)]
        for i in range(u + (s * 14336 + 49) // 50 + 1)
    ]
    prior = [
        (a * UNIT * max(0, x - 9632) ** 2) // (4 * 19040**2)
        for x in range(0, s * 14336 + 1, 50)
    ]
    prior = [0] + prior
    return [
        (inverse(max(0, 50 * i - 49), s), max(x - y for x, y in zip(vals[i:], prior)))
        for i in range(u + 1)
    ]


def price(E, a, s, L):
    return max(z - L * q // 1000 for q, z in kernel(E, a, s))


def compute(E, a, s, n):
    def w(L):
        b = price(E, a, s, L)
        return (Q(39, 40) - Q(b, UNIT) - Q(a * n * n, 4 * 9520**2)) * 10**12 / L

    lo, hi = 1, 10**7
    while hi - lo > 8:
        x, y = (2 * lo + hi) // 3, (lo + 2 * hi) // 3
        if w(x) < w(y):
            lo = x
        else:
            hi = y
    r, L = max((w(i), i) for i in range(lo, hi + 1))
    B = price(E, a, s, L)
    assert Q(B, UNIT) + Q(a * n * n, 4 * 9520**2) + Q(L * int(r), 10**12) <= Q(39, 40)
    return int(r), L, B


if __name__ == "__main__":
    for s, n, aa in [
        (1, 9520, [0] * 7),
        (2, 9520, [0] * 5),
        (2, 1776, [7, 15, 33, 45, 63, 4, 9]),
        (2, 4470, [7, 15, 1, 1, 2, 4, 9]),
    ]:
        for i, a in enumerate(aa):
            E = i * 5000
            if n == 9520 and s == 1 and E > 20000:
                E += 5000
            print(s, E, n, a, *compute(E, a, s, n))
    for s in (1, 2):
        print("floor", s, [price(E, 0, s, 0) for E in range(0, 20001, 5000)])
    assert Q(101, 100) * Q(1, 1 << 149) + Q(1, 1 << 139) + Q(39, 40) ** 4096 < Q(
        1, 1 << 138
    )

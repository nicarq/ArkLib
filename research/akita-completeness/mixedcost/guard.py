from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil
import check as c

PROFILE = (25, 8, 28, 110)
BASE = 1150
BINS = (
    3000,
    4000,
    4500,
    4816,
    5000,
    5200,
    5500,
    6000,
    6500,
    7000,
    8000,
    10000,
    12000,
    14336,
)
LIMIT = 61232
VS = 57232
GRADES = (0, 100, 150, 200)


@cache
def matrix(i, d):
    rates = c.knots(i, d)
    cuts = list(zip(c.KNOTS, rates))
    deriv = [(v - u) / (y - x) for (x, u), (y, v) in pairwise(cuts)]
    assert all(0 <= a <= b for a, b in pairwise(deriv))
    return [(x, r.denominator) for x, r in cuts if x >= BASE]


@cache
def penalty(i, d):
    values = []
    row = c.high.wall(i)
    for v in range(VS + 1):
        a, b = row[d + v]
        c0, d0 = 0, 1
        for h, w in matrix(i, d):
            z = max(v - h, 0) ** 2 - c.V
            n, t = 37 * max(0, z) ** 2, 25000 * w
            if d0 == 1 or n * d0 < c0 * t:
                c0, d0 = n, t
        if a * d0 > c0 * b:
            c0, d0 = a, b
        if v:
            s, r = values[-1]
            assert s * d0 <= r * c0
        values.append((c0, d0))
    return values


def prefix_thresholds(i):
    m = c.high.M[i]
    row = [(0, 1)] * (LIMIT + 1)
    out = []
    prev = 0
    for end in BINS:
        for x in range(prev, end + 1):
            w = m * (c.high.P[i][x] - 1)
            s = 19264 + c.high.FIX[i] + m * (x + 1) - 1
            start = bisect_right(c.high.C, 3 * w // 5)
            stop = min(len(c.high.C), (s + LIMIT + 49) // 50 + 1)
            for j in range(start, stop):
                k = 50 * j - 49 - s
                n = 5 * c.high.C[j] - 3 * w
                u, v = row[k]
                if n * v > u * w:
                    row[k] = (n, w)
        prev = end + 1
        margins = []
        for d in GRADES:
            table = penalty(i, d)
            r = 0
            guard = 4000
            for k, (n, w) in enumerate(row):
                if n == 0:
                    continue
                while r <= VS:
                    a, b = table[r]
                    if 5 * w * a >= n * b:
                        break
                    r += 1
                guard = min(guard, k - r)
            margins.append(guard)
        assert all(v >= d for v, d in zip(margins, GRADES))
        out.append(tuple(margins))
    return out


@cache
def sums(b, d):
    charges = [F() for _ in c.THRESHOLDS]
    for i in range(4):
        m = c.CAPS[i] * c.high.N[i] * c.BETA
        for x, y, a, h, z in c.lists(PROFILE):
            p = c.high.up(
                c.fourth(a, z, b, i < 2) * c.tariff(i, d, max(BASE, h)), 10**10
            )
            for j, theta in enumerate(c.THRESHOLDS):
                charges[j] += m * (y - x) * max(0, p - theta)
    ex = c.S * (c.PREFIX * 218 / F(2**289) + 512 * 2 * 7 * c.GRID[-1])
    return tuple(ceil(c.N * c.FACTOR * (v + ex)) for v in charges)


if __name__ == "__main__":
    out = []
    for i in range(4):
        out.append(prefix_thresholds(i))
        print("band", i, "knots", matrix(i, 0), flush=True)
    print(
        "each row is a ceiling on the floor-average image energy, guard for offsets 0, 100, 150, 200",
        flush=True,
    )
    for e, rows in zip(BINS, zip(*out)):
        print(e, *[min(v) for v in zip(*rows)], "all bands", rows, flush=True)
    for b, d, theta, price in [
        (4, 0, F(4, 5), 30014),
        (4, 100, F(9, 10), 54840),
        (5, 0, F(4, 5), 1895),
        (5, 100, F(9, 10), 6574),
        (5, 150, F(9, 10), 45929),
        (5, 200, F(1), 40390),
        (6, 0, F(4, 5), 1483),
        (8, 0, F(4, 5), 1466),
        (-1, 0, F(4, 5), 1464),
    ]:
        result = sums(b, d)[c.THRESHOLDS.index(theta)]
        print("fee with stronger guard", b, d, theta, result, flush=True)
        assert result == price

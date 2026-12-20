from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb
from sys import path

from incidence import bounds, maps, rank
from incidence import report as incidence_report
from lane_tests import free
from mask_law import OUTER, Q, density, exceptions
from price_openings import (
    CAP,
    SRC,
    carried,
    placements,
    profile_lists,
    quote,
    rates,
    report,
    t,
)

path.insert(0, str(SRC / "fiveactive"))
from audit import control, digits, geometry, weights
from witnesses import periods, rank_test, support


def columns():
    for kind in ("even", "odd", "twin", "both"):
        matrices = maps(kind)
        n = len(matrices[0][0])
        for i in range(n):
            s = [0] * 8
            if kind == "both":
                s[i] = 1
            else:
                s[2 * i] = int(kind != "odd")
                s[2 * i + 1] = int(kind != "even")
            z = [0] * 8
            z[0], z[4] = s[0], s[4]
            for j in (1, 2, 3):
                z[j], z[8 - j] = s[j] + s[8 - j], s[8 - j] - s[j]
            for a in range(4):
                v = [0] * 8
                for j, x in enumerate(z):
                    for b in {a, -a}:
                        v[(j + b) % 8] += x if 0 <= j + b < 8 else -x
                assert v == [m[a][i] for m in matrices]
    spaces = []
    for pair in ((0, 4), (2, 6)):
        planes = [v for i in pair for v in zip(*maps("twin")[i])]
        assert rank(planes) == 2
        for x, y, z, w in planes:
            if pair == (0, 4):
                assert y == 2 * x and z == w
            else:
                assert y == x + z and w == z - x
        spaces.append(planes)
    assert rank([v for plane in spaces for v in plane]) == 4
    assert all(bounds("even", x) == bounds("odd", x) for x in (False, True))
    print("packing, directions, twin planes and parity symmetry")


def examples():
    one = [1] + [0] * 2047
    neg = [-x for x in one]
    both = one[:]
    both[16] = 1
    dense = [[1] * 2048] + [[0] * 2048 for _ in range(4)]
    for pattern, d in (([one], 1), ([one, neg], 0), ([both], 0), (dense, 0)):
        assert rank_test(pattern) == d
    for r in range(3, 7):
        poly = [int(j in (33 * i for i in range(r))) for j in range(2048)]
        assert rank_test([poly]) == r
    assert 1 + 128 + 128**2 + 128**3 + 128**4 < Q // 2
    assert all(x * x % 19 != 2 for x in range(19))
    places = (14, 27, 50, 53)
    assert free(places) and not free((14,)) and not free((0,))
    full = one[:]
    for i in places:
        full[16 + 32 * i] = 1
    assert rank_test([full]) == 0
    assert 3 * (8**3 - 1) // 7 <= 350 < 2 * 8**3 - 4 * (8**3 - 1) // 7
    assert (
        sum(
            abs((s + 4) // 8 % 8 if (s + 4) // 8 % 8 < 4 else (s + 4) // 8 % 8 - 8) <= 1
            for s in range(64)
        )
        == 24
    )
    print(
        "joint projection of four groups with",
        *places,
        "passed",
        comb(16, 4),
        "binary tests",
    )
    print(
        "old rank controls on scalar, alternating, paired and full-table examples",
        1,
        0,
        0,
        0,
    )


def spectral():
    mu = 2 * F(99, Q) * F(85, 2)
    assert mu < F(2, 10**6)
    for i, fee in enumerate((F(1, 1000), F(1, 50), 1), 2):
        assert 2 * mu * F(85, 2) ** (i - 1) + F(9 * 1200**i, Q**4) < fee
    assert 379**3 < 2 * 5220**2 and 379**2 < 2 * 72000
    assert 379**2 + 6 < 144000 and 331500**3 < 13999**4
    v = [0, 0, F(1513, 4), 5151, F(5300209, 16)]
    single = [v[j] + 2 * F(99, Q) * F(85, 2) ** j for j in range(1, 5)]
    a = [F(1), F(0), F(0), F(0), F(0)]
    for w in [1] * 32 + [2] * 96:
        z = [1] + [x * w**j for j, x in enumerate(single, 1)]
        a = [sum(comb(r, k) * a[r - k] * z[k] for k in range(r + 1)) for r in range(5)]
    n = 157353
    assert all(
        x < y
        for x, y in zip(a[1:], (F(1, 1000), n, 2 * n * 397, 3 * n * n), strict=True)
    )
    print("field moments for every subset, conjugate Fourier pairs")


@cache
def reverse(kind, even):
    result = [[F() for _ in range(5)] for _ in range(2)]
    direct, response, marked = weights()
    count = 0
    for (i, counts, groups, dense, affected), number in placements(kind).items():
        if not affected:
            continue
        count += number
        lists = profile_lists(kind, counts, groups, dense, even)
        caps = (CAP, CAP, CAP, t.HI - carried.ORIGIN)
        src = [control.list_check(a, b) for a, b in zip(lists, caps, strict=True)]
        bins = (*src, direct, response, marked[i])
        prev = [None] * len(bins)
        factors = t.PROB * quote.TRANS * t.BETA * t.M[i] * number * OUTER / quote.G
        band = t.tariff(i)
        knots = [x for x, y in band]
        assert all(x < y for x, y in pairwise(knots))
        for high, low in pairwise(sorted({0}.union(*bins), reverse=True)):
            prev = [z.get(high, x) for z, x in zip(bins, prev, strict=True)]
            a, b, c, shift, d, r, w = prev
            h = max(t.LO, carried.ORIGIN + shift)
            pos = min(bisect_right(knots, h), len(knots) - 1)
            (x, s), (y, z) = band[pos - 1], band[pos]
            assert x <= h <= y
            unit = (
                (high - low)
                * factors
                * w
                / ((s * (y - h) + z * (h - x)) / (y - x)) ** 4
            )
            expr = (0, 4 * 224 * c**3, 6 * 224**2 * b**2, 4 * 224**3 * a, 224**4)
            for arr, mult in zip(result, (d, r), strict=True):
                for k, v in enumerate(expr):
                    arr[k] += mult * v * unit
    assert count == 16
    assert tuple(tuple(ceil(x) for x in row) for row in result) == rates(kind, even)


if __name__ == "__main__":
    support()
    periods()
    digits()
    density()
    exceptions()
    examples()
    geometry()
    columns()
    spectral()
    incidence_report()
    report()
    for source in ("pairs", "triple"):
        for even in (False, True):
            reverse(source, even)
    print("reversed both tariffs on every affected column for all four profiles")

from decimal import localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise
from math import ceil, factorial, isqrt

import ortholow as o
from orthodirect import factor

assert __debug__


def parts():
    ends = (0, 64, 192, 320, 448, 512)
    for start, stop in pairwise(ends):
        columns = range(start, stop)
        first = []
        late = []
        for r in range(15, 30):
            t, offset = divmod(r * 1024 + start - 15808, 128)
            assert offset + len(columns) <= 128
            assert r * 1024 + start + 512 - 15808 == 128 * (t + 4) + offset
            if 0 <= t and t + 4 < 60:
                first.append(t)
            if 65 <= t and t + 4 < 109:
                late.append(t)
                assert 4 * 256 % 11 == 1
        assert len(first) >= 7 and len(late) == 5
        for t in late:
            for b in (t, t + 4):
                i = max(0, b * 256 - 16768)
                last = min(11264, (b + 1) * 256 - 16768)
                assert last // 11 - (i + 10) // 11 >= 22
        yield len(columns), sum((3 * p) % 512 < 240 for p in columns)


def scale(n, c):
    return 2 * o.MEAN * (25 * n + 35 * c)


@cache
def binary_matrices(n, c):
    fac = [factorial(i) * Q(60, 25 * n + 35 * c) ** i for i in range(o.K + 1)]
    out = []
    for up in (0, 1):
        matrices = [
            o.multiply(o.repeat(n - c, 25, i, up, 2), o.repeat(c, 60, i, up, 2), up)
            for i in range(4)
        ]
        out.append(
            tuple(
                tuple(
                    sum(
                        V[i][j] << (25 - h)
                        for V, h in zip(matrices, (0, 13, 21, 25), strict=True)
                    )
                    * fac[i]
                    * fac[j]
                    / (o.B << 25)
                    for j in range(o.K + 1)
                )
                for i in range(o.K + 1)
            )
        )
    return out


@cache
def diagonal_increments(n, c):
    mean = scale(n, c)
    prev = [Q()] * (2 * o.K + 1)
    out = []
    for j in o.CUTS:
        x = o.squares(*o.subgroup(j), 1)

        def copies(w, k, x=x):
            return o.sequence_power(tuple(v * (4 * w) ** i for i, v in enumerate(x)), k)

        values = o.mul(
            o.mul(copies(60, c), copies(25, n - c)),
            [(-mean) ** i for i in range(len(x))],
        )
        v = [Q(t, mean**i) for i, t in enumerate(values)]
        assert all(x >= y for x, y in zip(v, prev, strict=True))
        out.append((j, tuple(x - y for x, y in zip(v, prev, strict=True))))
        prev = v
    return out


@cache
def bins(n, c):
    mean = scale(n, c)
    edges = o.high_bins(n, c, 2)
    ends = [j - 1 for j, _ in edges[1:]] + [416]
    return tuple(
        (j, end, tuple(Q(x, mean**i) for i, x in enumerate(row)))
        for (j, row), end in zip(edges, ends, strict=True)
    )


@cache
def even_early(n, c, e):
    assert e >= 2 and e % 2 == 0
    out = []
    for _, end, row in bins(n, c):
        v = [Q(1)] * len(row)
        start = 0
        for a, table in diagonal_increments(n, c):
            v = [
                t + s * Q(1, 1 << o.cost(e, start))
                for s, t in zip(table, v, strict=True)
            ]
            start = a + 1
            if a >= end:
                break
        out.append(tuple(min(x, y) for x, y in zip(row, v, strict=True)))
    return out


def geometric(x, y):
    return Q(1 + isqrt((x * y * 2**640) // 1), 2**320)


@cache
def total_high(n, c, e, late):
    assert late >= 2
    bounds = even_early(n, c, e - e % 2)
    if e % 2:
        other = even_early(n, c, e + 1)
        bounds = [
            [geometric(x, y) for x, y in zip(a, b, strict=True)]
            for a, b in zip(bounds, other, strict=True)
        ]
    H = [Q()] * (2 * o.K + 1)
    prev = Q(1)
    for (j, _, _), v in zip(bins(n, c), bounds, strict=True):
        bound = Q(1, 1 << (37 if j == 41 else 45)) if j in (41, 49) else factor(late, j)
        prev = min(prev, bound)
        H = [x + prev * y for x, y in zip(H, v, strict=True)]
    return H


@cache
def tangent_threshold(n, c, e, late, bits):
    L, U = binary_matrices(n, c)
    H = total_high(n, c, e, late)
    mean = scale(n, c)
    with localcontext() as ctx:
        ctx.prec = 160
        thresholds = []
        for p in o.proposals(U, H):
            z = o.cost_poly(p, L, U, H)
            assert z > 0
            thresholds.append((o.ceiling(p, z, mean, bits), p, z))
    a, p, z = min(thresholds)
    x = Q(4 * a - mean, mean)
    o.tangent(p, x)
    assert o.eval_poly(p, x) ** 2 >= z * 2**bits
    return a


def check():
    groups = list(parts())
    assert groups == [(64, 64), (128, 37), (128, 59), (128, 80), (64, 0)]
    assert o.rho**6144 < Q(1001, 1000)
    assert Q(1001, 1000 * 128) + Q(60, 2**22) + Q(9, 2**32) < Q(79, 10000)
    o.verify_binary(40, 37)
    o.verify_binary(48, 45)
    assert [o.cost(2, j) for j in (17, 25, 29)] == [13, 21, 25]
    for early, late, limit, rms in (
        (7, 5, 129203, 2056),
        (6, 5, 133983, 2023),
        (5, 5, 145032, 1950),
        (4, 5, 162447, 1841),
        (3, 5, 186806, 1698),
        (2, 5, 221845, 1507),
        (7, 4, 139784, 1985),
        (6, 4, 145032, 1950),
        (5, 4, 162447, 1841),
        (4, 4, 182838, 1721),
        (3, 4, 218206, 1526),
    ):
        s = sum(tangent_threshold(n, c, early, late, 143) for n, c in groups)
        assert ceil(Q(s, 512000)) == limit
        d = Q(limit, 10**6)
        m = Q(21200 * rms**2, 512 * 10**9)
        gap = Q(605, 1000) - d - m
        assert gap >= 0 and gap**2 >= 4 * d * m
        print(early, late, s, limit, rms, flush=True)


if __name__ == "__main__":
    check()

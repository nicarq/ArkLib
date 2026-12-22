from fractions import Fraction as F
from math import comb, floor

import counts as C
from counts import B


@C.lru_cache(None)
def partial(n, k, d, p, m):
    a = n - d - p - 2 * m
    return 32 * C.S * comb(n, k) - sum(
        (32 * C.S - C.G[t]) * comb(d, t) * comb(m, j) * comb(a, k - t - 2 * j)
        for j in range(m + 1)
        for t in range(min(d, k - 2 * j, 12) + 1)
    )


@C.lru_cache(None)
def floor_gain(d, p=0, m=0):
    out = 0
    for n, k in C.L:

        def z(x, y, v, n=n, k=k):
            return partial(n, k, x, y, v)

        a = z(d, p, m)
        cap = 2 * (128 - n) - (128 - n) // 4
        X = range(max(0, d - 128 + n), d + 1)
        dx = max([0] + [F(a - z(x, p, m), d - x) for x in X if x < d])
        dy = max(
            [0] + [F(a - z(x, y, m) - dx * (d - x), p - y) for x in X for y in range(p)]
        )
        dv = max(
            [0]
            + [
                F(a - z(x, y, v) - dx * (d - x) - dy * (p - y), m - v)
                for x in X
                for y in range(p + 1)
                for v in range(m)
            ]
        )
        out += max(0, 224 * a - cap * (dx * d + dy * p + 2 * dv * m))
    return floor(F(out, B * C.S))


def Hprofile(vals):
    expected = []
    for z in range(128):
        v = 0
        forced = set()
        for n, k in C.layers():
            window = {(z + j) % 128 for j in range(8)}
            c = sum(j < n for j in window)
            f = len(forced & window)
            v += sum(
                comb(c, j) * comb(n - c, k - j) * vals[f + j]
                for j in range(min(c, k) + 1)
            )
            forced.add(n)
        expected.append(F(v, B))
    print(
        "minimum",
        floor(min(expected)),
        "group averages",
        [floor(sum(expected[j::8]) / 16) for j in range(8)],
    )
    return expected

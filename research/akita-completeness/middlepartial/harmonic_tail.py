from fractions import Fraction as F
from functools import cache
from math import comb, factorial

import book

import high

U = book.UNIT
D = book.GRID


@cache
def data(cutoff):
    g = [2 * ((((2 * t + 8) // 16 + 8) % 16) - 8) ** 2 - 43 for t in range(128)]
    lo = []
    hi = []
    for t in range(128):
        a = b = 128 * g[t] * D
        for k in range(1, cutoff + 1):
            for j, val in enumerate(g):
                x, y = book.COSS[(k * (t - j)) % 128]
                a -= 2 * val * (y if val >= 0 else x)
                b -= 2 * val * (x if val >= 0 else y)
        lo.append(a)
        hi.append(b)
    assert all(a <= b for a, b in zip(lo, hi))
    factor = 256 * D
    bound = F(max(max(hi), -min(lo)), factor)
    out = [[0] * 5 for k in range(65)]
    for r in range(5):
        intervals = [
            (
                0 if (a <= 0 <= b and r and r % 2 == 0) else min(a**r, b**r),
                max(a**r, b**r),
            )
            for a, b in zip(lo, hi)
        ]
        for k in range(65):
            if (r == 0 and k) or (r == 1 and (k <= cutoff or k % 16 == 0)):
                continue
            a = b = 0
            for j, (x, y) in enumerate(intervals):
                lower, upper = high.cos_bound((2 * j + 1) * k * 2 % 512)
                v = [x * lower, x * upper, y * lower, y * upper]
                a += min(v)
                b += max(v)
            if cutoff in (1, 2) and k in (1, 3):
                assert b < 0
            if cutoff in (1, 2, 3) and k == 0 and r > 1:
                assert a > 0
            out[k][r] = book.up(
                max(-a, b) * U * (1 + (0 < k < 64)), D * factor**r * 128 * factorial(r)
            )
    assert out[0][0] == U and out[0][1] == 0
    return tuple(map(tuple, out)), bound


@cache
def phase_p(m, mx, h, p, blocks, j):
    load = h * mx * p
    denom = 2 * load * m
    a = book.singles(load, m)
    b = book.singles(load, 2 * m)
    out = [0]
    for k in range(1, 65):
        q = (
            max(
                book.ceilsqrt(a[book.fold(k + t)] * a[book.fold(k - t)])
                for t in range(1, 65)
            )
            if j > 1
            else 1
        )
        counts = [(a[k], 32), (b[k], 32 * (4 - j)), (q, 32 * (j - 1))]
        terms = sorted((v, t) for v, t in counts if t)
        x = U
        for i, (v, t) in enumerate(terms):
            power = blocks * (t - 4 * (i == 0))
            x = book.up(x * book.gridroot(v, denom) ** power, U**power)
        out.append(x)
    if m == 1:
        out[1] = out[3] = 0
    return tuple(out)


@cache
def group_p(m, mx, h, p, blocks, cutoff, w):
    raw, _ = data(cutoff)
    out = []
    for j in range(5):
        if j > mx:
            out.append(book.ZERO)
            continue
        a = book.ONE
        for _ in range(4 - j):
            a = book.times(a, raw[0])
        if j:
            v = book.inner(phase_p(m, mx, h, p, blocks, j), raw)
            for _ in range(j):
                a = book.times(a, v)
        out.append(tuple(comb(4, j) * x * w**r for r, x in enumerate(a)))
    return tuple(out)


@cache
def coefficients(blocks, h, p, cutoff, paired):
    rows = []
    for m in range(5):
        row = book.ZERO
        for i in range(m + 1) if paired else [m]:
            mx = max(i, m - i)
            v = book.bimult(
                book.power(group_p(m, mx, h, p, blocks, cutoff, 1), 8),
                book.power(group_p(m, mx, h, p, blocks, cutoff, 2), 24),
            )
            row = book.plus(row, book.times(v[i], v[m - i]) if paired else v[i])
        rows.append(
            tuple(
                F(x * factorial(r) * (1 if paired else 2**r), U)
                for r, x in enumerate(row)
            )
        )
    return rows

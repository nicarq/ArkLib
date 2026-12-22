from fractions import Fraction as F
from math import comb

from counts import B


def poly(x, y, t):
    r = [0] * (t + 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y[: t - i + 1]):
            if i + j <= t:
                r[i + j] += a * b
    return r


def parity(r):
    c = 128 // r
    v = lambda h: [comb(c, j) if j % 2 == h else 0 for j in range(c + 1)]
    powers = [[[1]], [[1]]]
    for h in range(2):
        for _ in range(r):
            powers[h].append(poly(powers[h][-1], v(h), 31))
    return F(max(poly(powers[0][r - w], powers[1][w], 31)[31] for w in range(r + 1)), B)


def nonbinary(delta):
    m = delta // 15
    return F(
        sum(
            comb(32, i) * comb(96, j) * 2 ** (i + j)
            for i in range(min(m, 32) + 1)
            for j in range(1 + (m - i) // 2)
        ),
        B,
    )

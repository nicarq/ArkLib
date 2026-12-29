from fractions import Fraction as F
from math import comb, factorial

from ray import compute, conv, rho


def prices():
    assert F(642, 1000) ** 2 > F(411, 1000)
    assert (2 - 1 / (16 * F(226, 1000) ** 2)) ** 2 > 2 - F(1414, 1000)
    assert 1414**2 < 2 * 1000**2
    jmax = 8
    alpha = [F(1)]
    for j in range(1, jmax + 1):
        b = F(642, 1000) ** j if j > 1 else F(226, 1000)
        alpha.append(
            sum(
                comb(39, l)
                * ((1 + b) / 2) ** (39 - l)
                * ((1 - b) / 2) ** l
                * max(F(0), F(127 - 4 * l, 127)) ** 31
                for l in range(40)
            )
        )
    u = [F(sum(x**j for x in [i * i for i in range(-8, 8)]), 16) for j in range(9)]
    D = [[0] * 9 for _ in range(10)]
    D[0][0] = 1
    for w in [1, 2, 2, 2] * 4:
        a = [w**i * x for i, x in enumerate(u)]
        b = [w**i * (64**i - x) for i, x in enumerate(u)]
        D = [
            [x + y for x, y in zip(conv(z, a), conv(D[l - 1], b))]
            for l, z in enumerate(D)
        ]
    return [
        F(comb(127, 31) * 224 ** (2 * k) * factorial(k), 2**98)
        * (
            rho**640 * (sum(alpha[j] * D[j][k] for j in range(9)) / 28**k)
            + F(64**k, 10**5)
        )
        for k in range(9)
    ]


import linear
from duo import bounds

assert __debug__


def table():
    from cellcaps import UPPER

    linear.check()
    h = prices()
    full = F(comb(64, 31) * comb(33, 10), 2**87)
    pm = full * F(23 * 22, 64 * 63)
    ps = F(comb(40, 20), 2**40)
    pp = F(comb(8, 4), 2**8) ** 2
    p1 = full * F(23, 64)
    exc = F(sum(comb(23, l) * comb(40, 31 - l) * comb(32, 10) for l in range(8)), 2**87)
    pair = bounds(30, 7, 30, 7)
    for k in range(4, 9):
        H = h[k]
        B = max(compute(n, n - i, 0, 0)[k] for n in range(28, 64) for i in [0, 1])
        L = max(compute(n, n - i, 0, 0)[k] for n in range(41, 64) for i in [0, 1])
        values = [
            H,
            H + (B - H) * max(pp, p1 * ps),
            H + (L - H) * max(pm, ps),
            1769000**k * (1 - p1) + pair[k] * (p1 - exc) + L * exc,
        ]
        values.append(
            H
            + F(
                max(compute(n, n - i, 0, 0)[k] for n in range(21, 64) for i in [0, 1]),
                2**47,
            )
        )
        assert H <= B and H <= L and 1769000**k <= pair[k] <= L
        t = (2740, 3322, 3974, 4720, 5575)[k - 4]
        if k % 2 == 0:
            assert t <= UPPER["a0"][k // 2 - 2]
        assert max(values) < (t * 1000) ** k
        print(k, t)


if __name__ == "__main__":
    table()

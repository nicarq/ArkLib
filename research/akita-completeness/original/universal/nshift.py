from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial

import nprice
from nfixed import LN, D, exp, grid, log, mid, quant

grades = [
    (8, 4, "1.018", "1.018", "1.34", 15000),
    (20, 4, "1.081", "1.054", "1.29", 15500),
    (45, 4, "1.291", "1.111", "1.13", 17200),
    (100, 2, "1.212", "1.208", "1.03", 27600),
    (180, 1, "1.325", "1.325", ".75", 51000),
]


def checks():
    for g, r, b0, m0, L0, v in grades:
        b, m, L = map(F, (b0, m0, L0))
        t = {8: 1055, 20: 1033, 45: 999, 100: 945, 180: 886}[g]

        def sinlo(i):
            return F("3.14159") * i / 256 - (F("3.14160") * i / 256) ** 3 / 6

        assert (
            sum(
                F(exp(-D(".00153") * t * i * i)) / (16 * sinlo(i)) for i in range(1, 15)
            )
            <= m
        )
        assert F(1, 2) / (
            (F("3.14159") / 16) - (F("3.14160") / 16) ** 3 / 6
        ) + L / 12 < F("2.7")
        x = max(
            F("2.7") * m
            + r * sum(b**i * L ** (i - 2) / factorial(i) for i in range(2, r + 1)),
            r * (b + m) / L,
        )
        assert 224 * (F("21.25") + 2 * x) * 8 / r < v
    groups = []
    for j in range(80):
        k = (171 * (j - 2)) % 512
        cols = [k + 512 * i for i in range(60)]
        mode = next(p // 16 % 3 for p in cols[:24] if 129 <= p // 48 < 141)
        if 192 <= k < 197:
            assert mode == 0
            mode = 3
        groups.append((mode, 4 + int(k < 26)))
        assert sum(15808 <= p < 24128 for p in cols) <= 17
        assert sum(129 <= p // 48 < 141 for p in cols[:24]) == 1
        assert (
            sum(
                12288 + 66 * 32 <= p < 15808
                or 24128 <= p < 24576
                or 29696 <= p < 29888
                or 29920 <= p < 30048
                or 30048 <= p < 30064
                or 29888 <= p < 29920
                for p in cols
            )
            <= 6
        )
    assert [
        groups.count(x) for x in ((0, 5), (2, 5), (0, 4), (1, 4), (2, 4), (3, 4))
    ] == [10, 16, 11, 22, 16, 5]
    for i in range(1, 17):
        if i == 1:
            f = F(1, 2**3232) * sum(comb(4608, k) for k in range(601)) + F(".7") ** 600
        else:
            f = F(1, 2**3232) * (1 + F(".7") ** i) ** 4608
        assert f * (comb(16, i) * 16 ** (8 * i)) ** 2 < F(1, 2**110)


@cache
def high(c, e):
    return min(
        (log(D(t) / (t - 348 - 224 * 517)) + 15 * log(D(t) / (t - 348))) / 2
        + D(e) / (c - t)
        for t in range(117000, c, 2000)
    )


@cache
def central(c, g, m):
    _, r, b, u, _, v = grades[g]
    return min(
        mid(c, m, 8 // r, b), log(D(c) / (c - v)) + (m + 114 * D(u)) ** 2 / (c - v)
    )


@cache
def branch(c, g, m, mode):
    return (
        (8 - (mode in (0, 3))) * grid(c, m, 1)
        + 6 * grid(c, m + 1, 1)
        + (grid(22000, 53, 1) + D(340**2) / (c - 22000) if mode == 3 else 0)
        + (8 - (mode == 1)) * central(c, g, m)
        + high(c, 40000 if mode == 2 else 30000)
        + D(".004")
    )


@cache
def both(c, g, m, mode):
    s = grid(c, m, 17) + D(11 * m * m) / c
    return s + min(
        (
            (c - a) * branch(c - a, g, m, mode)
            + (
                a * grid(a, m, 1)
                if mode in (0, 3)
                else a * mid(a, m, 8, "1.51")
                if mode == 1
                else 0
            )
        )
        / c
        for a in (
            range(6000 if mode in (0, 3) else 45000, c - 117000, 4000)
            if mode != 2
            else [0]
        )
    )


@cache
def prices(g, mode):
    return [
        (c, exp(both(c, g, 57, mode)), exp(both(c, g, 17, mode)))
        for c in range((125000, 165000, 120000, 125000)[mode], 340000, 5000)
    ]


@cache
def weight(c, a, b, r):
    return D(4 * 112 * 224 * r * b) / a + 63 * exp(D(-a) / (2 * c))


@cache
def qs(i, mode, b, r):
    g = next(j for j, gr in enumerate(grades) if gr[0] >= i + 4)
    a = min(1432804 * r, 112 * 224 * r * b)
    l = min(
        ceil(2 * c * ((i + 2) * LN + log(v + 63 * z))) for c, v, z in prices(g, mode)
    )
    w = min(
        ceil(a + 2 * c * ((i + 2) * LN + log(v + weight(c, a, b, r) * z)))
        for c, v, z in prices(g, mode)
    )
    return l, min(w, l + a)


@cache
def bounds(i, b, h):
    mode, r = h
    l, x = qs(i, mode, b, r)
    return (
        quant(i)[0] + 110000 + (224 * 3840 if mode == 3 else 0),
        224 * 224 * r * b + (3211264 if r == 5 else 0),
        l + 58000,
        max(l + 1, x) + 58000,
    )


if __name__ == "__main__":
    checks()
    nprice.bounds = bounds
    for n in (7000, 10000, 12000, 15000, 20000, 33000):
        print(
            n,
            *[
                int(nprice.hexp(n, h) * 100) - 1
                for h in ((0, 5), (2, 5), (0, 4), (1, 4), (2, 4), (3, 4))
            ],
            flush=True,
        )

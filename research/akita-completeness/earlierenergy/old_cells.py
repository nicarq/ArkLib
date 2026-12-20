from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, prod
from pathlib import Path
from sys import argv

from middle_grid import logceil, sqrt_up, up

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
HERE = Path(__file__).resolve().parent
ENERGY, PROJ = literal_eval((HERE / "middle_grid.log").read_text())
Q = 2**32 - 99
DENSITY = F(201, 200)
RAW = F(251, 250)
LOW = F(1, 2**390)
RANKFAIL = RAW * 128 * F(5 * 8**10, Q) ** 128 / 5**48
CAP, PEAK = 14336, 103000
assert RAW * F(2**32, Q) ** 2048 <= DENSITY
assert F(3, 5) ** 539 <= LOW and RANKFAIL < F(1, 2**63)


def root(x, n):
    y = ceil(x)
    a, b = 0, 1 << up(y.bit_length(), n)
    while b - a > 1:
        j = (a + b) // 2
        if j**n < y:
            a = j
        else:
            b = j
    assert a**n < y <= b**n
    return b


def shape(r):
    def kind(i):
        if i < 12288:
            return ("L", "M", "H")[i // 16 % 3]
        if i < 15808:
            v = (i - 12288) // 32
            return "S" if v < 60 else "E" if v < 65 else "D"
        if i < 29760:
            return "T"
        j = i - 29696
        if 432 <= j < 752 or 768 <= j < 832:
            return "B"
        if j >= 840:
            return "Z"
        return "F"

    counts = Counter(kind(512 * k + r) for k in (*range(32), 58, 59))
    assert counts["L"] == counts["M"] == counts["H"] == 8
    assert sum(counts.values()) == 34
    return tuple(counts[x] for x in "LMHSEDTBFZ")


SHAPES = Counter(shape(r) for r in range(512))


def site_power(a, b, n):
    v = [1] + [0] * n
    for w in (1,) * 32 + (2,) * 96:
        s = [
            sum((w * (a * x * x + b)) ** k for x in range(-8, 8)) for k in range(n + 1)
        ]
        v = [
            sum(comb(k, i) * v[i] * s[k - i] for i in range(k + 1))
            for k in range(n + 1)
        ]
    return [F(t, 16**128) for t in v]


def gaussian(order):
    v = F(352, 7)

    def law(t):
        return [
            sum(
                F(factorial(2 * k) * comb(2 * k, j), factorial(k) * factorial(j)) * t**j
                for j in range(2 * k + 1)
            )
            for k in range(order // 2 + 1)
        ]

    a, b = law(F(56, 2 * v)), law(0)
    for _ in range(63):
        a = [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(order // 2 + 1)]
    return [
        (k, (16 * v) ** k * factorial(k // 2) * a[k // 2])
        for k in range(2, order + 1, 2)
    ]


@cache
def moments():
    a = site_power(1, 0, 100)
    b = site_power(2, -43, 16)
    assert a[1] == 4816 and b[1] == 0 and b[2] == 4 * 157352
    u = [(s, DENSITY * (a[s] + LOW * CAP**s)) for s in (1, *range(4, 101, 4))]
    rho = 32 * 16**2 + 96 * 32**2
    r = [(s, DENSITY * (x + LOW * (128 * rho**2) ** (s // 2))) for s, x in gaussian(48)]
    d = [
        (s, DENSITY * (b[s] / 2**s + F(11, Q**4) * (224 * 1200) ** s))
        for s in range(2, 17, 2)
    ]
    return u, r, d


@cache
def high():
    out = []
    for s in range(1, 65):
        a = root(prod(range(16, 16 + 2 * s, 2)) * 10 ** (4 * s), s)
        b = root(prod(range(1, 2 * s, 2)) * 10 ** (4 * s), s)
        out.append((s, F(a * 37 * (1364 + 8 * (s - 1)) + 4 * b * 10000, 40000)))
    return out


def conditional(m, p):
    return min(root(x / p, s) for s, x in m)


def high_cell(p):
    z = min(x * root(DENSITY * 10 ** (4 * s) / p, s) / 10000 for s, x in high())
    return min(CAP, ceil((224 * 83776 + 48 * z) / 126976))


def middle_cell(p):
    a = DENSITY / p
    loss = logceil(a.numerator, a.denominator)
    u = min(CAP, min(up(x + loss, t) for t, x in ENERGY))
    v = min(F((x + loss) * 10000, t * 9807) for t, x in PROJ)
    return u, min(PEAK, 8 * u, sqrt_up(ceil(u * v * v)))


def cells(p):
    assert 0 < p <= 1
    u, r, d = moments()
    low = (min(CAP, conditional(u, p)), min(PEAK, conditional(r, p)))
    h = high_cell(p)
    dense = min(CAP, 4816 + conditional(d, p) + ceil(CAP * RANKFAIL / p))
    return (
        low,
        middle_cell(p),
        (h, min(PEAK, 8 * h)),
        (6144, 34756),
        (512, 1449),
        (dense, min(8 * dense, PEAK)),
        low,
        (224, 1792),
        (CAP, PEAK),
        (0, 0),
    )


def subtotal(c, row):
    u, r = (sum(m * x[i] for m, x in zip(row, c)) for i in range(2))
    return F(171 * r, 10**6), 296 + F(1465 * u, 10**6)


@cache
def bounds(p):
    c = cells(F(p))
    return tuple(map(max, zip(*(subtotal(c, row) for row in SHAPES))))


if __name__ == "__main__":
    print("shape LMHSEDTBFZ", SHAPES)
    for k in range(13):
        p = F(1, 10**k)
        a, h = bounds(p)
        print(k, *cells(p)[:6], float(a), float(h))
    with open(argv[1], "w") as out:
        print(
            "p",
            "a",
            "h",
            "Ulow",
            "Rlow",
            "Umid",
            "Rmid",
            "Uhigh",
            "Rhigh",
            "Ulate",
            "Rlate",
            sep="\t",
            file=out,
        )
        grid = [F(j, 16 << k) for k in range(60) for j in range(16, 8, -1)] + [
            F(1, 2**60)
        ]
        for p in grid:
            c = cells(p)
            print(p, *bounds(p), *c[0], *c[1], *c[2], *c[5], sep="\t", file=out)

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, factorial, isqrt
from pathlib import Path
from sys import path

ROOT = Path(__file__).resolve().parents[1]
path[:0] = [str(ROOT / d) for d in ("middlecost", "lowcost", "earlierenergy")]
import book
from binary_low import binary_mass, packed_rank
from dense_e1 import cells
from normals import fee as opening_fee
from old_cells import shape, subtotal
from singlelow import code

from high import (
    BETA,
    DENSITY,
    FACTOR,
    GRIDP,
    HI,
    LO,
    PEAK,
    PROB,
    SELECT,
    XI,
    K,
    M,
    N,
    P,
    Q,
    S,
    root,
    wall,
)

if not __debug__:
    raise RuntimeError("Use assertions.")
SCALE = 10**4
ORDERS = tuple(range(2, 11)) + (12, 14, 16, 18, 20, 24, 28, 32, 40, 48, 64)
LAST = GRIDP[-1]
LIMIT = 76272
CAP = 41000


def up(x, scale=SCALE):
    return F(ceil(x * scale), scale)


def parity():
    size = 256
    v = 832
    v4 = 64 + 192 * 16
    mean = F(3 * v**2 - 2 * v4, 16)
    assert size == 64 + 192 and mean == 129400 < 19**4
    assert all(sum(code(128, nu)[1:5]) == 0 for nu in range(97, 129))
    rank = min(map(packed_rank, range(32, 129)))
    m = max(binary_mass(packed_rank(r)) for r in range(32, 129))
    assert rank == 16 and m < F(21, 10000)
    ex = DENSITY * 512 * m**13 * 224**8 / (19**4 - mean) ** 2
    assert ex < F(1, 2**60)
    print(
        "parity fourth power, least binary rank, norm, union bits",
        mean,
        rank,
        19,
        (ex.denominator // ex.numerator).bit_length() - 1,
    )
    return ex


@cache
def constants(m, order, blocks):
    assert 1 <= m <= 4 and m * order <= 64
    return book.moments(blocks, 1, order, 2)[m]


@cache
def scales(p, blocks=13):
    base = book.moments(blocks, 1, 2, 2)[0]
    res = list(base)
    rates = {order: root(DENSITY / p, order, 10**8) for order in ORDERS}
    for m in range(1, 5):
        for r in range(m, 5):
            res[r] += min(
                rates[t] * constants(m, t, blocks)[r] for t in ORDERS if m * t <= 64
            )
    return [up(y, 10**3) for y in res[1:]]


@cache
def new_moments(s, count=26):
    return 4760**s * (
        64 * comb(count + s - 1, s) * factorial(s)
        + sum(
            comb(count + s - 1, s - k)
            * (factorial(s) // factorial(k))
            * F(count * 3584, 4760) ** k
            for k in range(1, s + 1)
        )
    )


@cache
def log_loss(p):
    x = DENSITY / p
    a, b = 0, 700
    u = F(1) + F(1, 16) + F(1, 512) + F(1, 24576)
    while b - a > 1:
        j = (a + b) // 2
        if u**j >= x:
            b = j
        else:
            a = j
    assert u ** (b - 1) < x <= u**b
    return F(b, 16)


@cache
def new_cells(p, count=26):
    l = log_loss(p)
    u = count * 4816 + root(2 * count * 157352 * l, 2) + ceil(128 * l / 3)
    z = min(root(DENSITY * new_moments(s, count) / p, s) for s in range(4, 81, 2))
    return u, z


@cache
def earlier(p):
    return cells(p)


def energy(p, row, blocks=13):
    assert blocks == 13
    a, h = subtotal(earlier(p), row)
    ua = (h - LO) / XI
    u, z = new_cells(p)
    b = K * root((2 * ua + u) * z, 2)
    return a, b, h + XI * u


def root_cost(i, p, moments, b, blocks, edge, diagonal):
    a1, a2, a3 = moments
    mu, v, t, f = scales(p, blocks)
    fourth = f + 4 * t * a1 + 6 * v * a2 + 4 * edge**2 * mu * a3 + edge**4 * a2 * a2
    if i < 2:
        second = v + 2 * mu * a1 + a2
        n = book.NPT
        fourth += (
            F(4, 1000) * root(fourth**3, 4)
            + 6 * n * second
            + 8 * n * 397 * mu
            + 3 * n * n
        )
    return up(root(fourth, 4, SCALE) + edge * b + 19 + diagonal)


@cache
def joint(row):
    return combined(row, 13, energy, 2, 0)


def combined(row, blocks, estimate, edge, diagonal):
    tail = (60 - 2 * blocks) * PEAK * K
    sums = [LAST * tail**d for d in (2, 4, 6)]
    end = LAST
    result = []
    assert F(1, 8) in GRIDP
    for p in reversed(GRIDP):
        if p > F(1, 8):
            result.append(result[-1])
            continue
        sums = [s + (p - end) * tail**d for s, d in zip(sums, (2, 4, 6))]
        a, b, h = estimate(p, row, blocks)
        assert a <= tail and LO <= h <= HI and p >= end
        tail = a
        end = p
        roots = [root(s / p, 2, SCALE) for s in sums]
        result.append(
            (
                root_cost(0, p, roots, b, blocks, edge, diagonal),
                root_cost(3, p, roots, b, blocks, edge, diagonal),
                up(h),
            )
        )
    assert all(all(u >= v for u, v in zip(x, y)) for x, y in pairwise(result))
    return result[::-1]


def tops(averages, cap):
    assert len(averages) == len(GRIDP)
    assert all(y >= x for x, y in pairwise(averages))
    bins = [(cap, LAST)]
    prev = cap * LAST
    for j in range(len(GRIDP) - 2, -1, -1):
        p, q = GRIDP[j : j + 2]
        t = p * averages[j + 1]
        slope = up(max(F(0), t - prev) / (p - q))
        assert 0 <= slope <= cap
        bins.append((slope, p - q))
        prev += slope * (p - q)
    bins.sort(reverse=True)
    return bins


@cache
def tariff(i):
    vals = wall(i, LIMIT)
    coeff = []
    prev = 0
    for k, (num, den) in enumerate(vals):
        if num:
            z = 1 + isqrt(isqrt((num * 25000 * 10**32 - 1) // (37 * den)))
            assert (z - 1) ** 4 * 37 * den < num * 25000 * 10**32 <= z**4 * 37 * den
            if z > prev:
                coeff.append((k, z))
                prev = z
    points = (
        296,
        450,
        550,
        600,
        650,
        700,
        725,
        750,
        775,
        800,
        825,
        850,
        875,
        900,
        950,
        1000,
        1100,
        1200,
        1400,
        1557,
    )
    cuts = []
    for h in points:
        x = min((k - h) * 10**12 // z for k, z in coeff)
        assert x > 0
        cuts.append((h, F(x, SCALE)))
    print(
        "tariff band, jumps, budgets at 296 800 1557",
        i,
        len(coeff),
        *(float(cuts[j][1]) for j in [0, 9, -1]),
        flush=True,
    )
    return cuts


def ceiling(i, h):
    assert LO <= h <= HI
    for (a, v), (b, w) in pairwise(tariff(i)):
        if h <= b:
            return ((b - h) * v + (h - a) * w) / (b - a)
    raise ArithmeticError


def integrate(i, row):
    data = joint(row)
    s = tops([a if i < 2 else b for a, b, h in data], CAP)
    t = tops([h - LO for a, b, h in data], HI - LO)
    j = k = 0
    sj, tk = s[0][1], t[0][1]
    excess = F(0)
    mass = F(0)
    while j < len(s) and k < len(t):
        part = min(sj, tk)
        ratio = s[j][0] / ceiling(i, t[k][0] + LO)
        if ratio > 1:
            excess += part * up(ratio**4 - 1, 10**12)
            mass += part
        sj -= part
        tk -= part
        if not sj:
            j += 1
            if j < len(s):
                sj = s[j][1]
        if not tk:
            k += 1
            if k < len(t):
                tk = t[k][1]
    assert j == len(s) and k == len(t)
    return excess, mass


def rows(i):
    start = sum(N[:i])
    return Counter(shape(171 * (j - 2) % 512) for j in range(start, start + N[i]))


def check():
    assert 512 == sum(N)
    assert CAP >= 38080 + 2 * 1057 + 523 and 3 * book.NPT**2 <= 523**4
    assert LIMIT == 38080 + 28672 + 9520
    assert LO == 296 and HI == 1557 and SCALE == 10**4
    assert K == F(171, 10**6) and XI == F(1465, 10**6)
    assert DENSITY == book.TRANS and SELECT * F(2**32, Q) ** (52 * 128) <= DENSITY
    assert 4091152 == 26 * 416 * (
        F(sum(i**4 for i in range(-8, 8)), 16) - F(43, 2) ** 2
    )
    assert 2 * 112 * F(85, 4) == 4760
    assert len(GRIDP) == 481 and LAST == F(1, 2**60)
    ex = parity()
    print(
        "new energy and peak cells",
        [(str(y), *new_cells(y)) for y in (F(1), F(1, 10000), F(1, 10**8), LAST)],
        flush=True,
    )
    total = 0
    for i in range(4):
        cost = F(0)
        for row, n in sorted(rows(i).items()):
            r, mass = integrate(i, row)
            cost += n * r
            print(
                "row", i, n, "".join(map(str, row)), ceil(10**9 * r), ceil(10**9 * mass)
            )
        add = FACTOR * PROB * M[i] * P[i][-1] * BETA * cost
        print("band ppb", i, ceil(add), flush=True)
        total += add
    extra = FACTOR * PROB * S * (ex + F(1, 2**100))
    print(
        "integrated response ppb incl parity and first exception", ceil(total + extra)
    )
    print("including the opening fee", opening_fee() + ceil(total + extra))
    assert ceil(total + extra) == 2509 and opening_fee() == 6


if __name__ == "__main__":
    check()

from fractions import Fraction as F
from functools import cache
from os import environ
from sys import path

path.insert(0, environ["SRC"] + "/pairedlanes")
import prices_mean as pm
import five_moments as fm
import splitprice.split as splitprice
from prices_mean import book, carried, t
from single_side import include_bias

DENSITY = F(201, 200)
splitprice.DENSITY = DENSITY


@cache
def shifted(kind, m, a, b, s, j):
    count, signed = kind
    assert count in (6, 7) and 1 <= j <= a and a + b == m
    late = book.phase(m, a, 1, s, 5, False, j)
    early = book.phase(m, count * a, 1, s, count, False, j)
    pair = tuple(book.up(x * y, book.UNIT) for x, y in zip(late, early, strict=True))
    if b or not signed:
        return pair
    low = book.phase(m, 4 * m, 1, s, 4, False, j)
    return tuple(
        book.up(x * include_bias(y, m * s), book.UNIT)
        for x, y in zip(pair, low, strict=True)
    )


fm.phase = shifted


@cache
def signed_mean(p, count):
    rates = {s: t.root(t.DENSITY / p, s, 10**8) for s in pm.ORDERS}
    kind = (count, True)
    y = list(fm.kernel(kind, 0, 2))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(
                rates[s] * fm.upper_kernel(kind, m, s)[r]
                for s in pm.ORDERS
                if m * s <= 64
            )
    second = y[2] + fm.LOW[2] + fm.errors()[2] * rates[2]
    fourth = y[4] + 6 * fm.LOW[2] * y[2] + 4 * fm.LOW[3] * y[1] + fm.LOW[4]
    return t.up(second), t.up(fourth + fm.errors()[4] * rates[2]), t.up(y[4])


@cache
def curves(counts, groups, dense, middle, high):
    data = pm.resources(counts, groups, dense, False)
    rows = []
    eta = pm.ETA
    for p, (d1, d2, d3, b, h) in zip(t.GRIDP, data, strict=True):
        (mu, v, w, _), _, low = fm.bound((middle, False), p)
        s, f, _ = signed_mean(p, middle)
        mid = signed_mean(p, high)[2]
        second = s + 2 * mu * d1 + d2
        core = f + 4 * w * d1 + 6 * v * d2 + 4 * eta**2 * mu * d3 + eta**4 * d2**2
        point = (
            core
            + F(4, 1000) * t.root(core**3, 4)
            + 6 * book.NPT * second
            + 4 * pm.CUBIC * mu
            + 3 * book.NPT**2
        )
        carry = carried.LOW * (16 * t.root(mid, 4, t.SCALE) + t.root(low, 4, t.SCALE))
        rest = eta * b + 11 + carry
        rows.append(
            (
                t.up(t.root(core, 4, t.SCALE) + rest),
                t.up(t.root(point, 4, t.SCALE) + rest),
                h,
            )
        )
    caps = (pm.CAP, pm.CAP, t.HI - carried.ORIGIN)
    return tuple(
        t.tops(list(y), z) for y, z in zip(zip(*rows, strict=True), caps, strict=True)
    )


def early(v):
    start = 16 - (v >= 448)
    out = tuple((1024 * b + v - 15808) // 128 for b in range(start, start + 7))
    assert out[0] in (0, 4, 5, 6, 7) and out[-1] <= 55
    return set(out)


@cache
def choices(j):
    middle, high = (171 * (j - d) % 512 for d in (1, 2))
    chosen = range(16 - (middle >= 448), 23 - (middle >= 448))
    edges = [(1024 * b + high - 15808) // 128 for b in chosen]
    intact = {r for r in edges if 0 <= r <= 55}
    assert intact <= early(high)
    assert len(intact) == 7 - (middle >= 448) - (high >= 448)
    return early(middle), early(high), intact


def columns(omitted):
    for j, i, (counts, base, dense) in pm.columns():
        middle, high, edges = choices(j)
        n = len(edges - omitted)
        a = len(middle - omitted)
        b = len(high - omitted)
        assert n >= 5 and a >= 6 and b >= 6
        g = (12,) + (2,) * (n - 1) + (1,) * (14 - 2 * n - dense)
        assert sum(g) + dense == 24
        if not omitted:
            assert g == base
        yield j, i, (counts, g, dense, a, b)

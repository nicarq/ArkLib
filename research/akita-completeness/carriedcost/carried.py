from fractions import Fraction as F
from functools import cache
from itertools import pairwise

from fullcost import price as full
from fullcost.price import quote, t

EDGE = F(1774, 1000)
RAW = F(5, 258048)
LOW = F(5, 4096)
ORIGIN = LOW * (16 * 9632 + 9856)
CARRY = 17 * LOW
SLOPE = F(54408, 1000) * RAW
SCALE = F(7212, 1000) * RAW
DIAGONAL = 11
MODES = ("eleven", "split", "twelve", "all")


@cache
def bounds(counts, even):
    blocks = (60 - sum(counts)) // 2
    assert 11 <= blocks <= 13 and 2 * blocks + sum(counts) == 60
    previous = t.LAST
    cap = (60 - 2 * blocks) * t.PEAK
    sums = [previous * cap**k for k in (2, 4, 6)]
    rows = []
    for p in reversed(t.GRIDP):
        if p > F(1, 8):
            rows.append(rows[-1])
            continue
        sums = [s + (p - previous) * cap**k for s, k in zip(sums, (2, 4, 6))]
        prices = full.cells(p, even)
        old_u, old_r = (
            sum(n * cell[j] for n, cell in zip(counts, prices, strict=True))
            for j in range(2)
        )
        new_u, peak = t.new_cells(p, 2 * blocks)
        cross = SCALE * t.root((2 * old_u + new_u) * peak, 2)
        assert cap >= old_r and p >= previous
        cap, previous = old_r, p
        d1, d2, d3 = (
            SCALE**k * t.root(s / p, 2, t.SCALE) for k, s in enumerate(sums, 1)
        )
        mu, second, third, fourth = t.scales(p, blocks)
        quadratic = second + 2 * mu * d1 + d2
        core = (
            fourth
            + 4 * third * d1
            + 6 * second * d2
            + 4 * EDGE**2 * mu * d3
            + EDGE**4 * d2**2
        )
        n = t.book.NPT
        opening = (
            core
            + F(4, 1000) * t.root(core**3, 4)
            + 6 * n * quadratic
            + 8 * n * 397 * mu
            + 3 * n * n
        )
        shift = EDGE * cross + DIAGONAL + 19 + CARRY * t.root(fourth, 4, t.SCALE)
        rows.append(
            (
                t.up(t.root(opening, 4, t.SCALE) + shift),
                t.up(t.root(core, 4, t.SCALE) + shift),
                t.up(ORIGIN + SLOPE * (old_u + new_u)),
            )
        )
    assert all(all(x >= y for x, y in zip(a, b)) for a, b in pairwise(rows))
    return rows[::-1]


@cache
def costs():
    direct, response = full.input_checks()
    return quote.denoms(direct), quote.denoms(response)


@cache
def quantile(i):
    return quote.quantile(i)


@cache
def price(i, counts, even):
    data = bounds(counts, even)
    norms = t.tops([a if i < 2 else b for a, b, h in data], t.CAP)
    centers = t.tops([h - ORIGIN for a, b, h in data], t.HI - ORIGIN)
    direct, response = costs()
    reach = fee = F(0)
    for mass, x, z, w, d, r in quote.join(
        norms, centers, quantile(i), direct, response
    ):
        ratio = t.up((x / t.ceiling(i, max(t.LO, ORIGIN + z))) ** 4, 10**13)
        reach += mass * w * t.up(d * ratio, 10**12)
        fee += mass * w * t.up(max(F(0), ratio - 1) * r, 10**12)
    return reach, fee

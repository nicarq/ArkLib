from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from os import environ
from pathlib import Path
from sys import path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
path[:0] = [str(SRC / "fiveactive"), str(SRC)]

from costs import BASE_LOSS, CAP, ETA, placements, resources
from five_inputs import book, carried, full, quote, t
from five_moments import LOW, bound, errors, kernel, upper_kernel
from splitprice.split import DENSITY, half_quantile, norms

ORDERS = (1, *t.ORDERS)
KIND = "pairs"
OUTER = F(251, 250)
CUBIC = 4300000


@cache
def signed_mean(p):
    rates = {s: t.root(t.DENSITY / p, s, 10**8) for s in ORDERS}
    y = list(kernel(KIND, 0, 2))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(
                rates[s] * upper_kernel(KIND, m, s)[r] for s in ORDERS if m * s <= 64
            )
    second = y[2] + LOW[2] + errors()[2] * rates[2]
    fourth = y[4] + 6 * LOW[2] * y[2] + 4 * LOW[3] * y[1] + LOW[4]
    return t.up(second), t.up(fourth + errors()[4] * rates[2]), t.up(y[4])


@cache
def profile(counts, groups, dense):
    data = resources(counts, groups, dense, False)
    rows = []
    for p, (d1, d2, d3, b, h) in zip(t.GRIDP, data, strict=True):
        (mu, v, w, _), _, low = bound(KIND, p)
        s, f, mid = signed_mean(p)
        second = s + 2 * mu * d1 + d2
        core = f + 4 * w * d1 + 6 * v * d2 + 4 * ETA**2 * mu * d3 + ETA**4 * d2**2
        point = (
            core
            + F(4, 1000) * t.root(core**3, 4)
            + 6 * book.NPT * second
            + 4 * CUBIC * mu
            + 3 * book.NPT**2
        )
        carry = carried.LOW * (16 * t.root(mid, 4, t.SCALE) + t.root(low, 4, t.SCALE))
        rest = ETA * b + 11 + carry
        first = (1 + carried.CARRY) * mu
        square = (
            t.root(second, 2, t.SCALE) + b + 11 + carried.CARRY * t.root(v, 2, t.SCALE)
        )
        plain = t.root(core, 4, t.SCALE) + rest
        opening = t.root(point, 4, t.SCALE) + rest
        rows.append((t.up(first), t.up(square), t.up(plain), t.up(opening), h))
    return tuple(map(list, zip(*rows, strict=True)))


@cache
def lists(counts, groups, dense):
    caps = (CAP, CAP, CAP, CAP, t.HI - carried.ORIGIN)
    return tuple(
        t.tops(row, cap)
        for row, cap in zip(profile(counts, groups, dense), caps, strict=True)
    )


def columns():
    for j in range(512):
        band = sum(j >= stop for stop in (80, 240, 272))
        middle, high = (171 * (j - d) % 512 for d in (1, 2))
        counts = list(full.shape(high))
        dense = middle >= 448
        counts[6] += 2 + dense
        counts[5] -= dense
        groups = (12,) + (2,) * 5
        groups += (1,) * (2 - dense) if dense or high >= 448 else (2,)
        yield j, band, (tuple(counts), groups, dense)


@cache
def guards():
    return tuple(quote.denoms(norms(4, credit)) for credit in (False, True))


@cache
def weights(i, split):
    whole = carried.quantile(i)
    if not split:
        return [(w * t.M[i], mass) for w, mass in whole]
    assert i == 0 and t.M[i] == 5
    return [(4 * w + h, mass) for mass, w, h in quote.join(whole, half_quantile())]


@cache
def price(i, key, split):
    _, _, plain, opening, heights = lists(*key)
    terms = opening if i < 2 else plain
    direct = response = F()
    for mass, x, z, w, d, r in quote.join(terms, heights, weights(i, split), *guards()):
        rate = t.ceiling(i, max(t.LO, carried.ORIGIN + z))
        ratio = t.up((x / rate) ** 4, 10**13)
        direct += mass * w * t.up(d * ratio, 10**12)
        response += mass * w * t.up(r * max(F(), ratio - 1), 10**12)
    factor = t.PROB * quote.TRANS * t.BETA / quote.G
    return direct * factor, response * factor


@cache
def rates(key):
    first, second, fourth, _, heights = lists(*key)
    result = [[F()] * 5 for _ in range(2)]
    factor = OUTER * t.PROB * quote.TRANS * t.BETA / quote.G
    rows = quote.join(first, second, fourth, heights, weights(1, False), *guards())
    for mass, a, b, c, z, w, d, r in rows:
        unit = mass * w * factor / t.ceiling(1, max(t.LO, carried.ORIGIN + z)) ** 4
        for power, value in enumerate((c**3, b**2, a, 1), 1):
            term = unit * comb(4, power) * 224**power * value
            result[0][power] += d * term
            result[1][power] += r * term
    return result


def point_loss():
    scale = (
        OUTER * t.PROB * quote.TRANS * t.BETA * t.M[1] * 16 * t.P[1][-1] * 5 / quote.G
    )
    fee = F()
    for r in range(1, 5):
        affine = F(9 * 1200**r, t.Q**4)
        test = F(12 * 1200**r, t.Q**3)
        pair = F(12 * 6 * 120**2 * 331500, t.Q**3)
        fee += comb(4, r) * CAP ** (4 - r) * 224**r * (affine + test + pair)
    return scale * fee / t.ceiling(1, t.HI) ** 4


def losses():
    return BASE_LOSS + (norms(4, False)[24] / quote.GUARD) ** 24


def report():
    if not __debug__:
        raise RuntimeError("Use assertions.")
    quote.schedule()
    assert F(10**10, 10**10 - 15) * F(2**32, t.Q) ** 1280 <= DENSITY
    assert (
        sum(sum(quote.stats(i)[0] for i in group) for group in quote.blocks())
        <= quote.BASE
    )
    assert ((t.S - quote.G / 5) / t.S) ** 4096 < F(1, 2**490)
    assert sum(j < 32 for j, _, _ in columns()) == 32
    assert Counter((i, *key, 96 <= j < 112) for j, i, key in columns()) == placements(
        KIND
    )
    print(
        "direct and credit norms ppm",
        *(ceil(10**6 * norms(4, flag)[24]) for flag in (False, True)),
    )
    print("point fee in trillionths of a ppb", ceil(10**12 * point_loss()))
    assert 0 < point_loss() < 1
    totals = [
        t.PROB * (losses() + F(1, 2**490)),
        t.PROB * losses() * 5 * quote.TRANS * t.S / quote.G,
    ]
    fees = [[[F()] * 5 for _ in range(8)] for _ in range(2)]
    for j, band, key in columns():
        values = price(band, key, j < 32)
        for b, v in enumerate(values):
            totals[b] += v
            if 96 <= j < 112:
                assert band == 1
                for r in range(1, 5):
                    fees[b][j % 8][r] += rates(key)[b][r]
    for name, amount, cost in zip(("direct", "response"), totals, fees, strict=True):
        print(name, "baseline", ceil(amount))
        for d, row in enumerate(cost):
            print(name, "digit", d, *(ceil(10**6 * x) for x in row[1:]))
        print(name, "aggregate", *(ceil(sum(x)) for x in list(zip(*cost))[1:]))


if __name__ == "__main__":
    report()

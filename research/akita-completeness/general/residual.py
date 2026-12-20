"""Lower bound the image allowance over every possible allocation in the archive."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import floor

import allowance as b
from allowance import ref
from pack import read


@cache
def weights():
    return {(g.block, g.kind, g.index): w for g, w in ref.weights().items()}


def whole(v):
    return b.base(v, v*v) + F(5, 2)*v**8


def price_multiple(band, energies):
    values = ref.prior.rates(band)
    return sum(values[e] for e in energies)


def residual(band, energies, w):
    a, u, factor, _ = b.polynomials(band)
    scale = ref.H/(1000*w)
    xs = [e-4816 for e in energies]
    def value(coeff):
        return scale*sum(b.scaled(coeff, x) for x in xs)/400**12
    v = value(a)
    allowed = b.base(v, v*v) + F(9, 5)*b.evaluate(b.CUBIC, value(u))**2 + 7*factor*value(b.ERROR)
    if not any(energies):
        allowed = min(allowed, ref.P + F(9, 5)*b.SQUARE[0])
    return min(1, w*allowed)


@cache
def placements(block):
    n, half, m = ref.counts(block)
    rows = range(10)
    bands = ref.lanes(block)
    plans = []
    for full in combinations(rows, n):
        for side in combinations([j for j in rows if j not in full], half):
            rest = sorted((j for j in rows if j not in full+side), key=lambda j: bands[j])
            assert len(rest) == m
            plans.append((full, side, tuple(rest)))
    return plans


def lower(block, cells):
    bands = ref.lanes(block)
    energies = [cells[8*j:8*(j+1)] for j in range(10)]
    prices = [price_multiple(i, e) for i, e in zip(bands, energies, strict=True)]
    offsets = [x - 8*ref.plane("whole", i)[0] for x, i in zip(prices, bands, strict=True)]
    unit = 10**16
    @cache
    def group(rows):
        if not rows:
            return 0
        w = weights()[block, "whole", 0]
        v = ref.H*sum(offsets[j] for j in rows)/w
        cost = whole(v)
        if all(not any(energies[j]) for j in rows):
            cost = min(ref.P, cost)
        return floor(unit*w*cost)

    @cache
    def halves(rows):
        if not rows:
            return 0
        j, = rows
        w = weights()[block, "half", 0]
        v = ref.H*(prices[j]-8*(1+ref.plane("half", bands[j])[0]))/w
        lower_base = max(F(-3, 8), v)
        cost = b.base(lower_base, lower_base**2) + F(5, 2)*max(0, v)**8
        if not any(energies[j]):
            cost = min(cost, ref.P)
        return floor(unit*w*cost)

    @cache
    def other(j, w):
        return floor(unit*residual(bands[j], energies[j], w))

    def plan(rows, side, rest):
        return (group(rows) + halves(side)
                + sum(other(j, weights()[block, "residual", k]) for k, j in enumerate(rest)))

    return F(min(plan(*allocation) for allocation in placements(block)), unit)


def report():
    archive = read()
    table = (b.ROOT/"sharedtail/trial_score.log").read_text().splitlines()
    bound = {x[0]: int(x[4]) for x in map(str.split, table[1:71])}
    assert bound.keys() == archive.keys()
    print("history bound_ppb lower_ppb unpaid_upper_ppb")
    payments = []
    for name, data in sorted(archive.items()):
        value = sum(lower(r, data[80*r:80*r+80]) for r in range(30))
        paid = floor(b.PPB*min(1, value))
        owed = max(0, bound[name]-paid)
        print(name, bound[name], paid, owed)
        payments.append(owed)
    print("zero upper", payments.count(0), "within reference room",
          sum(x <= 58_503 for x in payments), "max", max(payments))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

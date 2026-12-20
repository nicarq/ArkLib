from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil
from sys import path

from placements import EDGE, EXTRA, ROOT, SLOPE, chosen, t

path[:0] = [str(ROOT / "signed"), str(ROOT)]
import high
import quote
from old_cells import shape
from signed import control

if not __debug__:
    raise RuntimeError("Use assertions.")


@cache
def source():
    return dict(zip(t.GRIDP, high.source_bounds(), strict=True))


@cache
def cells(p, even):
    old = t.earlier(p)
    r, u, q = source()[p]
    h = 224 * min(64, (83776 + 3 * 31 * 16 * 110 * q) / 126976)
    any_cell = (14336, t.PEAK)
    return (
        old[0],
        old[1],
        (h, min(t.PEAK, 8 * h)),
        old[3] if even else any_cell,
        any_cell,
        old[5],
        (u, r),
        (224, 1792),
        any_cell,
        (0, 0),
    )


def estimate(p, profile, blocks):
    counts, even = profile
    prices = cells(p, even)
    assert 11 <= blocks <= 13 and sum(counts) + 2 * blocks == 60
    u, r = (
        sum(n * x[i] for n, x in zip(counts, prices, strict=True)) for i in range(2)
    )
    w, z = t.new_cells(p, 2 * blocks)
    return t.K * r, t.K * t.root((2 * u + w) * z, 2), t.LO + SLOPE * (u + w)


@cache
def bounds(counts, even):
    n = (60 - sum(counts)) // 2
    return t.combined((counts, even), n, estimate, EDGE, 14)


def cases(mode):
    rows = Counter()
    for j in range(512):
        i = sum(j >= s for s in (80, 240, 272))
        row = list(shape((171 * (j - 2)) % 512))
        n = len(chosen(j, mode))
        row[6] += 2 * (13 - n)
        rows[(i, tuple(row))] += 1
    return rows


def input_checks():
    t.parity()
    quote.schedule()
    assert quote.DENS == F(201, 200) and quote.TRANS == F(200, 199)
    assert t.BETA == F(37, 25000)
    assert ((t.S - quote.G / 5) / t.S) ** 4096 < F(1, 2**490)
    control.distribution_values = control.distribution(128)
    control.half_values = control.distribution(64)
    direct = quote.total_cost()
    response = quote.total_cost(True)
    assert direct[24] <= F(202690, 10**6)
    return direct, response


def report():
    direct, response = input_checks()
    ds, rs = map(quote.denoms, (direct, response))
    guard, charge = map(control.guard, (control.costs(), control.costs(True)))
    values = list(map(control.prices, range(4)))

    @cache
    def checked(i, counts, even):
        data = bounds(counts, even)
        y, e = quote.price_bounds(i, data, ds, rs)
        j, l = control.compare_bounds(i, data, guard, charge, values[i])
        assert 0 <= j <= y and 0 <= l <= e
        return y, e, j, l

    first = EXTRA + F(1, 2**490)
    second = EXTRA * 5 * quote.TRANS * t.S / quote.G
    print("ppb ceilings including exceptional prefixes")
    for even in (False, True):
        for mode in ("eleven", "split", "twelve", "all"):
            totals = [first, second, first, second]
            rows = cases(mode)
            assert sum(rows.values()) == 512
            for (i, row), n in rows.items():
                factor = quote.TRANS * t.BETA * t.M[i] * n / quote.G
                for k, value in enumerate(checked(i, row, even)):
                    totals[k] += factor * value
            a, b, c, d = [ceil(t.PROB * z) for z in totals]
            assert (a, b) == (c, d)
            print(
                "even",
                even,
                "mode",
                mode,
                "exhaustion",
                a,
                "response",
                b,
                "best",
                min(a, 3704842 + b),
                flush=True,
            )
            assert b <= 113000 and min(a, 3704842 + b) < 4_000_000
    print(
        "distinct profiles and integrations",
        bounds.cache_info().currsize,
        checked.cache_info().currsize,
    )


if __name__ == "__main__":
    report()

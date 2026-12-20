from fractions import Fraction as F
from functools import cache
from math import ceil

from wide_guard import (
    BASE_LOSS,
    CAP,
    carried,
    direct_guard,
    empty_budget,
    envelopes,
    extra_tail,
    full,
    inverse,
    maximum,
    quote,
    t,
    weights,
)
from wide_layout import WIDTHS, height, layouts


@cache
def costs(p, counts, d):
    prices = list(full.cells(p, False))
    h = 224 * min(64, (83776 + 3 * 31 * 16 * d * full.source()[p][2]) / 126976)
    prices[2] = h, min(t.PEAK, 8 * h)
    u, r = (
        sum(n * pair[j] for n, pair in zip(counts, prices, strict=True))
        for j in range(2)
    )
    w, z = t.new_cells(p, 10)
    b = carried.SCALE * (r + t.root(w * z, 2))
    return carried.EDGE * b + 11, t.up(carried.SLOPE * (u + w))


@cache
def event_bounds(width, e0, counts):
    rows = []
    for mass in t.GRIDP:
        p = min(mass, F(1, 8))
        delta, level = costs(p, counts, height(width, e0))
        rows.append((*[t.up(x + delta) for x in envelopes(5 + e0, mass)], level))
    return tuple(zip(*rows, strict=True))


@cache
def profiles(width, e0, counts):
    return tuple(
        t.tops(list(row), cap)
        for row, cap in zip(
            event_bounds(width, e0, counts),
            (CAP, CAP, CAP, t.HI - carried.ORIGIN),
            strict=True,
        )
    )


@cache
def col(width, e0, i, k, split, state, counts):
    normal, weak, plain, heights = profiles(width, e0, counts)
    norm = {"normal": normal, "weak": weak, "none": plain, "empty": plain}[state]
    fee = joint = F()
    for mass, x, z, w, d, r in quote.join(
        norm, heights, weights(i, k, split), direct_guard(width, e0), inverse(True)
    ):
        rate = (
            empty_budget(i)
            if state == "empty"
            else t.ceiling(i, max(t.LO, carried.ORIGIN + z))
        )
        ratio = t.up((x / rate) ** 4, 10**13)
        joint += mass * w * t.up(d * ratio, 10**12)
        fee += mass * w * t.up(r * max(0, ratio - 1), 10**12)
    mult = t.PROB * quote.TRANS * t.BETA / quote.G
    return joint * mult, fee * mult


def losses():
    amount = BASE_LOSS + extra_tail()
    return (
        amount + F(1, 2**490)
    ) * t.PROB, amount * 5 * quote.TRANS * t.S * t.PROB / quote.G


def prices(width, e0, evaluator):
    for zero, shape, indices in layouts(width, e0):
        direct, fee = losses()
        for params, n in shape.items():
            x, y = evaluator(width, e0, *params)
            direct += n * x
            fee += n * y
        yield zero, ceil(direct), ceil(fee), indices


def report(width, e0):
    print(
        "width",
        width,
        "E0 nonzero",
        e0,
        "rows",
        height(width, e0),
        "guard",
        *maximum(width, e0),
        flush=True,
    )
    data = list(prices(width, e0, col))
    assert sum(len(r[-1]) for r in data) == 2560
    assert max(row[1] for row in data) < 4000000
    print("row sets", len(data), "deletions", len({row[0] for row in data}))
    for name, k in (("direct", 1), ("response", 2)):
        row = max(data, key=lambda r: r[k])
        print(
            name,
            row[k],
            "ppb, first interval start",
            row[-1][0],
            "empty blocks",
            *row[0],
            flush=True,
        )


if __name__ == "__main__":
    for width in WIDTHS:
        for e0 in (False, True):
            report(width, e0)
    print("price integrals", col.cache_info().currsize)

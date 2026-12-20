from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil
from os import environ
from pathlib import Path
from sys import path

SRC = Path(environ.get("SRC", Path(__file__).resolve().parents[1])).resolve()
path.insert(0, str(SRC / "fiveactive"))

from five_inputs import carried, full, quote, t

from single_side import moments
from sparse_allowance import direct_guard, empty_budget, image_price, reserve
from sparse_layout import layouts

CAP = 51000
BASE_LOSS = F(432, 10**12) + F(1, 2**39)


@cache
def costs(p, counts):
    prices = list(full.cells(p, False))
    h = 224 * min(64, (83776 + 3 * 31 * 16 * 52 * full.source()[p][2]) / 126976)
    prices[2] = h, min(t.PEAK, 8 * h)
    u, r = (
        sum(n * pair[j] for n, pair in zip(counts, prices, strict=True))
        for j in range(2)
    )
    w, z = t.new_cells(p, 10)
    b = carried.SCALE * (r + t.root(w * z, 2))
    return carried.EDGE * b + 11, t.up(carried.SLOPE * (u + w))


@cache
def envelopes(late_count, p):
    (mu, _, _, f), _, low4 = moments(late_count, p, False)
    (first, second, _, fourth), middle4, _ = moments(late_count, p, True)
    carry = carried.LOW * (16 * t.root(middle4, 4, t.SCALE) + t.root(low4, 4, t.SCALE))
    common = fourth + F(4, 1000) * t.root(f**3, 4)
    normal = common + 6 * 157353 * second + 4 * 4300000 * mu + 3 * 157353**2
    variance = 4 * 56**2 * 380
    third = 4 * 56**3 * 5154
    fourth_opening = 56**4 * (4 * 331600 + 36 * 380**2)
    weak = (
        common
        + 6 * variance * second
        + 4 * third * first
        + fourth_opening
        + 4 * 4 * 56**3 * 4 * mu
    )
    return tuple(t.root(x, 4, t.SCALE) + carry for x in (normal, weak, fourth))


@cache
def event_bounds(late_count, counts):
    rows = []
    for mass in t.GRIDP:
        p = min(mass, F(1, 8))
        delta, height = costs(p, counts)
        rows.append((*[t.up(x + delta) for x in envelopes(late_count, mass)], height))
    return tuple(zip(*rows, strict=True))


@cache
def profiles(late_count, counts):
    return tuple(
        t.tops(list(row), cap)
        for row, cap in zip(
            event_bounds(late_count, counts),
            (CAP, CAP, CAP, t.HI - carried.ORIGIN),
            strict=True,
        )
    )


@cache
def col(late_count, i, k, state, counts):
    normal, weak, plain, heights = profiles(late_count, counts)
    norm = {"normal": normal, "weak": weak, "none": plain, "empty": plain}[state]
    _, response = carried.costs()
    direct = direct_guard()
    fee = joint = F()
    for mass, x, z, w, d, r in quote.join(
        norm, heights, image_price(i, k), direct, response
    ):
        rate = (
            empty_budget(i)
            if state == "empty"
            else t.ceiling(i, max(t.LO, carried.ORIGIN + z))
        )
        ratio = t.up((x / rate) ** 4, 10**13)
        joint += mass * w * t.up(d * ratio, 10**12)
        fee += mass * w * t.up(r * max(0, ratio - 1), 10**12)
    mult = t.PROB * quote.TRANS * t.BETA * t.M[i] / quote.G
    return joint * mult, fee * mult


def prices(e0):
    late_count = 5 + int(e0)
    for zero, shape, indices in layouts(e0):
        direct = (BASE_LOSS + F(1, 2**490)) * t.PROB
        fee = BASE_LOSS * 5 * quote.TRANS * t.S * t.PROB / quote.G
        for params, n in shape.items():
            x, y = col(late_count, *params)
            direct += n * x
            fee += n * y
        base = reserve(zero)[2]
        yield zero, ceil(direct), ceil(fee), base, base + ceil(fee), indices


def report(e0):
    data = list(prices(e0))
    assert len(data) == 119 and sum(len(r[-1]) for r in data) == 2560
    print("E0 nonzero", e0, "layouts", len(data))
    for name, k in (("direct", 1), ("response", 2), ("reference", 3), ("combined", 4)):
        row = max(data, key=lambda r: r[k])
        print(
            name,
            row[k],
            "ppb, first interval start",
            row[-1][0],
            "empty blocks",
            *row[0],
        )
    assert max(row[1] for row in data) < 4000000


@cache
def from_end(late_count, counts, index):
    values = event_bounds(late_count, counts)[index]
    cap = t.HI - carried.ORIGIN if index == 3 else CAP
    return full.control.list_check(list(values), cap)


def endpoints(row):
    out = {}
    p = F()
    for value, weight in row:
        p += weight
        out[p] = value
    assert p == 1
    return out


@cache
def reverse(late_count, i, k, state, counts):
    kind = {"normal": 0, "weak": 1, "none": 2, "empty": 2}[state]
    bins = (
        from_end(late_count, counts, kind),
        from_end(late_count, counts, 3),
        endpoints(direct_guard()),
        endpoints(carried.costs()[1]),
        endpoints(image_price(i, k)),
    )
    prev = [None] * 5
    direct = fee = F()
    for hi, lo in pairwise(sorted({0}.union(*bins), reverse=True)):
        prev = [b.get(hi, x) for b, x in zip(bins, prev, strict=True)]
        norm, z, d, r, w = prev
        h = max(t.LO, carried.ORIGIN + z)
        if state == "empty":
            budget = empty_budget(i)
        else:
            (x, a), (y, b) = next(
                (a, b) for a, b in pairwise(t.tariff(i)) if a[0] <= h <= b[0]
            )
            budget = a + (b - a) * (h - x) / (y - x)
        ratio = (norm / budget) ** 4
        direct += (hi - lo) * w * d * t.up(ratio, 10**18)
        fee += (hi - lo) * w * r * t.up(max(0, ratio - 1), 10**18)
    mult = t.PROB * quote.TRANS * t.BETA * t.M[i] / quote.G
    return direct * mult, fee * mult


def verify(e0):
    for (_, shape, _), (_, a, b, *_) in zip(layouts(e0), prices(e0), strict=True):
        direct = (BASE_LOSS + F(1, 2**490)) * t.PROB
        fee = BASE_LOSS * 5 * quote.TRANS * t.S * t.PROB / quote.G
        for key, n in shape.items():
            x, y = reverse(5 + int(e0), *key)
            direct += n * x
            fee += n * y
        assert (a, b) == (ceil(direct), ceil(fee))


if __name__ == "__main__":
    for flag in (False, True):
        report(flag)
        verify(flag)
    print("reverse integrations", reverse.cache_info().currsize)

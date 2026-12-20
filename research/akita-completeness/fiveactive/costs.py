from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil

from five_inputs import book, carried, full, quote, t
from five_moments import bound, signed
from weak import excess
from witnesses import BASE_LOSS

ETA = carried.EDGE
CAP = 51000


def placements(kind):
    out = Counter()
    for j in range(512):
        i = sum(j >= b for b in (80, 240, 272))
        middle, high = (171 * (j - d) % 512 for d in (1, 2))
        counts = list(full.shape(high))
        dense = middle >= 448
        edge = dense or high >= 448
        counts[6] += 2 + dense
        counts[5] -= dense
        if kind == "pairs":
            groups = (12,) + (2,) * 5 + ((1,) * (2 - dense) if edge else (2,))
        else:
            groups = (13, 3, 3, 3) + ((1,) * (2 - dense) if edge else (2,))
        assert min(counts) >= 0 and sum(counts) == 36 and sum(groups) + dense == 24
        out[i, tuple(counts), groups, dense, 96 <= j < 112] += 1
    return out


@cache
def resources(counts, groups, dense, even):
    last = t.LAST
    cap = sum(counts) * t.PEAK
    sums = [last * cap**k for k in (2, 4, 6)]
    out = []
    for p in reversed(t.GRIDP):
        if p > F(1, 8):
            out.append(out[-1])
            continue
        sums = [s + (p - last) * cap**k for s, k in zip(sums, (2, 4, 6))]
        prices = full.cells(p, even)
        u, r = (
            sum(k * price[j] for k, price in zip(counts, prices, strict=True))
            for j in range(2)
        )
        w, z = map(sum, zip(*(t.new_cells(p, n) for n in groups), strict=True))
        if dense:
            w += prices[5][0]
            z += 8 * prices[5][1]
        assert p >= last and cap >= r
        last, cap = p, r
        d = tuple(
            carried.SCALE**k * t.root(s / p, 2, t.SCALE) for k, s in enumerate(sums, 1)
        )
        b = carried.SCALE * t.root((2 * u + w) * z, 2)
        out.append((*d, b, t.up(carried.SLOPE * (u + w))))
    return out[::-1]


@cache
def profiles(kind, counts, groups, dense, even, weak=None):
    rows = []
    data = resources(counts, groups, dense, even)
    for p, (d1, d2, d3, b, h) in zip(t.GRIDP, data, strict=True):
        (mu, v, w, _), _, low4 = bound(kind, min(p, F(1, 8)))
        s, f, middle4 = signed(kind, min(p, F(1, 8)))
        second = s + 2 * mu * d1 + d2
        core = f + 4 * w * d1 + 6 * v * d2 + 4 * ETA**2 * mu * d3 + ETA**4 * d2**2
        n = book.NPT
        point = (
            core
            + F(4, 1000) * t.root(core**3, 4)
            + 6 * n * second
            + 8 * n * 397 * mu
            + 3 * n**2
        )
        if weak:
            point += excess(weak, min(p, F(1, 8)), core)
        carry = carried.LOW * (
            16 * t.root(middle4, 4, t.SCALE) + t.root(low4, 4, t.SCALE)
        )
        delta = ETA * b + 11 + carry
        rows.append(
            (
                t.up(t.root(point, 4, t.SCALE) + delta),
                t.up(t.root(core, 4, t.SCALE) + delta),
                h,
            )
        )
    assert all(all(x <= y for x, y in zip(a, b)) for a, b in pairwise(rows))
    return rows


@cache
def integrate(kind, i, counts, groups, dense, even, weak=None):
    rows = profiles(kind, counts, groups, dense, even, weak)
    norms = t.tops([a if i < 2 else b for a, b, h in rows], CAP)
    centers = t.tops([h for a, b, h in rows], t.HI - carried.ORIGIN)
    direct, response = carried.costs()
    total = fee = F(0)
    for mass, x, z, w, d, r in quote.join(
        norms, centers, carried.quantile(i), direct, response
    ):
        ratio = t.up((x / t.ceiling(i, max(t.LO, carried.ORIGIN + z))) ** 4, 10**13)
        total += mass * w * t.up(d * ratio, 10**12)
        fee += mass * w * t.up(max(F(0), ratio - 1) * r, 10**12)
    return total, fee


def prices(kind, even, weak=None):
    loss = BASE_LOSS
    direct = loss + F(1, 2**490)
    response = loss * 5 * quote.TRANS * t.S / quote.G
    for (i, counts, groups, dense, fragile), n in placements(kind).items():
        x, y = integrate(
            kind, i, counts, groups, dense, even, weak if fragile else None
        )
        mult = quote.TRANS * t.BETA * t.M[i] * n / quote.G
        direct += mult * x
        response += mult * y
    return tuple(ceil(t.PROB * x) for x in (direct, response))


if __name__ == "__main__":
    for source in ("pairs", "triple"):
        for even in (False, True):
            for rank in (None, 5, 6, 7, 8, 12, 16):
                a, b = prices(source, even, weak=rank)
                print(
                    source,
                    "even",
                    even,
                    "rank",
                    rank,
                    "direct",
                    a,
                    "response",
                    b,
                    "plus reserve",
                    3704842 + b,
                    flush=True,
                )

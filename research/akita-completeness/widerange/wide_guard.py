from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil, comb
from sys import path

from wide_layout import SRC, band, layouts, removed

path[:0] = [str(SRC / "fiveactive"), str(SRC)]

from five_inputs import carried, full, quote, t
from sparse_allowance import ORDER, empty_budget, group_bound
from sparsecost.replay import BASE_LOSS, CAP, endpoints, envelopes
from splitprice.split import DENSITY, norms

__all__ = [
    "BASE_LOSS",
    "CAP",
    "carried",
    "direct_guard",
    "empty_budget",
    "endpoints",
    "envelopes",
    "extra_tail",
    "full",
    "inverse",
    "maximum",
    "quantities",
    "quote",
    "t",
    "weights",
]


@cache
def cost_grid(i, k):
    m = t.M[i]
    assert 0 < k <= m
    return tuple(1 + t.P[i][(e * k + m - 1) // m] for e in range(14337))


@cache
def half_cdf():
    return list(accumulate(quote.half_grid()))


@cache
def site_quantile(i, k, split):
    cdf = half_cdf() if split else quote.CDF
    vals = cost_grid(i, k)
    ans = [(vals[-1], quote.MINP)]
    for a, b in reversed(list(pairwise(t.GRIDP))):
        e = bisect_left(cdf, ceil(cdf[-1] * (1 - b / quote.DENS)))
        ans.append((vals[e], a - b))
    return ans


@cache
def weights(i, k, split):
    m = t.M[i]
    if not split:
        return [(m * w, mass) for w, mass in site_quantile(i, k, False)]
    assert i == 0 and m == 5
    return [
        (F(m * ((k - 1) * w + h), k), mass)
        for mass, w, h in quote.join(
            site_quantile(i, k, False), site_quantile(i, k, True)
        )
    ]


@cache
def on_half(k):
    freq = quote.half_grid()
    m = t.M[0]
    values = [(x * m + k - 1) // k for x in cost_grid(0, k)]
    avg = ceil(F(sum(n * w for n, w in zip(freq, values, strict=True)), sum(freq)))
    return avg, [
        ceil(
            abs(
                F(
                    sum(n * (w - avg) ** r for n, w in zip(freq, values, strict=True)),
                    sum(freq),
                )
            )
        )
        for r in range(ORDER + 1)
    ]


@cache
def split_group(group):
    assert len(group) == 8
    mu = 0
    z = [1] + [0] * ORDER
    for i, k in group:
        assert i == 0
        mean, x = on_half(k)
        mu += mean
        z = [
            sum(comb(r, j) * x[j] * z[r - j] for j in range(r + 1))
            for r in range(ORDER + 1)
        ]
    return mu, tuple(ceil(t.root(quote.DENS * z[r], r)) for r in range(2, ORDER + 1, 2))


@cache
def quantities(zero):
    counter = removed(zero)
    mu = 0
    upper = [0] * (ORDER // 2)
    for b, g in enumerate(quote.blocks()):
        if b in zero:
            continue
        start = 80 * b if b < 29 else 2320 + 8 * (b - 29)
        cols = [(240 + l) % 512 for l in range(start, start + len(g))]
        bands = [band(j) for j in cols]
        assert sorted(bands) == sorted(g)
        group = tuple(
            sorted((i, t.M[i] - counter[j]) for i, j in zip(bands, cols, strict=True))
        )
        if 29 <= b < 33:
            assert all(j < 32 for j in cols)
            mean, bounds = split_group(group)
        else:
            mean, bounds = group_bound(group)
        mu += mean
        upper = [a + b for a, b in zip(upper, bounds, strict=True)]
    return (mu, *upper)


@cache
def inverse(credit):
    return quote.denoms(norms(4, credit))


@cache
def maximum(width, e0):
    return tuple(
        max(r)
        for r in zip(*(quantities(z) for z, _, _ in layouts(width, e0)), strict=True)
    )


@cache
def direct_guard(width, e0):
    mu, *bounds = maximum(width, e0)
    old = inverse(False)
    bars = [old[0]]
    for (p, q), (v, mass) in zip(
        reversed(list(pairwise(t.GRIDP))), old[1:], strict=True
    ):
        assert p - q == mass
        reach = min(
            x * t.root(1 / q, r, 10**6)
            for r, x in zip(range(2, ORDER + 1, 2), bounds, strict=True)
        )
        reach = min(reach, F(503, 1000) * bounds[0] / q)
        gap = t.S - quote.ALPHA * (mu + reach)
        bars.append((min(v, quote.G / gap) if gap > 0 else v, mass))
    return bars


def extra_tail():
    assert F(10**10, 10**10 - 15) * F(2**32, t.Q) ** 1280 <= DENSITY <= quote.DENS
    return (norms(4, False)[24] / quote.GUARD) ** 24

from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, isqrt

from five_inputs import carried, quote, t

from sparse_layout import band, layouts, removed


@cache
def image_price(i, k):
    m = t.M[i]
    assert 0 < k <= m
    if k == m:
        return carried.quantile(i)
    ans = [(1 + t.P[i][ceil(F(k * 14336, m))], quote.MINP)]
    for a, b in reversed(list(pairwise(t.GRIDP))):
        e = bisect_left(quote.CDF, ceil(quote.MASS * (1 - b / quote.DENS)))
        ans.append((1 + t.P[i][ceil(F(e * k, m))], a - b))
    return ans


@cache
def cost(i, k):
    m = t.M[i]
    vals = [t.P[i][(e * k + m - 1) // m] + 1 for e in range(14337)]
    a, b = [
        F(sum(u * v**r for u, v in zip(quote.COUNTS, vals)), 16**128) for r in (1, 2)
    ]
    return a * m / k, (b - a * a) * m * m / (k * k)


@cache
def reserve(zero):
    counter = removed(zero)
    mu = F()
    sigma = 0
    for index, g in enumerate(quote.blocks()):
        if index in zero:
            continue
        start = 80 * index if index < 29 else 2320 + 8 * (index - 29)
        var = F()
        for l in range(start, start + len(g)):
            j = (240 + l) % 512
            i = band(j)
            k = t.M[i] - counter[j]
            mean, s = cost(i, k)
            mu += mean
            var += s
        sigma += isqrt(ceil(var * quote.DENS)) + 1
    gap = t.S - quote.ALPHA * mu
    fee = (
        quote.TRANS
        * t.BETA
        * (
            mu / gap
            + t.S
            / gap**2
            * (F(503, 1000) * sigma + 4 * quote.ALPHA * sigma**2 / quote.G)
        )
    )
    return ceil(mu), sigma, ceil((fee + (F(2167, 7500)) ** 24 + F(6, 10**12)) * t.PROB)


ORDER = 8


@cache
def moments(i, k):
    m = t.M[i]
    assert 0 < k <= m
    vals = [(m * (t.P[i][(e * k + m - 1) // m] + 1) + k - 1) // k for e in range(14337)]
    mean = ceil(
        F(sum(x * w for x, w in zip(vals, quote.COUNTS, strict=True)), quote.MASS)
    )
    return mean, [
        ceil(
            abs(
                F(
                    sum(
                        (x - mean) ** r * w
                        for x, w in zip(vals, quote.COUNTS, strict=True)
                        if w
                    ),
                    quote.MASS,
                )
            )
        )
        for r in range(ORDER + 1)
    ]


@cache
def group_bound(group):
    mu = 0
    z = [1] + [0] * ORDER
    for i, k in group:
        mean, x = moments(i, k)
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
        mean, bounds = group_bound(group)
        mu += mean
        upper = [a + b for a, b in zip(upper, bounds, strict=True)]
    return (mu, *upper)


@cache
def direct_guard():
    maxes = [
        max(y)
        for y in zip(
            *(quantities(zero) for e0 in (False, True) for zero, _, _ in layouts(e0)),
            strict=True,
        )
    ]
    mu, *bounds = maxes
    old, _ = carried.costs()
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


@cache
def empty_budget(i):
    assert i == 1
    prices = []
    for k, (n, d) in enumerate(t.wall(i, t.LIMIT)):
        if not n:
            continue
        den = 1 + isqrt(isqrt((n * 25000 * 10**32 - 1) // (37 * d)))
        prices.append((k + 4816 - t.HI) * 10**12 // den)
    answer = F(min(prices), 10**4)
    assert answer > t.ceiling(i, t.LO)
    return answer

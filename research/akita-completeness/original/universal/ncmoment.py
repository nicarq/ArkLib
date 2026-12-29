import itertools
from collections import Counter
from math import ceil

from nweighted import D, L, exp, ln


def costs_power(costs):
    bins = Counter()
    for m in range(1, 108):
        for q in range(1, 150):
            bits = m + q - int(m == 107) - int(q == 149)
            bins[costs[q][m - 1]] += 1 << (256 - bits)
    assert sum(bins.values()) == 1 << 256
    assert all(
        all(x <= y for x, y in itertools.pairwise(row)) for row in costs.values()
    )
    assert all(
        all(x <= y for x, y in zip(costs[q], costs[q + 1])) for q in range(1, 149)
    )
    for slope in (
        250,
        325,
        350,
        375,
        400,
        425,
        450,
        475,
        500,
        525,
        550,
        575,
        600,
        650,
        700,
        800,
        900,
        1000,
    ):
        z = (
            D("1.10")
            * sum(ww * exp(L * slope * t / (4 * 10**12)) for t, ww in bins.items())
            / 2**256
        )
        print(
            "moment",
            slope,
            ceil(1000 * ln(z) / D(".6931471805599453")) / 1000,
            flush=True,
        )

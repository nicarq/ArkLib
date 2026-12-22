from fractions import Fraction as F
from functools import cache
from math import ceil, lcm

from allowance import fees
from choices import DELTA, EXCEPTION, RETRY
from circle import peak
from expanded import extra, rows, width, worst
from groups import CELLS, REF, SUM, TARIFF, physical
from halves import error, labels
from hinge import density, earlier
from lane_rates import combined
from partners import supplements
from payments import TERMS, envelopes, split_price
from schedule import PPB, hinges
from tariffs import spec
from widths import INCREMENTS

from placement import BLOCKS, responses
from reference import half


@cache
def monomial(degree):
    assert len(half) == 7169 and len(spec) == 8 and sum(half) == 2**256
    y = F(
        sum(n * (2 * j - 4816) ** degree for j, n in enumerate(half)),
        sum(half) * 400**degree,
    )
    norm = sum(x**degree for x in spec) / 8
    return y, norm


@cache
def individual(case, i, w):
    alpha, _, center, _ = TERMS[case]
    m = 64 * CELLS[i]
    lines = [
        (
            F(alpha, 1000) * s / (1000 * m),
            w * (b + F(alpha * center, 10**6) * s) - F(alpha * REF[i], 10**9 * m) * s,
        )
        for s, b in hinges()
    ]
    denom = lcm(*(x.denominator for row in lines for x in row))
    table = TARIFF[i]
    assert len(table) == 14337
    slopes = [(int(denom * s), int(denom * b)) for s, b in lines]
    at, edge = max(slopes, key=lambda row: row[0] * table[4816] + row[1])
    lift = ceil(w * denom / 10**5)
    p0 = at * table[4816] + edge + lift
    p1 = at * (table[5016] - table[4616])
    values = [max(s * t + b for s, b in slopes) for t in table]
    assert p0 >= values[4816] and min(values) >= 0
    a, b = F(p0, denom), F(p1, denom)
    out = []
    for k in (4, 6):
        c = F(0)
        for j, y in enumerate(values, start=-4816):
            gap = 400 * (y - p0) - p1 * j
            if gap > 0:
                assert j
                c = max(c, F(gap * 400 ** (k - 1), denom * j**k))
        assert all(
            (400 * (y - p0) - p1 * j) * 400 ** (k - 1) * c.denominator
            <= c.numerator * denom * j**k
            for j, y in enumerate(values, start=-4816)
        )
        z, n = monomial(k)
        mean = a + b * monomial(1)[0] + c * z
        norm = abs(a) + abs(b) * monomial(1)[1] + c * n
        assert mean >= 0
        out.append((mean, norm))
    return out


def plane(case, i, w, x):
    return earlier * min(
        density * mean + F(1, 2**x) * norm for mean, norm in individual(case, i, w)
    )


@cache
def prices(b, d, omit):
    o = omit if b == 9 else 0
    values = combined(b, d)
    return tuple(
        min(85, x) if x < 143 else 143 for x in values[o : o + rows(b)] if x != 201
    )


def maximum(cap, omit, charge):
    @cache
    def best(available, tiers):
        if not tiers:
            return 0
        return max(
            charge(i, tiers[0]) + best(available[:k] + available[k + 1 :], tiers[1:])
            for k, i in enumerate(available)
            if not k or available[k - 1] != i
        )

    table = []
    for b in range(12):
        row = [0]
        for d in range(cap + 1):
            limit = d
            if b == 9 and not omit:
                limit = min(25, d)
            if omit and b not in (8, 9, 10):
                assert labels(b).isdisjoint(labels(9))
                limit = min(d, cap - 26)
            t = prices(b, limit, omit)
            row.append(max(row[-1], best(tuple(sorted(physical(b))), t)))
        table.append(row[1:])
    return peak(table)


def estimate(cap, omit):
    assert 0 <= cap <= 38 and (omit == 0 or (cap >= 26 and omit == 2))
    if omit:
        assert rows(9) == 10 and all(
            combined(b, d)[0] == 201 for b in (2, 3) for d in range(cap - 26 + 1)
        )
    case = 9 if omit else 0
    ell, p, q = envelopes(case)

    @cache
    def extra_weight(i, x):
        assert x >= 29
        value = next(
            a
            for y, a in (
                (36, 122),
                (43, 80),
                (50, 45),
                (64, 38),
                (80, 14),
                (143, 7),
                (144, 0),
            )
            if x < y
        )
        return INCREMENTS[i] + value * 10**6

    assert SUM + worst([width(i) for i in range(5)], BLOCKS) == 779460356
    k = 779460356 + maximum(cap, omit, extra_weight) + 8 * omit * 4 * 10**6
    prior = sum(fees(F(SUM, k), p)[:5])
    weights = [F(width(i), k) for i in range(5)]
    units = [extra(i, w, p) for i, w in enumerate(weights)]
    assert min(units) >= 0
    base = F(k - SUM, k) * p[0] + worst(units, BLOCKS)

    @cache
    def rise(i, x):
        w = weights[i] + F(extra_weight(i, x), k)
        if x < 50:
            return max(0, plane(case, i, w, x) - w * p[0] - units[i])
        values = (p,) if x == 143 else (p, q)
        return max(0, min(split_price(i, w, x, t) for t in values) - units[i])

    more = maximum(cap, omit, rise)
    early = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in ((3, 96), (3, 100), (0, 96))
    )
    exclusions = earlier * (F(60, 2**100) + F(10, 2**28))
    companion = sum(supplements(9, omit, F(4 * 10**6, k), p)) if omit else 0
    x = responses(ell, cap >= 20)
    charges = [prior, base, more, early, late, exclusions, companion]
    y = ceil(PPB * sum(charges))
    bound = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(x + y, PPB))))
    print(cap, omit, k, *[ceil(PPB * t) for t in charges], y, x, bound, flush=True)
    return bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(
        "cap, omitted, denominator, prior, base, increases, early, late, exclusions, companions, Y, X, probability in ppb"
    )
    for d in (15, 19, 20, 25, 32, 36, 38):
        assert estimate(d, 0) < 4000000
        if d >= 26:
            assert estimate(d, 2) < 4000000

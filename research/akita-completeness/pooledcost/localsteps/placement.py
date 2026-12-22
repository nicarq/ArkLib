from fractions import Fraction as F
from functools import cache
from math import ceil

from allowance import fees
from choices import (
    DELTA,
    EXCEPTION,
    LOSS,
    RETRY,
    apply,
    front,
    integrate_response,
    response,
)
from circle import peak
from expanded import extra, rows, width, worst
from groups import SUM, physical
from halves import error
from hinge import earlier
from payments import envelopes, split_price
from row_rates import ranks
from schedule import PPB
from widths import INCREMENTS

BLOCKS = (*range(12), 14, 15, 29)


@cache
def profile(b, d):
    combined = zip(ranks(b, d, False), ranks(b, d, True), strict=True)
    tiers = [min(x, 85) if x < 143 else 143 for x, y in combined if x < 143 or y < 14]
    assert tiers == sorted(tiers) and all(x >= 54 for x in tiers)
    return tuple(tiers[: rows(b)])


def increase(bits):
    return (40 if bits < 64 else 20 if bits < 80 else 10 if bits < 143 else 0) * 10**6


def placement(cap, charge):
    @cache
    def best(b, tiers):
        classes = physical(b)

        @cache
        def choose(ix, available):
            if ix == len(tiers):
                return 0
            return max(
                charge(i, tiers[ix])
                + choose(ix + 1, available[:k] + available[k + 1 :])
                for k, i in enumerate(available)
                if not k or available[k - 1] != i
            )

        return choose(0, tuple(sorted(classes)))

    table = []
    for b in range(12):
        costs = [0]
        for d in range(cap + 1):
            costs.append(max(costs[-1], best(b, profile(b, d))))
        table.append(costs[1:])
    return peak(table)


@cache
def reserve(i, bits):
    return INCREMENTS[i] + increase(bits)


@cache
def responses(ell, large):
    cases = [(0, 0), *front()] if large else [(0, 0)]
    return max(
        ceil(
            PPB * (LOSS + apply(integrate_response(case), lambda x: response(ell * x)))
        )
        for case in cases
    )


def pay(cap):
    ell, p, q = envelopes(0)
    initial = SUM + worst([width(i) for i in range(5)], BLOCKS)
    assert initial == 779460356 and 9 <= cap <= 20
    k = initial + placement(cap, reserve)
    weights = [F(width(i), k) for i in range(5)]
    units = [extra(i, w, p) for i, w in enumerate(weights)]
    assert min(units) >= 0
    prior = sum(fees(F(SUM, k), p)[:5])
    base = worst(units, BLOCKS) + F(k - SUM, k) * p[0]

    @cache
    def supplement(i, bits):
        w = weights[i] + F(reserve(i, bits), k)
        polys = (p,) if bits == 143 else (p, q)
        return max(0, min(split_price(i, w, bits, a) for a in polys) - units[i])

    upgrades = placement(cap, supplement)
    early = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    last = 91 if cap == 20 else 95
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in ((3, 96), (3, 107), (0, last))
    )
    point = 34 if cap <= 12 else 29 if cap <= 15 else 21
    mask = 29 if cap == 20 else 41
    other = 54 if cap == 20 else 80
    excluded = earlier * (
        F(50, 2**other) + 10 * sum(F(1, 2**e) for e in (40, point, mask, 120))
    )
    charges = prior, base, upgrades, early, late, excluded
    y = ceil(PPB * sum(charges))
    x = responses(ell, cap == 20)
    assert x == (707748 if cap == 20 else 548724)
    joint = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(x + y, PPB))))
    print(cap, k, *(ceil(PPB * z) for z in charges), y, x, joint, flush=True)
    return joint


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(
        "cap, weight denominator, prior, base, increases, early, late, exclusions, Y, X, joint in ppb"
    )
    for k in range(9, 21):
        assert pay(k) <= 1128782

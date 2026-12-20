"""Bound all word-weight multisets from the local relation eliminations."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import ceil, comb

import allowance as b
from allowance import ref

INITIAL = (1,)*32 + (2,)*96
DIGIT = tuple(F(sum((2*i*i-43)**n for i in range(-8, 8)), 16*800**n)
              for n in range(13))


def merges(weights):
    for a, c in combinations_with_replacement(sorted(set(weights)), 2):
        row = list(weights)
        row.remove(a)
        if c in row:
            row.remove(c)
            yield tuple(sorted(row + [a+c]))


@cache
def distribution(weights):
    if not weights:
        return (1,) + (0,)*12
    prefix = distribution(weights[:-1])
    k = weights[-1]
    return tuple(sum(comb(n, j)*prefix[n-j]*DIGIT[j]*k**j for j in range(n+1))
                 for n in range(13))


@cache
def score(weight, band, weights):
    return b.image_score(band, weight, distribution(weights))


def bill(patterns):
    known, residual = 0, 0
    for group, w in ref.weights().items():
        if group.kind != "residual":
            known += w*max(b.score(group, w, option) for option in group.options)
            continue
        residual += w*max(score(w, i, vals) for i, in group.options for vals in patterns)
    return (ref.THRESHOLD**4096 + F(1, 2**76) +
            b.TRANSFER*(ref.prior.DENSITY*known + b.DENSITY*residual))


def report():
    assert distribution(INITIAL) == b.normalized_moments()
    for _, _, c, d, e in ref.COEFFICIENTS:
        assert 3*d*d < 8*c*e and e > 0
    shapes = {INITIAL}
    possible = set()
    print("maximum merges, new shapes, cumulative shapes, total reference ppb, room ppb")
    for depth in range(4):
        assert all(sum(p) == 224 and len(p) == 128-depth and min(p) >= 1 for p in shapes)
        possible.update(shapes)
        cost = ceil(b.PPB*bill(possible))
        print(depth, len(shapes), len(possible), cost, 4_000_000-cost)
        assert (cost <= 4_000_000) == (depth <= 2)
        shapes = {q for p in shapes for q in merges(p)}
    pairs = {(1,)*(32-2*u-v) + (2,)*(96-v-2*w+u) + (3,)*v + (4,)*w
             for u in range(5) for v in range(5-u) for w in range(5-u-v)}
    assert all(sum(p) == 224 and 124 <= len(p) <= 128 for p in pairs)
    print("four disjoint pairs, shapes and reference ppb", len(pairs), ceil(b.PPB*bill(pairs)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

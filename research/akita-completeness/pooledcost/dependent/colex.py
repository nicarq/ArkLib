from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from math import comb

WEIGHT = 31
COUNT = 2**98
RATES = (518, 560, 640, 680, 820)
REST = 770
FEE = F(19, 10000)


def layers():
    rank = COUNT
    terms = []
    for k in range(WEIGHT, 0, -1):
        if rank == 0:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rank)
        terms.append((n, k))
        rank -= comb(n, k)
    assert not rank and len(terms) == 30
    assert terms[:3] == [(126, 31), (122, 30), (121, 29)]
    assert all(u > v for (u, _), (v, _) in pairwise(terms))
    return tuple(terms)


LAYERS = layers()


@cache
def signed(n, k, j):
    return sum((-1) ** i * comb(j, i) * comb(n - j, k - i) for i in range(k + 1))


@cache
def extremes(i, m):
    if i == len(LAYERS):
        return 0, 0
    n, k = LAYERS[i]
    width = LAYERS[i - 1][0]
    candidates = [
        signed(n, k, t) + (1 - 2 * b) * w
        for t in range(max(0, m + n - width), min(n, m) + 1)
        for b in (0, 1)
        if 0 <= m - t - b < width - n
        for w in extremes(i + 1, t)
    ]
    return min(candidates), max(candidates)


def maximum(n, x, y, z, b):
    first = signed(126, 31, n + x + y + z)
    next_term = signed(122, 30, n + x)
    return max(
        abs(first + (-1) ** b * (next_term + (-1) ** y * r)) for r in extremes(2, n + x)
    )


def certify():
    count = 0
    for indices in product(range(61), (0, 1), (0, 1), range(4), (0, 1)):
        value = F(maximum(*indices), COUNT)
        a = F(1)
        for k, m in zip(RATES, indices, strict=True):
            a *= F(k, 1000) ** m
        assert value <= a + FEE * F(REST, 1000) ** indices[0]
        count += 1
    assert count == 1952
    print(
        "colex layers, grouped sign cases, rates, correction",
        len(LAYERS),
        count,
        RATES,
        FEE,
        REST,
    )


if __name__ == "__main__":
    certify()

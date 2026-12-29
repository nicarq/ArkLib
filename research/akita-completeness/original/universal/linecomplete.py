from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product

from sixcolumns import price
from tiledcopy import geometry as left_geometry
from tiledcopy import prices as left_prices
from tiledcopy import reflection as left_reflection

assert __debug__

C = 256
D = 8 * C
P = 2**32 - 99
ETA = Q(2**32, P)
LIMIT = 178
TOP = 595


def grid(*rows):
    return frozenset((i, int(j)) for i, r in enumerate(rows) for j in r)


def shift(groups, d):
    return frozenset((i, (j + d) % 8) for i, j in groups)


def slot(i, j):
    return range(8 * (j + 2 * i), 8 * (j + 2 * i + 1))


def mask(columns):
    return sum(1 << j for j in columns)


@cache
def ready(i, pivots):
    a, b = sorted({0, 1, 2} - {i})
    for n in range(2, len(pivots) + 1):
        for K in combinations(pivots, n):
            h = tuple(x + 2 * a for x in K)
            if price(2 * (b - a), h, h) < Q(4, 5):
                return False
    return True


@cache
def predictions(i):
    out = []
    for n in (3, 4):
        for H in combinations(range(7), n):
            for j in H:
                K = tuple(k for k in H if k != j)
                if not ready(i, K):
                    continue
                allowed = sum(
                    1 << w
                    for w in range(128)
                    if not w & mask(H) or n == 4 and w & mask(K)
                )
                for y in {x // 11 for x in slot(i, j)}:
                    costs = Counter()
                    bits = 0
                    for a, k in product(range(3), H):
                        for x in slot(a, k):
                            if (a, x // 11) == (i, y):
                                bits += 3 - int(x % 11 == 10)
                            if (a, k) != (i, j):
                                costs[a, (x // 11 - y) % 8] += (
                                    TOP if x % 11 == 10 else 3 * C
                                )
                    out.append((allowed, bits, costs))
    return out


@cache
def gain_bounds(groups, i):
    limits = [C] * 128
    for allowed, bits, costs in predictions(i):
        upper = (LIMIT + sum(v for g, v in costs.items() if g not in groups)) // bits
        if upper < C:
            while allowed:
                low = allowed & -allowed
                w = low.bit_length() - 1
                limits[w] = min(limits[w], upper)
                allowed -= low
    return limits


def gain(groups, target, w):
    i, j = target
    assert target not in groups
    return gain_bounds(shift(groups, -j), i)[w]


def rank_floor(groups, w):
    lower = 0
    for d in (-1, 1):
        missing = shift(groups, d) - groups
        assert 0 < len(missing) <= 4
        for order in permutations(sorted(missing)):
            current = groups
            total = 0
            for target in order:
                total += gain(current, target, w)
                current = current | {target}
            if total < C:
                lower = max(lower, D - total)
    return lower


def route(w):
    for seed in (("012", "23", "34"), ("01", "12", "234"), ("01", "123", "34")):
        if rank_floor(grid(*seed), w) > 7 * C:
            return "direct"
    groups = grid("012", "1234", "345")
    h = rank_floor(groups, w)
    d = h - 6 * C
    t = gain(groups - {(1, 4)}, (1, 4), w)
    left = 32 * d - 15 * C - 20 * t
    if not w & 7 and left >= 27 * C:
        return "left triple"
    if w & 7 and left >= 117 * C // 4:
        return "left four"
    if not w & 56 and 27 * (d - t) - 16 * C >= 4000:
        return "right triple"
    raise AssertionError(w)


def geometry():
    left_geometry()
    left_reflection()
    left_prices()

    def pieces(i, columns):
        return {(x // 11, x % 11) for j in columns for x in slot(i, j)}

    def run(g, a, b):
        return {(g, k) for k in range(a, b)}

    assert {x // 11 for j in range(3, 6) for x in slot(0, j)} == {2, 3, 4}
    assert {x // 11 for j in range(3, 6) for x in slot(2, j)} == {5, 6, 7}
    assert pieces(1, range(3, 6)) == run(3, 7, 11) | run(4, 0, 11) | run(5, 0, 9)
    assert pieces(1, [5]) == run(5, 1, 9)
    assert pieces(2, [5]) == run(6, 6, 11) | run(7, 0, 3)
    assert ready(0, (3, 4))
    for i, j in product((1, 2), range(3, 6)):
        assert sum(x % 11 != 10 for x in slot(i, j)) >= 7


def prices():
    assert 5**C < 2**TOP and ETA**D < 2
    first = grid("34", "56")
    second = grid("345", "56")
    mirrored = {(1 - a, (5 + 7 - b) % 8) for a, b in second}
    assert (0, 5) not in first and (1, 7) not in second
    assert mirrored.isdisjoint(first | {(0, 5)})
    simple = 6 * (5 * ETA / 4) ** D * Q(2 ** (34 * C), 8 ** (14 * C))
    dual = Q(27 * 9 - 9 * 21, 36)
    assert dual == Q(3, 2)
    assert simple + ETA**D / 2**4000 + ETA**C / 2 ** int(dual * C) < Q(
        1, 2 ** (2 * LIMIT)
    )
    preliminary = 6 * Q(1, 2**4700) + 4 * ETA**C / 2 ** (4 * C // 5)
    assert 10 * (preliminary + ETA**C / 2 ** (LIMIT + 1)) + Q(1, 2**LIMIT) < Q(
        1, 2**174
    )


if __name__ == "__main__":
    geometry()
    prices()
    counts = Counter(route(w) for w in range(128))
    print(sorted(counts.items()))
    print("fixed line below 2^-174")

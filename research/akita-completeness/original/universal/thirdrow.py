from fractions import Fraction
from functools import cache
from itertools import combinations, product

from sixcolumns import patterns

assert __debug__
Q = 2**32 - 99
C = 256
D = 8 * C
LIGHT = 200
EXTRA = 3
WINDOW = 6


def chunks(d, side, t):
    start = 8 * (t + d * side)
    return range(start, start + 8)


@cache
def observations(d, side, window):
    groups = [0] * 8
    for t in window:
        for j in chunks(d, side, t):
            groups[j // 11] |= 1 << j
    full = sum(1 << i for i, x in enumerate(groups) if x)
    cheap = [i for i, x in enumerate(groups) if 0 < x.bit_count() <= EXTRA]
    out = []
    for m in range(len(cheap) + 1):
        for omit in combinations(cheap, m):
            label = sum(groups[i] for i in omit)
            if label.bit_count() <= EXTRA:
                out.append((full - sum(1 << i for i in omit), label))
    return tuple(out)


@cache
def common(d, side, support):
    seen = set()
    for more in combinations(
        sorted(set(range(11 - d)) - support), WINDOW - len(support)
    ):
        seen.update(observations(d, side, support | frozenset(more)))
    best = {}
    for (a, e), (b, f) in product(seen, repeat=2):
        cost = 3 * C * (e | f).bit_count() + LIGHT * int(a != b)
        key = a & b
        best[key] = min(cost, best.get(key, cost))
    return tuple(best.items())


def reflect(mask, i, r):
    return sum(1 << ((1 - 2 * i) * (g - r) % 8) for g in range(8) if (mask >> g) & 1)


@cache
def predictions(d, i, support):
    options = common(d, 1 - i, support)
    out = []
    for t in support:
        for r in {j // 11 for j in chunks(d, i, t)}:
            p = sum(3 - int(j % 11 == 10) for j in chunks(d, i, t) if j // 11 == r)
            v = [0] * 8
            for u in support - {t}:
                for j in chunks(d, i, u):
                    v[(1 - 2 * i) * (j // 11 - r) % 8] += 3
            for raw, cost in options:
                if C * p > C * v[0] + cost:
                    out.append((p, v, reflect(raw, i, r), cost))
    return out


@cache
def price(d, left, right):
    best = Fraction(-1)
    for (p, v, a, e), (h, w, b, f) in product(
        predictions(d, 0, left), predictions(d, 1, right)
    ):
        if a & b:
            continue
        loss = h * v[0] + p * w[0]
        loss += sum(min(h * x, p * y) for x, y in zip(v[1:], w[1:]))
        best = max(best, Fraction(C * (p * h - loss) - h * e - p * f, p + h))
    return best


def check():
    cases = [
        tuple(frozenset(i + 1 for i in x) for x in family) for family in patterns()
    ]
    assert len(cases) == 813
    for d in (1, 2):
        minimum = min(
            max(price(d, a, b) for a, b in product(case, repeat=2)) for case in cases
        )
        assert minimum >= 400
        print("offset", d, "minimum bits", minimum)
    eta = Fraction(2**32, Q)
    assert eta**D < 2
    atom = (eta * Fraction(5, 4)) ** 2 * 4 * Fraction(1, 2**14)
    assert WINDOW * atom**C * 2 ** (3 * C * EXTRA) < Fraction(1, 2**600)
    assert 8 ** (5 * D) * 2**2047 < Q ** (4 * C)
    assert 8 ** (9 * D) * 2**10239 < Q ** (2 * 1024)
    failure = 256 * Fraction(1, 2**187) + Fraction(1, 2**2047)
    failure += 2 * Fraction(1, 2**300) + Fraction(1, 2**LIGHT) + Fraction(1, 2**399)
    assert 946 * (2 * failure + 4 * Fraction(1, 2**10239)) < Fraction(1, 2**168)
    print("common exception < 2^-168")


if __name__ == "__main__":
    check()

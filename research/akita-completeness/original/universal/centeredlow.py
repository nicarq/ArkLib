from fractions import Fraction as Q
from functools import cache
from math import ceil, log2

from dyadic import cell, mul
from weightedlow import CUTS, charge, rho, spectrum

assert __debug__

MEAN = 4 * 157352
assert cell(1, 1)[2] == MEAN


@cache
def differences(n, c):
    mean = (25 * (n - c) + 60 * c) * MEAN
    rows = spectrum(n, c)
    shift = [(-mean) ** i for i in range(len(rows))]
    cols = [mul(arr, shift) for arr in zip(*rows, strict=True)]
    assert all(min(col) >= 0 for col in cols)
    return mean, tuple(zip(*cols, strict=True))


@cache
def price(n, c, early, late, bits):
    mean, rows = differences(n, c)
    weights = [charge(early, late, j) for j in [0] + [t + 1 for t in CUTS[:-1]]]
    den = 1000 * max(x.denominator for x in weights)
    numer = [int(x * den) for x in weights]
    assert weights == [Q(x, den) for x in numer]
    trials = []
    for i in range(2, len(rows), 2):
        cost = sum(x * y for x, y in zip(numer, rows[i], strict=True)) << bits
        u = ceil((mean + 2 ** ((log2(cost) - log2(den)) / i)) / 4)
        trials.append((u, i, cost))
    u, i, cost = min(trials)
    assert 4 * u > mean and den * (4 * u - mean) ** i >= cost
    return u, i


def parts():
    for a in range(8):
        cells = [(448 + 128 * a + i) % 1024 for i in range(128)]
        for group in [cells] if a != 4 else [cells[:64], cells[64:]]:
            yield a, len(group), sum(3 * p % 512 < 240 for p in group)


def aggregate(counts, bits):
    total = 0
    for a, n, c in parts():
        e, l = counts or (7 + int(a < 4), 5 + int(1 <= a <= 4))
        u, i = price(n, c, e, l, bits)
        if not counts:
            print(a, n, c, e, l, u, i)
        total += u
    return Q(total, 256 * 10**9)


def check():
    assert sum(c for _, _, c in parts()) == 480
    assert 240 * 60 + 272 * 25 == 21200
    assert rho**4096 < Q(1001, 1000)
    assert 9 * rho**4096 / 2**10 + Q(60, 2**22) + Q(1, 2 ** (40000 - 136)) < Q(9, 1000)
    for counts, low, rms in [
        (None, 234740, 1441),
        ((7, 5), 247858, 1375),
        ((6, 5), 263971, 1297),
        ((5, 5), 283906, 1203),
        ((5, 4), 306475, 1101),
        ((4, 4), 333762, 983),
        ((4, 3), 406940, 687),
        ((3, 3), 483702, 404),
        ((7, 2), 345661, 933),
    ]:
        actual = aggregate(counts, 146)
        d = Q(low, 10**6)
        m = Q(21200 * rms**2, 512 * 10**9)
        gap = Q(605, 1000) - d - m
        assert actual <= d and gap > 0 and gap**2 >= 4 * d * m
        print(counts, actual, low, rms)


if __name__ == "__main__":
    check()

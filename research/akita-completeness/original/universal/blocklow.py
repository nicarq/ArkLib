from fractions import Fraction as Q
from functools import cache
from math import ceil, log2

from dyadic import cost, stats
from fromsource import lazy, rho

assert __debug__
assert rho**4096 < Q(1001, 1000)
assert 2 * 708**2 >= 1000**2

CUTS = (
    0,
    16,
    24,
    28,
    31,
    32,
    64,
    128,
    144,
    152,
    156,
    159,
    160,
    192,
    256,
    272,
    280,
    284,
    287,
    288,
    320,
    384,
    400,
    408,
    412,
    415,
    416,
)
DEGREES = (1, 2, 4)


def subgroup(t):
    v = t + 96
    if v == 512:
        return 16, 1
    spacing = 1 << ((128 - v % 128).bit_length() - 1)
    return 2 ** (v // 128), 128 // spacing


@cache
def spectrum(d):
    moments = [stats(*subgroup(t), 16, d) for t in CUTS]
    prev = (0,) * len(moments[0])
    rows = []
    for row in moments:
        assert all(x >= y for x, y in zip(row, prev))
        rows.append(tuple(x - y for x, y in zip(row, prev)))
        prev = row
    return tuple(zip(*rows))


@cache
def charge(late, m, r, pairs):
    if r:
        big = 2**16 * max(lazy(m // 2), Q(1, 2 ** cost(m, 256)))
    for_j = []
    for j in [0] + [t + 1 for t in CUTS[:-1]]:
        a = cost(late - late % 2, j) + cost(late + late % 2, j)
        price = Q(1, 2 ** (a // 2))
        if a % 2:
            price *= Q(708, 1000)
        if r:
            low = big**pairs + Q(1, 2 ** (pairs * (cost(m, 128) + cost(r, j - 256))))
            low += Q(1, 2 ** (pairs * cost(r, j - 128)))
            price *= min(low, 1)
        for_j.append(price)
    return tuple(for_j)


@cache
def cap(d, late, m, r, pairs=1):
    weights = charge(late, m, r, pairs)
    den = max(x.denominator for x in weights) * 1000
    numer = [int(x * den) for x in weights]
    assert all(Q(a, den) == b for a, b in zip(numer, weights))
    candidates = []
    for i, row in enumerate(spectrum(d)):
        if i == 0 or i * d % 2:
            continue
        p = sum(x * y for x, y in zip(numer, row)) << 148
        u = ceil(2 ** ((log2(p) - log2(den) - 4 * i) / (i * d) - 1))
        candidates.append((u, i, p))
    u, i, p = min(candidates)
    assert p <= den * 16**i * (2 * u) ** (d * i)
    return min(9520, u)


@cache
def local(d, late, lost, y):
    u = cap(d, late, 0, 0)
    for r in (2, 4):
        available = 44 - lost - y // (5 - r)
        for m in (4, 6, 8, 10, 12, 14, 16, 20, 24, 28):
            if m <= available:
                u = min(u, cap(d, late, m, r))
    return u**d


ROWS = tuple(tuple(t for t in range(65, 109) if t % 8 == a) for a in range(8))


def total(n, d):
    best = 0
    for lost in range(45):
        remaining = 1024 - n - max(0, 22 * lost - 11)
        if remaining < 0:
            break
        values = [
            [local(d, l, lost, y) for y in range(min(176, remaining) + 1)]
            for l in range(7)
        ]

        def bill(rate, values=values, lost=lost, remaining=remaining):
            c = [max(x - y * rate for y, x in enumerate(row)) for row in values]
            states = {0: 0}
            for group in ROWS:
                new = {}
                for i, s in states.items():
                    for l in range(len(group) + 1):
                        u = i + len(group) - l
                        if u <= lost:
                            new[u] = max(new.get(u, 0), s + 8 * c[l])
                states = new
            return states[lost] + rate * 11 * remaining

        a, b = 0, 9520**d
        while a < b:
            m = (a + b) // 2
            if bill(m) <= bill(m + 1):
                b = m
            else:
                a = m + 1
        best = max(best, bill(a))
    u = ceil((best / 64) ** (1 / d))
    assert best <= 64 * u**d
    return u


def groups(u):
    return set(range(8 * u // 11, (8 * u + 7) // 11 + 1))


def repeat():
    excluded = {
        (256 * b + c - 16768) // 11 for b in range(71, 104, 8) for c in range(256)
    }
    assert len(excluded) == 120
    for i in range(64):
        for r in (0, 2):
            rows = []
            for b in range(66, 109):
                (g, u), (h, v) = [
                    divmod(256 * b + i + 64 * j - 16768, 11) for j in (r, r + 1)
                ]
                if (
                    g not in excluded
                    and h not in excluded
                    and groups(u).isdisjoint(groups(v))
                ):
                    rows.append((b, u, groups(u) | groups(v)))
            rows.sort(key=lambda row: 8 * row[1] % 11)

            def near(x, rows=rows):
                return [y for y in rows if x[2].isdisjoint(y[2])]

            count = 0
            while rows:
                a = min(rows, key=lambda x: len(near(x)))
                rows.remove(a)
                if near(a):
                    z = min(near(a), key=lambda x: len(near(x)))
                    rows.remove(z)
                    count += 1
            assert count >= 14


if __name__ == "__main__":
    assert [len(row) for row in ROWS] == [5, 6, 6, 6, 6, 5, 5, 5]
    for b in range(65, 109):
        whole = sum(
            (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == b for g in range(1024)
        )
        assert whole >= (11 if b == 65 else 22)
    repeat()
    for row in [
        (0, 28, 4),
        (0, 14, 2, 2),
        (1, 24, 2),
        (2, 4, 2),
        (2, 16, 2),
        (4, 24, 4),
    ]:
        print(row, [cap(d, *row) for d in DEGREES], flush=True)
    cases = {
        640: (4958, 6282, 7619),
        768: (3799, 5125, 6809),
        840: (2992, 4098, 5891),
        880: (2815, 3934, 5808),
        904: (2774, 3907, 5801),
        930: (2022, 2427, 3624),
        960: (1895, 2222, 3392),
        1000: (1819, 2131, 3318),
        1024: (1801, 2111, 3304),
    }
    for n, ceilings in cases.items():
        result = tuple(total(n, d) for d in DEGREES)
        assert all(x <= y for x, y in zip(result, ceilings, strict=True))
        print(n, result, flush=True)

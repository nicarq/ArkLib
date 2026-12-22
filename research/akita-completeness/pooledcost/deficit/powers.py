from fractions import Fraction as F
from math import comb

from cubes import FACTORS, atoms, layout, power
from multipliers import FIELD, table
from rows import prefix


def moment(p, tables):
    bits = {i: atoms(p, f) for i, f in FACTORS.items()}
    cost = {i: lo for i, (lo, hi) in bits.items()}
    cost[0] = 0
    high = max(hi for lo, hi in bits.values())
    values = [[cost[t] for t in row] for row in tables]
    total = min(16 * sum(v) for v in values)
    x = 2 * p + 1

    def one(v):
        s = 16 * sum(v)
        out = 4 * (2 + x * x) * power(-s // 2)
        for j in range(5):
            a = 16 * sum(u for i, u in enumerate(v) if i >> j & 1)
            lo, hi = sorted((a, s - a))
            out += power(-lo) + (1 + x * x) * power(-hi)
        return out

    red = max(one(v) for v in values)
    for j in range(2, 5):
        red += comb(9, j) * x ** (2**j) * power(high * 2 ** (9 - j) - total)
    return (FIELD - 1) * power(-total) + 9 * red, high


def products():
    start = 0
    tables = layout()
    print("moment power, first and last erasure counts, millibits per erasure")
    for p, end in (
        (8, 16),
        (9, 32),
        (10, 46),
        (11, 59),
        (12, 69),
        (14, 86),
        (16, 100),
        (20, 150),
        (22, 155),
    ):
        base, high = moment(p, tables)
        for lost in range(start, end + 1):
            estimate = F(56, FIELD) + base * power(lost * high)
            assert estimate * 2**37 * power((10100 - 65 * lost) * p) < 1
        print(p, start, end, high)
        start = end + 1
    assert 65 * start >= 10100 and 43 * 112 * 8 < 2**16
    for row in range(66, 109):
        a = table(row)
        first = (256 * row - 16768) * 8
        for g in range((first + 10) // 11, (first + 2048) // 11):
            hits = [divmod(11 * g + l - first, 8) for l in range(10)]
            assert all(h in a[j] for h, j in hits)
            assert sum(j < 7 for h, j in hits) <= 9


def rank_sum():
    n = 23
    bound = comb(43, n) * (
        prefix(26) ** (2 * n)
        + n
        * sum((prefix(a) * prefix(38 - max(0, a - 14))) ** (n - 1) for a in range(26))
    )
    assert bound * 2**362 < 1
    assert all(38 - max(0, a - 14) >= a for a in range(26))
    deleted = 18 * (3322 + 3 * 1024)
    kept = 2 * (252 - 51)
    bits = (7100 * 2960 - 65 * deleted) // 1000
    assert (deleted, kept, bits) == (115092, 402, 13535)
    loss = F(2 ** (128 * (504 - kept)), 2**bits) * (1 + F(1, 16)) ** kept
    assert loss * 2**440 < 1
    assert sum(F(1, 2**e) for e in (383, 362, 367, 440, 630)) * 2**360 < 1
    print(
        "matching exponent, independent coordinates, loss exponent, bias exponent",
        362,
        kept,
        440,
        90,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    products()
    rank_sum()

from fractions import Fraction as F
from math import comb

from multipliers import FIELD, Q, table

FACTORS = {70: F(95, 1000), 93: F(124, 1000), 96: F(12876, 100000)}
INTERVALS = (
    (9, 13),
    (10, 27),
    (11, 40),
    (12, 49),
    (14, 66),
    (16, 79),
    (20, 100),
    (26, 149),
)


def layout():
    all_tables = set()
    seen = set()
    for row in range(66, 109):
        for plane, t in enumerate(table(row)[:7]):
            for u in range(8):
                all_tables.add(tuple(t.get(32 * u + h, 0) for h in range(32)))
            for k in range(16):
                for h in t:
                    z = (row, plane * 16 + k, h)
                    assert z not in seen
                    seen.add(z)
    assert len(seen) == 16 * sum(
        len(t) for row in range(66, 109) for t in table(row)[:7]
    )
    assert len(all_tables) == 29
    return all_tables


def coefficients():
    n = (5, 11, 5, 7, 7, 7, 7, 7, 7, 7, 3)
    p = [F(c * 8**j, Q) for j, c in enumerate(n)]
    c = [F(499, 500) * sum(p[j + 2 :]) for j in range(8)] + [F(733, 1000)] * 2
    assert all(min(c[0:7]) * F(7, 54) >= FACTORS[i] for i in FACTORS)
    assert c[7] * F(7, 54) >= FACTORS[93]
    assert min(c[8:]) * F(7, 54) >= FACTORS[70]


def atoms(p, z):
    a = sum(comb(p, j) * (-z / 4) ** j * comb(2 * j, j) for j in range(p + 1))
    assert 0 < a < 1
    scale = 2**128
    v = (a.numerator * scale) // a.denominator
    lo = 128000 - ((v + 1) ** 1000).bit_length()
    hi = 128001 - (v**1000).bit_length()
    assert v > 0
    return lo, hi


def power(milli):
    b, r = divmod(milli, 1000)
    return F(2) ** b * F(1000 + r, 1000)


def half(x):
    return min(
        [sum(x) * 8]
        + [
            16 * sum(v for i, v in enumerate(x) if i >> j & 1 == b)
            for j in range(5)
            for b in range(2)
        ]
    )


def limits(p, tables):
    bits = {i: atoms(p, f) for i, f in FACTORS.items()}
    cost = {i: lo for i, (lo, hi) in bits.items()}
    cost[0] = 0
    high = max(hi for lo, hi in bits.values())
    values = [[cost[i] for i in t] for t in tables]
    total = min(16 * sum(v) for v in values)
    single = min(half(v) for v in values)
    x = 2 * p + 1
    red = 18 * (2 + x * x) * power(-single)
    for j in range(2, 5):
        red += comb(9, j) * x ** (2**j) * power(-total + high * 2 ** (9 - j))
    return (FIELD - 1) * power(-total) + 9 * red, high, total, single


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    coefficients()
    tables = layout()
    start = 0
    print(
        "power, first and last erasure counts, total, least slice, per erasure in millibits"
    )
    for p, end in INTERVALS:
        base, high, total, single = limits(p, tables)
        for lost in range(start, end + 1):
            estimate = F(56, FIELD) + base * power(lost * high)
            assert estimate * 2**36 * power((9100 - 61 * lost) * p) < 1
        print(p, start, end, total, single, high)
        start = end + 1
    assert 61 * start >= 9100
    count = 43 * 112 * 8
    assert count < 2**16
    print("candidate tables, exponent after union", count, 20)


if __name__ == "__main__":
    main()

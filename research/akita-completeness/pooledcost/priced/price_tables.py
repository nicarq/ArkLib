from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, product
from pathlib import Path
from math import ceil
from json import dumps
from os import environ

from pooledcost.sixth.tariff import BANDS, CELLS, LEVELS, PRICES, MAXIMUM

Q = 4294967197
DENSITY = F(2**32, Q) ** 4
TV = F(9, 2 * Q**2)
DIGITS = Counter(56 * sum(d * d for d in t) for t in product(range(-8, 8), repeat=4))
IMAGE = 7300
LOW = -19264
HIGH = 66752
UNIT = 10**12
ROOT = Path(environ["TMPDIR"])


def top(i):
    m = CELLS[i]
    return (IMAGE + 14336 * (m - 1)) // m


def weight(i):
    return CELLS[i] * PRICES[i][top(i)]


def placements():
    assert __debug__ and Q == 2**32 - 99
    assert len(LEVELS) == 2851 and LEVELS[-1] == 512 * 10**9 and LEVELS[0] == 0
    assert LEVELS == sorted(LEVELS) and HIGH == 6 * 14336 + LOW
    assert MAXIMUM == HIGH + 14336 - 4816
    assert all(row == sorted(row) and row[0] > 1 for row in PRICES)
    cells = Counter((3312 + x) % 512 for x in range(2400))
    whole = Counter((3312 + x) % 512 for x in range(80 * 16, 80 * 23))
    assert all(cells[j] == CELLS[i] and whole[j] >= 1 for j, i in enumerate(BANDS))
    print("whole positions per column", sorted(Counter(whole.values()).items()))
    print("image caps and upper weights", [(top(i), weight(i)) for i in range(4)])


def offset(i, e):
    return -LOW + 224 * (i in (1, 2)) + CELLS[i] * (e + 1) - 1


def ordinary(i):
    values = [0] * (MAXIMUM + 1)
    m = CELLS[i]
    for e in range(top(i) + 1):
        w = m * (PRICES[i][e] - 1)
        base = offset(i, e) + 4816 * (i < 2)
        left = bisect_right(LEVELS, 3 * w // 5)
        right = min(len(LEVELS), (MAXIMUM + base + 49) // 50 + 1)
        assert 50 * left - 49 - base > 0
        for k in range(left, right):
            x = 50 * k - 49 - base
            fee = (5 * LEVELS[k] - 3 * w) * UNIT
            if fee > values[x] * (5 * w):
                values[x] = -(-fee // (5 * w))
    return [(x, y) for x, y in enumerate(values) if y]


def majorant():
    guide = list(LEVELS[:2])
    for x in LEVELS[2:]:
        guide.append(max(x, 2 * guide[-1] - guide[-2]))
    while len(guide) < 3500:
        guide.append(2 * guide[-1] - guide[-2])
    assert all(x <= y for x, y in zip(LEVELS, guide))
    assert all(
        a <= b and a + c >= 2 * b for a, b, c in zip(guide, guide[1:], guide[2:])
    )
    return guide


def opened(i):
    assert i < 2
    guide = majorant()
    lo, hi = LOW // 50, (HIGH + 49) // 50 + (max(DIGITS) + 49) // 50
    cost = [0] * (hi - lo + 1)
    for e in range(0, top(i) + 1, 2):
        w = CELLS[i] * (PRICES[i][e] - 1)
        base = offset(i, min(e + 1, top(i))) + 49
        k, z = divmod(base, 50)
        assert k + lo >= 0 and k + hi + 1 < len(guide)
        first = max(lo, bisect_right(guide, 3 * w // 5) - 1 - k)
        for j in range(first, hi + 1):
            charge = (50 - z) * guide[k + j] + z * guide[k + j + 1] - 30 * w
            if charge * UNIT > 50 * w * cost[j - lo]:
                cost[j - lo] = -(-(charge * UNIT) // (50 * w))
    assert cost == sorted(cost)

    def at(u):
        k, z = divmod(u, 50)
        return (50 - z) * cost[k - lo] + (z * cost[k + 1 - lo] if z else 0)

    def knot(j):
        num = sum(n * at(50 * j + o) for o, n in DIGITS.items())
        return ceil(DENSITY * F(num, 50 * 16**4) + TV * cost[-1])

    knots = [knot(i) for i in range(lo, (HIGH + 49) // 50 + 1)]
    out = []
    for j, (a, b) in enumerate(pairwise(knots), lo):
        for z in range(50):
            if LOW <= 50 * j + z <= HIGH:
                out.append((50 * j + z, ((50 - z) * a + z * b + 49) // 50))
    assert out[0][0] == LOW and out[-1][0] == HIGH
    return out


def main():
    placements()
    data = []
    for i in range(6):
        row = ordinary(i) if i < 4 else opened(i - 4)
        assert all(x >= 0 for _, x in row)
        print("tariff, readings, first, last", i, len(row), row[0], row[-1], flush=True)
        data.append(row)
    (ROOT / "tables.json").write_text(dumps(data) + "\n")


if __name__ == "__main__":
    main()

import json
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path

FLOOR = 345_000_000
UNIT = 10**8
TARGET = 1480
ROWS = (
    (0, 6900, 259048, (6350, 94000, 69700, -6200), 440000, 400),
    (694488, 7500, 255485, (79000, 87000, -38000, 0), 130000, 1030),
)


def inputs(path):
    levels, rates, bands = json.loads(path.read_bytes())
    assert sha256(json.dumps([levels, rates]).encode()).hexdigest() == (
        "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    assert bands[272:] == [3] * 240
    for j in range(272, 512):
        assert [r for r in range(3312, 5712) if r % 512 == j] == [
            j + 512 * k for k in range(6, 11)
        ]
    assert (511 + 512 * 10 - 3312) // 80 == 28
    return levels, rates[3]


def image_deficit(rates):
    for x, price in enumerate(rates):
        assert 1000 * max(0, FLOOR - 5 * (price - 1)) <= FLOOR * max(0, 3999 - x)
    counts = [1]
    for i in range(128):
        masses = Counter((1 + int(i % 4 != 0)) * x**2 for x in range(-8, 8))
        step = [0] * (len(counts) + max(masses))
        for d, mult in masses.items():
            for k, count in enumerate(counts):
                step[k + d] += mult * count
        counts = step
    assert len(counts) == 14337 and sum(counts) == 16**128
    gap = sum(max(4000 - i, 0) * w for i, w in enumerate(counts))
    defect = F(201, 200) * F(gap, 1000 * 16**128)
    assert defect < F(1, 400)
    print("image deficit in billionths", ceil(defect * 10**9))


def polynomial(z, a=31, b=460, t=F(108, 100)):
    return a * (z**4 + 4 * t**3 * z + 3 * t**4) + b * (z + t) ** 2


def budgets():
    cases = [(31, 460, 1080, 1354, 756), (20, 405, 940, 1885, 1056)]
    for a, b, t, k, s in cases:
        base = polynomial(0, a, b, F(t, 1000))
        assert base >= 400
        assert base + a * F(k, 1000) ** 4 + b * F(s, 1000) ** 2 >= 1030
    g = 512 * 10**9 - F(3, 5) * 509958579976
    vmax = F(5, 3) * (512 * 10**9 - g / 100)
    assert vmax <= 850 * 10**9
    assert 10**6 * (512 * 10**9 / vmax - F(3, 5)) >= 2400
    assert 509958579976 + F(5, 3) * g * F(228, 1000) < 590 * 10**9


def neighbor(u, h, price, remainder=0):
    linear = F(126976 * h - 448 * 83776, 126976 * 1000)
    mean = F(3 * 54408 * u, 126976 * 10**6)
    assert linear > mean
    top = isqrt(65536 * h * UNIT**2) + 1
    for x in range(9633):
        dx = F(9632 - x, 1000)
        r = 17 * isqrt(x * UNIT**2)
        if remainder:
            r = max(0, 16 * isqrt(x * UNIT**2) - remainder * UNIT)
        quad = F(3 * (top - r) ** 2, 126976 * 1000 * UNIT**2)
        assert top >= r
        assert polynomial(max(linear, quad) - mean) <= price + 8600 * dx + 1500 * dx**2
    assert (2 * 372 - 78) ** 2 >= 442000
    assert 8600 * F(372, 1000) + 1500 * F(442, 1000) < 3863


def minorant(levels, rates, h, penalty, coeff, bound):
    a, b, c, d = coeff
    cells = [4224, 5464]
    assert all(x % 8 == 0 and x + 7 <= 5500 for x in cells)
    for y in range(57345):
        v = (y + h + 49) // 50
        assert 0 <= 50 * v - 49 - y <= h <= 28672
        z = y - 19264
        normal = a * 10**12 + b * z * 10**9 + c * z**2 * 10**6 + d * z**4
        assert normal <= bound * 10**12
        if normal > 0:
            for x in cells:
                first = (5 * (x + 8) - 1 + 49) // 50
                level = levels[v + first]
                den = 5 * (rates[x] - 1)
                if normal + penalty * 10**12 <= 10**18 * (5 * level - 3 * den) // (
                    5 * den
                ):
                    break
            else:
                raise AssertionError((h, y, normal))


def integrate(coeff, bound, budget, correction=0):
    a, b, c, d = coeff
    assert a > 0 and b > 0 and d <= 0
    second = F(499 if c >= 0 else 757, 1000)
    lower = (
        a * F(996, 1000) - b * F(78, 1000) + c * second + d * F(159, 100) - correction
    )
    credit = F((TARGET - budget) * 590 * 10**9, 240 * FLOOR)
    margin = lower - 3863 - F(bound, 400) - credit
    tail = margin / bound
    slope = max(F(850 * 10**9, 240 * FLOOR), F(bound, 2400 + budget - TARGET))
    excess = margin / slope
    print("budget, lower polynomial, credit ceiling", budget, lower, ceil(credit))
    print(
        "tail floor in billionths, excess floor in thousandths",
        int(tail * 10**9),
        int(excess * 1000),
    )
    return tail, excess


def main():
    levels, rates = inputs(Path(sys.argv[1]))
    budgets()
    image_deficit(rates)
    for u, h, price, coeff, bound, budget in ROWS:
        neighbor(u, h, price)
        minorant(levels, rates, h, price, coeff, bound)
        prob, excess = integrate(coeff, bound, budget)
        if u:
            assert prob > F(27, 100) and excess > 525
        else:
            assert prob > F(25, 1000) and excess > 33


if __name__ == "__main__":
    main()

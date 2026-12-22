import csv
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, floor
from pathlib import Path

from score_prices import SMALL
from switch_prices import SCALES, UNITS

BREAKS = (360, 1950, 33500, 300000, 640000, 965000, 1000000)
EXCLUDED = F(2306, 10**9)
TRANSFER = F(1000421, 995000)
BUDGET = (F(4, 1000) - EXCLUDED) / TRANSFER
FREE = F(1, 10**7)
CLIP = 11310000
END = F(5230)


@cache
def constants():
    path = Path(__file__).with_name("switch_prices.log")
    entries = [
        tuple(map(int, s.split()[-3:]))
        for s in path.read_text().splitlines()
        if s.startswith("lower level ")
    ]
    assert [i for i, _, _ in entries] == list(range(len(SCALES)))
    assert min(k for _, _, k in entries) > 0
    return [(F(v, UNITS), F(k, UNITS)) for _, v, k in entries]


@cache
def log_loss(p):
    assert 0 < p <= 1

    def valid(r):
        t = F(1)
        for i in range(64, 0, -1):
            t = 1 + t * F(r, i * UNITS)
        return t * p >= 1

    a, b = -1, 20 * UNITS
    while a + 1 < b:
        m = (a + b) // 2
        if valid(m):
            b = m
        else:
            a = m
    assert valid(b)
    return F(b, UNITS)


def margin(j, lo, hi, base, slope, free):
    v, k = constants()[j]
    assert 0 < lo < hi <= 1 and slope > 0
    cost = [
        floor(UNITS * (v - k * log_loss(p) - base - slope * (p - free)))
        for p in (lo, hi)
    ]
    assert min(cost) >= 0, (j, lo, hi, cost)
    print(j, *[int(10**7 * p) for p in (lo, hi)], *cost)


def selected(fourth):
    a = F(BREAKS[0], UNITS)
    price = F(3590, UNITS)
    assert SMALL <= a and BREAKS[-1] == UNITS
    print(
        "cases at score 4800, probability times ten million and endpoint margins in millionths"
    )
    for i, (x, y) in enumerate(pairwise(BREAKS)):
        factor, h = SCALES[i][-2:]
        assert h == 750
        margin(i, F(x, UNITS), F(y, UNITS), 4800, factor * fourth / price, a)
    total = EXCLUDED + TRANSFER * (a + price)
    assert total <= F(4, 1000)
    print("selected upper in trillionths", ceil(total * 10**12))


def excess(fourth):
    assert SMALL <= FREE
    assert all(z[-2:] == (1200000, 950) for z in SCALES[6:])
    hi = 1200000 * fourth
    cut = F(4, 5)
    for b in (1850, 1920, 2050, 2250, 2500):
        print("center", b)
        for i, x, y in ((6, FREE, cut), (7, cut, 1)):
            margin(i, x, y, b, END - b, FREE)
        print(
            "linear clip and allowance in billionths",
            END - b,
            floor(10**9 * ((END - b) * (BUDGET - FREE) - hi)),
        )
    print("quadratic clip", CLIP)
    for i, x, y, r in (
        (6, FREE, F(1, 10), 5500),
        (6, F(1, 10), cut, 1850),
        (7, cut, 1, 1850),
    ):
        assert r >= 1850
        margin(i, x, y, 1850 + F(CLIP, 4 * r), r, FREE)
    allowance = CLIP * (BUDGET - FREE - hi / 1850)
    assert allowance >= 37335
    print("square allowance in millionths", floor(10**6 * allowance))


def main():
    assert F(2305, 10**9) + F(205, 10**12) <= EXCLUDED
    with (Path(__file__).parents[1] / "highpair/curve.csv").open() as source:
        table = {int(r[0]): int(r[1]) for r in list(csv.reader(source))[1:]}
    assert table[750] == 377591 and table[950] == 319372
    print("rate denominator, probability breakpoint and log loss numerator")
    for i in BREAKS:
        print(UNITS, i, int(UNITS * log_loss(F(i, UNITS))))
    selected(F(table[750], 10**7) ** 4)
    excess(F(table[950], 10**7) ** 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

import csv
from fractions import Fraction as F
from math import ceil, factorial, floor
from pathlib import Path

from score_prices import FACTOR, HIGH, PRICE, SLOPE, SMALL

TRANSFER = F(1000421, 995000)
EXCLUDED = F(205, 10**12) + TRANSFER * SMALL
BUDGET = (F(4, 1000) - EXCLUDED) / TRANSFER
HIGH_MEAN = FACTOR * F(306831, 1000 * HIGH) ** 4
COST = PRICE * (SLOPE + F(1, 4096))
UNIT = 10**12


def exponential(x):
    assert x >= 0
    truncation = sum(x**j / factorial(j) for j in range(97))
    return F(ceil(UNIT / truncation), UNIT)


def chord(b):
    d = PRICE - b
    a = exponential(d / COST)
    assert 0 < a < 1
    slope = (1 - a) / d
    caps = []
    for g in (HIGH_MEAN, 0):
        event = EXCLUDED + TRANSFER * (a + slope * g)
        budget = (BUDGET - a) / slope - g
        caps.extend([ceil(UNIT * event), floor(10**9 * budget)])
    print(b, *caps)
    return caps


def square(b, t):
    d = PRICE - b
    assert d > 2 * COST and 0 < t <= d
    a = exponential((d - 2 * COST) / COST)
    den = t * (2 * d - t)
    high = 2 * t * HIGH_MEAN if t < d else 0
    budget = floor(10**6 * (den * (BUDGET - a) - high))
    assert 0 < budget < den * 10**6
    print(b, t, den, a * UNIT, budget)


def main():
    curve = Path(__file__).parents[1] / "highpair/curve.csv"
    with curve.open() as source:
        table = {int(r[0]): int(r[1]) for r in list(csv.reader(source))[1:]}
    assert table[1000] == 306831
    assert COST == F(403152563, 4194304)
    assert EXCLUDED < F(207, UNIT)
    print("cutoff, upper in trillionths, sufficient excess in billionths, X then X+g")
    for b in (
        1850,
        1920,
        2120,
        2320,
        2420,
        2520,
        2620,
        2670,
        2697,
        2800,
        2832,
        2833,
        2865,
        2866,
    ):
        x, _, y, _ = chord(b)
        assert (x <= 4 * 10**9) == (b <= 2832)
        assert (y <= 4 * 10**9) == (b <= 2865)
    print("center, step, clip, exponential in trillionths, square budget in millionths")
    for b in (1850, 1900, 1950, 2000):
        d = PRICE - b
        square(b, d - 167)
        square(b, d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

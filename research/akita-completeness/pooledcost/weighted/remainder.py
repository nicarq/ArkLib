import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from lower_bound import ROWS, UNIT, inputs, integrate, minorant, neighbor


def shifted_inputs():
    for p in range(512):
        cells = range(p, 30720, 512)
        rows = [(s - 15808) // 128 for s in cells if 15808 <= s < 29760]
        assert sum(r < 60 or 65 <= r <= 108 for r in rows) == 26
        assert sum(s < 12288 and s // 16 % 3 == 0 for s in cells) == 8
    assert F(201, 200) * (157352 + F((224 * 680) ** 2, 2**96)) < 398**2


def slopes():
    z = F(3 * 65536 * 6900, 126976000)
    t = F(108, 100)
    derivative = 124 * (z**3 + t**3) + 920 * (z + t)
    assert derivative * F(3 * 54408, 126976 * 10**6) <= F(21, 100)
    top = isqrt(65536 * 6900 * UNIT**2) + 1
    assert derivative * F(6 * top, UNIT * 126976000) <= 163
    energy = F(21, 100) * F((34 * 398) ** 2, 4 * (34 * 4816 - 148000))
    low = F(163 * 372, 200)
    assert energy + low < 1000
    print("energy and low corrections in whole ppm", int(energy) + 1, int(low) + 1)


def main():
    levels, rates = inputs(Path(sys.argv[1]))
    shifted_inputs()
    slopes()
    neighbor(694488, 7300, 252618, 170)
    coeff = (62900, 105500, -32200, 0)
    minorant(levels, rates, 7300, 252618, coeff, 150000)
    prob, excess = integrate(coeff, 150000, 1030)
    assert prob > F(15, 100) and excess > 292
    _, h, price, coeff, bound, budget = ROWS[0]
    neighbor(148000, h, price, 100)
    prob, excess = integrate(coeff, bound, budget, 1000)
    assert prob > F(23, 1000) and excess > 30


if __name__ == "__main__":
    main()

from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from sys import argv

from grid import CREDIT, Guide, S
from quotes import prices
from thresholds import BILLION, FLOOR, comparison

from independent import Table, block_tables, charge

TESTS = (
    (FLOOR, [27000, 27500, 28000, 28280]),
    (400 * BILLION, [43000, 44000, 44500, 44697]),
    (480 * BILLION, [43000, 44000, 45000, 45690]),
)


def verify(path):
    guide = Guide(prices(path)[0])
    table = Table(path)
    for v, heights in TESTS:
        allowance = F(3, 5) * v
        cap = S - allowance
        for h in heights:
            price = comparison(guide, h, v, 192)
            target = F(50, 30) * (allowance - 272 * table.price(h))
            terms = block_tables(table, [h] * 8)
            assert price == F(30, 50) * charge(terms, target, 192)
            bound = ceil(price * BILLION / v)
            light = F(bound * v, BILLION)
            assert 0 <= price <= light < CREDIT * v < cap
            rate = floor(BILLION * (CREDIT * v - light) / (cap - light))
            assert light + F(rate, BILLION) * (cap - light) <= CREDIT * v
            assert light + F(rate + 1, BILLION) * (cap - light) > CREDIT * v
            if (v, h) == (FLOOR, 27000):
                assert (bound, rate) == (10553, 22378)
            if (v, h) == (480 * BILLION, 44000):
                assert (bound, rate) == (145, 3171118)
            print("V", v, "base", h, "charge", bound, "tail", rate)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(Path(argv[1]))

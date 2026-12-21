import sys
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from pathlib import Path

from grid import CREDIT, DENSITY, GAP, Block, Guide, Q, S, ramp
from quotes import prices

BILLION = 10**9
FLOOR = 7726610880
SIZES = [
    FLOOR,
    *[i * BILLION for i in (50, 100, 200, 300, 400, 450, 480, 500, 510, 600, 700, 800)],
]


def scalar(guide, h, a):
    rho = F(2**32, Q) * (1 + F(9, Q**3))
    result = F()
    for d in range(-8, 8):
        mass = rho / 16 if d else 1 - 15 * rho / 16
        result += mass * ramp(
            F(240 * guide.ticks(h + 224 * d * d), 50) + 272 * guide.price(h) - a
        )
    return result


@lru_cache(maxsize=96)
def wide(guide, h):
    return Block([guide.column(h)] * 8)


def frontier(test, start=0, stop=90000):
    assert test(start) and not test(stop)
    while stop - start > 1:
        mid = (start + stop) // 2
        if test(mid):
            start = mid
        else:
            stop = mid
    return start


def comparison(guide, h, v, resolution):
    term = wide(guide, h)
    target = F(50, 30) * (F(3, 5) * v - 272 * guide.price(h))
    return F(30, 50) * term.upper(target, resolution)


def scope(guide, v):
    a, b = F(3, 5) * v, CREDIT * v
    old = frontier(lambda h: scalar(guide, h, a) <= b)
    bins = 192
    h = frontier(lambda h: comparison(guide, h, v, bins) <= b)
    value = comparison(guide, h, v, bins)
    assert value <= b < comparison(guide, h + 1, v, bins)
    print(
        "V",
        v,
        "one",
        old,
        "four",
        h,
        "gain",
        h - old,
        "charge",
        ceil(BILLION * value / v),
        "bins",
        bins,
        flush=True,
    )
    assert h > old
    return h


def schedule():
    catalog = Path(__file__).resolve().parents[1] / "refs/schedule-catalog.tsv"
    (line,) = (
        line.split("\t")
        for line in catalog.read_text().splitlines()
        if line.startswith("fp32_dense\tfinal=30:1;precommitted=\t")
    )
    assert line[5] == "73231"
    return int(line[5])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    guide = Guide(prices(Path(sys.argv[1]))[0])
    print(
        "schedule",
        schedule(),
        "exception ppb",
        ceil(F(204, 1000) * 5 * F(200, 199) * (S - F(15037, 25000) * FLOOR) / GAP),
    )
    print("density excess in trillionths", ceil(10**12 * (DENSITY - 1)))
    for v in SIZES:
        scope(guide, v)

from bisect import bisect_right
from fractions import Fraction as F
from hashlib import sha256
from json import dumps, loads
from os import environ
from pathlib import Path

PARAMETERS = ((3434, 521, 95), (3562, 494, 100), (3388, 506, 108), (3395, 506, 109))
CELLS = (5, 4, 5, 5)
LEVELS, PRICES, BANDS = loads(Path(environ["TARIFF"]).read_text())
assert __debug__
assert sha256(dumps([LEVELS, PRICES]).encode()).hexdigest() == (
    "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
assert BANDS == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
MAXIMUM = 76272
LEFT, RIGHT = 200, 1557


def budget(i, h, e):
    a, b, d = PARAMETERS[i]
    return a - F(b, 1000) * h - F(d, 1000) * e


def check(i):
    m = CELLS[i]
    a, b, d = PARAMETERS[i]
    assert min(a, b, d) > 0 and budget(i, RIGHT, 14336) > 1000
    count = 0
    smallest = MAXIMUM
    low = [(j - LEFT) ** 6 * 37 * 10**18 for j in range(MAXIMUM + 1)]
    high = [(j - RIGHT) ** 6 * 37 * 10**18 for j in range(MAXIMUM + 1)]
    for e, p in enumerate(PRICES[i]):
        w = m * (p - 1)
        s = 19264 + 4816 * (i < 2) + 224 * (i in (1, 2)) + m * (e + 1) - 1
        lhs = (1000 * a - b * LEFT - d * e) ** 6 * 5000
        rhs = (1000 * a - b * RIGHT - d * e) ** 6 * 5000
        first = bisect_right(LEVELS, 3 * w // 5)
        stop = min(len(LEVELS), (MAXIMUM + s + 49) // 50 + 1)
        smallest = min(smallest, 50 * first - 49 - s)
        for j in range(first, stop):
            k = 50 * j - 49 - s
            assert RIGHT < k <= MAXIMUM
            charge = 5 * LEVELS[j] - 3 * w
            assert (
                0 < charge
                and lhs * charge <= low[k] * w
                and rhs * charge <= high[k] * w
            )
        count += max(stop - first, 0)
    print(
        "band, positive jumps, minimum offset, minimum budget times 1000",
        i,
        count,
        smallest,
        budget(i, RIGHT, 14336) * 1000,
        flush=True,
    )


if __name__ == "__main__":
    for band in range(4):
        check(band)

from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from band_charges import optimize
from column_curve import majorant
from digit_norm import CAPS, SCALE, projected
from four_windows import FLAT
from hinge import earlier
from paired_width import SHARED, bias
from partial_price import RATE, case
from payments import omitted
from soft_planes import plane
from window_prices import SHARE

FACTORS = (FLAT, F(31, 20), F(11, 5))


@cache
def coefficients():
    lines = Path(__file__).with_name("prices.txt").read_text().splitlines()
    rows = [tuple(map(int, s.split())) for s in lines]
    assert len(rows) == 4 * len(FACTORS) and all(len(r) == 4 for r in rows)
    return rows


@cache
def prices(index):
    table = coefficients()[4 * index : 4 * (index + 1)]
    kind = 3 if index else 0
    tests = []
    for level in range(8):
        t, c = majorant(table[min(3, level)], kind, FACTORS[index])
        norm, moments = plane(level)
        a = sum(x * y for x, y in zip(c, moments, strict=True))
        b = sum(abs(x) * norm**r for r, x in enumerate(c) if r)
        assert min(a, b, t) >= 0
        tests.append((t, a, b))
    t, x, n = (sum(col) / 8 for col in zip(*tests, strict=True))
    if index == 0:
        return t, earlier * (x + bias() * n) / SHARE
    _, _, a, b, d = projected(CAPS[index - 1])
    return t, earlier * (x + (a + b) * n) / SHARE, earlier * d * n / SHARE


def ten(high, per):
    total = SHARED + 764 - (3072 if high else 0)
    step = (per - omitted(3)) / 2
    assert step > 0 and CAPS == (2650, 2877)
    fees = [(0, tuple(F(x, RATE) for x in case(508)))]
    for j, start in enumerate((509, 2651), 1):
        t, a, d = prices(j)
        fees.append((start, (t + (FACTORS[j] - 1) * step, a, d)))
    fees.append((2878, (per, F(), F())))
    costs = tuple(
        optimize([[(m, v[j]) for m, v in fees]] * 10, total) for j in range(3)
    )
    print(
        "block 15, maximum width, threshold, grid and fixed in trillionths",
        total,
        *(ceil(x * SCALE) for x in costs),
    )
    return costs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for i, k in enumerate(FACTORS):
        print(
            "factor and costs in trillionths", k, *(ceil(x * SCALE) for x in prices(i))
        )

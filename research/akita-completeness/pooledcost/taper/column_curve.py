import itertools
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from coefficients import CAP, polygon
from groups import CELLS, REF, TARIFF
from hinge import earlier
from offers import LIMIT, PRICE, UNIT, hull
from response_rank import CAPS, MAXIMUM, TIER, price
from soft_planes import plane
from window_prices import SHARE

SCALE = 10**12
FACTOR = F(3, 2)
COLUMNS = 64


@cache
def curve(i=0, factor=FACTOR):
    m = CELLS[i]
    n = m - 1
    a, b, d = polygon(i, hull(i, TARIFF[i]))
    assert m == 5 and UNIT == 1000 and len(a) == n * LIMIT + CAP + 1
    J = [F(u, v * PRICE) for u, v in zip(a, b, strict=True)]
    slope = F(d[-1], PRICE * b[-2] * b[-1])
    end = J[-1]
    J.extend(end + j * slope for j in range(1, LIMIT - CAP + 1))
    assert len(J) == m * LIMIT + 1
    steps = [z - y for y, z in itertools.pairwise(J)]
    assert 0 <= steps[0] and all(x <= y for x, y in itertools.pairwise(steps))
    center = F(REF[i], 10**6)
    penalty = [center + factor * n / m * (F(x, UNIT) - center) for x in TARIFF[i]]
    values = [None] * (LIMIT + 1)

    def solve(left, right, lo, hi):
        if left >= right:
            return
        mid = (left + right) // 2
        v, winner = max((J[mid + n * e] - penalty[e], e) for e in range(lo, hi))
        values[mid] = ceil(SCALE * v / COLUMNS)
        solve(left, mid, lo, winner + 1)
        solve(mid + 1, right, winner, hi)

    solve(0, LIMIT + 1, 0, LIMIT + 1)
    assert all(x <= y for x, y in itertools.pairwise(values))
    return values


@cache
def polynomials():
    rows = Path(__file__).with_name("quartics.txt").read_text().splitlines()
    values = [tuple(map(int, row.split())) for row in rows]
    assert len(values) == 4 * len(TIER) and all(len(row) == 4 for row in values)
    return values


@cache
def majorant(row, i=0, factor=FACTOR):
    a, b, c, d = row
    assert LIMIT == 14336 and 4816 + 24 * 400 >= LIMIT
    values = [
        x * (a * 400**3 + x * (b * 400**2 + x * (c * 400 + x * d)))
        for x in range(-4816, LIMIT - 4816 + 1)
    ]
    error = ceil(F(2 * abs(b) + 6 * 24 * abs(c) + 12 * 24**2 * abs(d), 8 * 400**2))
    z = ceil(F(-min(values), 400**4))
    t = (
        ceil(
            F(
                max(
                    y * 400**4 - v
                    for y, v in zip(curve(i, factor), values, strict=True)
                ),
                400**4,
            )
        )
        - z
    )
    assert t >= 0 and z >= 0 and min(values) + 400**4 * z >= 0
    assert all(
        v + (z + t - y) * 400**4 >= 0
        for y, v in zip(curve(i, factor), values, strict=True)
    )
    return F(t, SCALE), tuple(F(q, SCALE) for q in (z + error, *row))


@cache
def price_plane(level, index):
    t, coeff = majorant(polynomials()[min(3, level) * len(TIER) + index])
    norm, moments = plane(level)
    mean = sum(x * y for x, y in zip(coeff, moments, strict=True))
    noise = sum(abs(c) * norm**r for r, c in enumerate(coeff) if r)
    assert mean >= 0 and noise >= 0
    return t, mean, noise


def tier(index):
    tests = [price_plane(j, index) for j in range(8)]
    bound, average, norm = (sum(z) / 8 for z in zip(*tests, strict=True))
    cost = earlier * (average + price(TIER[index]) * norm) / SHARE
    return bound, cost


def four(values):
    fees = {0: F()}
    minimum = (0, *(v + 1 for v in CAPS[:-1]))
    for _ in range(4):
        out = {}
        for j, x in fees.items():
            for i, y in zip(minimum, values, strict=True):
                if i + j <= MAXIMUM:
                    out[i + j] = max(out.get(i + j, F()), x + y)
        fees = out
    return max(fees.values())


@cache
def cost():
    rows = [tier(i) for i in range(len(TIER))]
    return tuple(four(v) for v in zip(*rows, strict=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(
        "class zero curve in trillionths at 0, 4816, 14336",
        *(curve()[i] for i in (0, 4816, LIMIT)),
    )
    print(
        "slot cap, coefficient of retained mass and remainder over share in trillionths"
    )
    for i, x in enumerate(CAPS):
        print(x, *(ceil(v * SCALE) for v in tier(i)))
    print("four outputs", *(ceil(v * SCALE) for v in cost()))

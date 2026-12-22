import json
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, floor
from pathlib import Path

from eight import WORDS, T
from offers import CENTRE, COUNTS, END, PRICE, UNIT, WIDTH, g

H = 10**4
PPB = 10**9
TRANSFER = F(200, 199)
STOP = F(1, 65536)
ALLOWANCE = F(1, 250)
LIMITS = (
    610,
    643,
    675,
    705,
    718,
    766,
    877,
    947,
    982,
    1006,
    1137,
    1202,
    1264,
    1463,
    1716,
    1911,
    2168,
    2392,
    2842,
    3243,
    3866,
    4618,
    5313,
    6342,
    7966,
    9309,
    10712,
    13430,
    16329,
    40000,
)


def knots():
    last = 0
    for i, n in enumerate(LIMITS):
        t = g(F(23 + i, 50))
        u = F(n, 10**6)
        assert u > last and t > 0
        yield u, last, t
        last = u


PARTS = list(knots())


@cache
def image(a):
    y = g(a)
    return sum((n - l) * max(0, y - t) for n, l, t in PARTS) + max(0, a - END) / WIDTH


@cache
def response(v):
    return (
        sum(max(0, min(n, v) - l) * t for n, l, t in PARTS)
        + max(0, v - PARTS[-1][0]) * PARTS[-1][2]
    )


def survival(cost):
    return F(1, PPB) + TRANSFER * (STOP + cost)


def check(cuts, amount):
    assert len(cuts) == len(amount)
    assert all(a < b for a, b in pairwise([0, *cuts])) and cuts[-1] == T
    assert all(a >= b for a, b in pairwise(amount)) and amount[-1] >= 0
    return cuts, amount


def lists():
    full, weak, raw = json.loads(Path("events.json").read_bytes())
    assert full == [156896, 158688] and weak == [52130, 49382]
    arrays = []
    for rows in raw:
        cuts = []
        values = []
        s = 0
        for d, n, h in rows:
            s += d
            cuts.append(s)
            values.append((n + max(0, h - CENTRE * H)) ** 6)
        arrays.append(check(cuts, values))
    return full, weak, arrays


def table():
    full, weak, arrays = lists()
    grids = [check(*t) for t in json.loads(Path("grids.json").read_bytes())]
    times = {0, T}
    for k in range(61):
        times.update((T >> k) * j // 64 for j in range(32, 65))
    times.update(x for cuts, _ in arrays for x in cuts)
    for u, v in pairwise(sorted(times)):
        a = sum(
            F(count * y[bisect_right(cut, u)], 512 * WORDS * UNIT)
            for count, (cut, y) in zip(COUNTS, grids, strict=True)
        )
        x, y, z, r = [b[bisect_right(cut, u)] for cut, b in arrays]
        core = full[0] * x + full[1] * y
        extra = weak[0] * max(z - x, 0) + weak[1] * max(r - y, 0)
        den = 1024 * PRICE * H**6
        yield F(v - u, T), a, F(core + extra, den), F(core, den)


def ceiling(cost):
    return floor(((ALLOWANCE - F(1, PPB)) / TRANSFER - STOP - cost) * PPB)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert PARTS[-1][0] == F(1, 25) and response(F(1, 25)) >= 1
    assert all(a[2] <= b[2] for a, b in pairwise(PARTS))
    rows = list(table())
    assert sum(row[0] for row in rows) == 1
    print("profile intervals", len(rows), "combined budget", ceiling(0))
    fee = ceil(PPB * sum(m * image(a) for m, a, _, _ in rows))
    assert fee == 1526961
    print("eight-plane reference image fee ppb", fee)
    loss = F(631, 10**12) + F(1, 2**32)
    assert loss < F(1, PPB)
    for k, deficit, upper in [(2, 47, 1562236), (3, 19, 1060207)]:
        term = sum(row[0] * response(row[k]) for row in rows)
        assert ceil(PPB * (term + loss)) == upper
        budget = ceiling(F(upper, PPB))
        print(
            "deficit, response, available, conditional total ppb",
            deficit,
            upper,
            budget,
            ceil(PPB * survival(F(upper + fee, PPB))),
        )
        avg = sum(row[0] * row[k] for row in rows)
        cap = max(k for k in range(1001) if survival(g(F(k, 1000)) * avg) <= ALLOWANCE)
        print(
            "retained mean ppb, joint test per thousand, total ppb",
            ceil(PPB * avg),
            cap,
            ceil(PPB * survival(g(F(cap, 1000)) * avg)),
        )
        assert (
            survival(F(upper + budget, PPB))
            <= ALLOWANCE
            < survival(F(upper + budget + 1, PPB))
        )
    for k in (46, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100, 104, 105):
        print("percent and image ppb", k, ceil(PPB * min(1, image(F(k, 100)))))


if __name__ == "__main__":
    main()

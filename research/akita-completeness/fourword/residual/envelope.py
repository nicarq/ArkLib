import itertools
import sys
from fractions import Fraction as F
from math import ceil, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ROOT = Path(__file__).resolve().parents[2]
PRICES = Path(sys.argv[1])
sys.path.insert(0, str(ROOT / "highcost"))

import certificate as c
from high import DENSITY, SELECT, moments, square_cdf

MILLION = 10**6
SCALE = 4096
DEN = MILLION**4
S = 512 * 10**9
GAP = S - F(3, 5) * 509958579976
FLOOR = 7726610880
DENS = F(1003291, MILLION)
RATE = F(1000, 199) / GAP
K = F(1480 * 1580**3, 1600**4)
PEAK = 60 * 103000
ENERGY = 60 * 14336
REFINED_ENERGY = 33 * 14336 + 27 * 8200
REFINED_PEAK = 33 * 103000 + 27 * 38000
WORST = (ENERGY, 1885, 1056, 20, 405, 940)
REFINED = (REFINED_ENERGY, 1354, 756, 31, 460, 1080)


def constants():
    assert (ROOT / "refs/schedule-catalog.tsv").read_text().splitlines()[93].split(
        "\t"
    )[5] == "73231"
    for d in range(-8, 8):
        for x in range(-8, 8):
            for y in range(-8, 8):
                assert 126976 * d * d <= 3 * (256 * d + x + 16 * y) ** 2 + 83776
    for (_, k, s, *_), r in [(WORST, PEAK), (REFINED, REFINED_PEAK)]:
        a = F(14 * r, 100000)
        assert k - 1 < F(189, 155) * (F(1774, 1000) * a + 11) <= k
        assert (s - 1) ** 2 < F(189, 155) ** 2 * (a * a + 121) <= s * s
    assert F(3, 126976) * F(258048, 5) == F(189, 155)
    assert F(3, 126976) * F(6801, 125) <= F(1286, MILLION)
    assert F(448 * 83776, 126976) <= 296
    first = F(204, 1000) * RATE * (S - F(15037, 25000) * FLOOR)
    moments44 = next(m for s, m, _, _ in moments() if s == 44)
    spectral = moments44 / 38000**44
    cdf = square_cdf(1)
    energy = DENSITY * (1 - F(cdf[8200], cdf[-1]))
    assert spectral < F(451, 10**18) and energy < F(343, 10**18)
    cells = 29696 - 15808
    assert cells == 13888
    assert (
        min(
            len([k for k in range(r, 30720, 512) if 15808 <= k < 29696])
            for r in range(512)
        )
        == 27
    )
    second = 10**9 * RATE * S * (SELECT * F(218, 2**289) + cells * (spectral + energy))
    assert first + second < 3
    prob = DENS * RATE * (S - F(3, 5) * FLOOR)
    area = 1000 * DENS * RATE * F(5, 3) * (S - GAP / 100)
    assert area < 20799
    print(
        "opening and T1 ppb upper millionths",
        ceil(first * MILLION),
        ceil(second * MILLION),
    )
    print(
        "event coefficient ppb", ceil(10**9 * prob), "mass budget ppb", 100306 // prob
    )
    print("conditional second and fourth norm ceilings", WORST[1:3], REFINED[1:3])


def grids():
    guide, rates, bands = c.prices(PRICES)
    grids = {}
    for i in range(4):
        for cap, profile in c.ratios(i, guide, rates):
            if cap not in (5500, 6000, 14336) or i >= 2 and cap != 14336:
                continue
            quotes = c.table(i, profile)
            fees = c.maxima(quotes, 1600)
            for k, row in enumerate(quotes, 1):
                if k == 1 and i < 2:
                    for v, q in enumerate(row):
                        w = [
                            max(0, profile[v + c.up(d, 50)] - 30 * c.MASS)
                            for d, n in c.GRID
                        ]
                        mean = F(
                            sum(x * n for x, (_, n) in zip(w, c.GRID)), c.UNIT * 16**4
                        )
                        assert q == c.DENSITY * mean + c.TV * F(w[-1], c.UNIT)
                price = tuple(ceil(MILLION**2 * x) for x in row)
                assert len(price) == 1722
                assert all(x <= y for x, y in itertools.pairwise(price))
                assert all(
                    F(q, MILLION)
                    <= fees[k - 1] + 1480 * F(max(0, 50 * v - 49 - 19664), 1600) ** 4
                    for v, q in enumerate(price)
                )
                grids[i, cap, k] = (price, fees[k - 1])
    widest = tuple(map(max, zip(*(grids[i, 14336, 1][0] for i in range(4)))))
    print("checked price rows and bins", len(grids), len(widest))
    return grids, widest, rates, bands


def root_upper(x):
    return 1 + isqrt(x * SCALE**2 - 1) if x else 0


def lower(v, y, u, r):
    h = max(0, 50 * v - 49 - y)
    q = max(0, isqrt(65536 * h * SCALE**2) - r)
    one = (1000 * (126976 * h - 448 * 83776) - 3 * 54408 * u) // 126976
    two = 3 * (1000 * q * q - 54408 * u * SCALE**2) // (126976 * SCALE**2)
    return max(one, two)


def polynomial(x, a, b, t):
    return a * (x**4 + 4 * t**3 * x + 3 * t**4) + b * (x + t) ** 2 * MILLION**2


def score(prices, y, r, params):
    u, k, s, a, b, tm = params
    t = tm * 1000
    i = c.up(y + 28672, 50)
    budget = (
        a * (k * 1000) ** 4 + b * (s * 1000) ** 2 * MILLION**2 + polynomial(0, a, b, t)
    )
    best, idx = max(
        (prices[v] * MILLION**3 - polynomial(max(-t, lower(v, y, u, r)), a, b, t), v)
        for v in range(i + 1)
    )
    return budget + max(0, best), idx, budget


def frontier(q, params):
    low, high = 0, 57344
    while high - low > 1:
        m = (low + high) // 2
        if score(q, m, 17 * root_upper(m), params)[0] <= 1480 * DEN:
            low = m
        else:
            high = m
    a, v, budget = score(q, low, 17 * root_upper(low), params)
    b, v1, _ = score(q, high, 17 * root_upper(high), params)
    assert a <= 1480 * DEN < b and budget < 1480 * DEN
    print(
        "frontier",
        params,
        low,
        "envelope at threshold and next in micro-ppm",
        c.up(a, MILLION**3),
        c.up(b, MILLION**3),
        "active bins",
        v,
        v1,
        "budget micro-ppm",
        c.up(budget, MILLION**3),
    )
    return low


if __name__ == "__main__":
    constants()
    grids_data, wide, rates, bands = grids()
    assert frontier(wide, WORST) == 16496
    assert frontier(wide, REFINED) == 16971
    for params in (WORST, REFINED):
        for y in [14336, 15500, 16000, 16480, 16970]:
            a, v, d = score(wide, y, 17 * root_upper(y), params)
            print("unrestricted price micro-ppm", params[0], y, c.up(a, MILLION**3), v)

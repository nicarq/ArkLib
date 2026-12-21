import json
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise, product
from math import ceil
from pathlib import Path

Q = 4294967197
DENSITY = F(2**32, Q) ** 4
TV = F(9, 2 * Q**2)
MASS = 2**12
UNIT = 50 * MASS
ATOMS = 16**4 * MASS
STRIDE = 29
CAPS = (5500, 6000, 7000, 8000, 10000, 14336)
SCALES = (1200, 1400, 1500, 1550, 1600)
GRID = sorted(
    Counter(56 * sum(d * d for d in t) for t in product(range(-8, 8), repeat=4)).items()
)
PRICE_HASH = "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"


def prices(path):
    levels, rates, bands = json.loads(Path(path).read_text())
    assert sha256(json.dumps([levels, rates]).encode()).hexdigest() == PRICE_HASH
    assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
    assert all(x[0] > 1 and x == sorted(x) and len(x) == 14337 for x in rates)
    assert levels == sorted(levels) and levels[0] == 0 and levels[-1] == 512 * 10**9
    guide = levels[:2]
    for value in levels[2:]:
        guide.append(max(value, 2 * guide[-1] - guide[-2]))
    guide.extend([guide[-1] + (guide[-1] - guide[-2]) * j for j in range(1, 650)])
    assert all(x <= y for x, y in zip(levels, guide))
    assert all(
        a <= b and a + c >= 2 * b for a, b, c in zip(guide, guide[1:], guide[2:])
    )
    return guide, rates, bands


def up(a, b):
    return (a + b - 1) // b


def ratios(i, guide, rates):
    m = (5, 4, 5, 5)[i]
    profile = [0] * 2020
    start = 0
    for cap in CAPS:
        for x in range(start, cap + 1, 8):
            end = min(x + 7, cap)
            offset = m * (end + 1) - 1 + 224 * (i in (1, 2))
            den = m * (rates[i][x] - 1)
            first = up(offset + 49, 50) if i < 2 else up(offset, 50)
            for k in range(len(profile)):
                num = guide[first + k] * UNIT
                if num > den * profile[k]:
                    profile[k] = up(num, den)
        assert all(a <= b for a, b in pairwise(profile))
        yield cap, tuple(profile)
        start = cap + 1


def rounded_law(values):
    assert sum(n for _, n in values) == 16**4
    counts = [0] * 240
    mean = 0
    for r, n in values:
        mean += r * n
        p, z = divmod(r, MASS)
        if p < 240:
            counts[p] += n * (MASS - z)
        if p + 1 < 240:
            counts[p + 1] += n * z
    return counts, F(mean, 50 * ATOMS) - F(3, 5)


def equal_prices(values):
    counts, excess = rounded_law(values)
    if not any(counts[:30]):
        return [excess] * 8
    assert 1 << (8 * STRIDE) > ATOMS**8
    mask = (1 << (len(counts) * 8 * STRIDE)) - 1
    base = int.from_bytes(
        b"".join(x.to_bytes(STRIDE, "little") for x in counts), "little"
    )
    power = 1
    result = []
    for k in range(1, 9):
        power = power * base & mask
        packed = power.to_bytes(len(counts) * STRIDE, "little")
        loss = sum(
            (k * 30 - j)
            * int.from_bytes(packed[j * STRIDE : (j + 1) * STRIDE], "little")
            for j in range(k * 30)
        )
        result.append(excess + F(loss, 50 * k * ATOMS**k))
    assert all(x >= y >= 0 for x, y in pairwise(result))
    return result


def table(i, profile):
    out = []
    for j in range(up(6 * 14336, 50) + 1):
        if i < 2:
            values = [(profile[j + up(d, 50)], n) for d, n in GRID]
            fee = TV * max(0, F(values[-1][0] - 30 * MASS, UNIT))
            out.append([DENSITY * v + fee for v in equal_prices(values)])
        else:
            out.append([max(0, F(profile[j] - 30 * MASS, UNIT))])
    return list(zip(*out))


def maxima(quotes, scale):
    losses = [
        1480 * F(max(0, 50 * j - 49 - 19664), scale) ** 4 for j in range(len(quotes[0]))
    ]
    result = []
    for prices_at_size in quotes:
        gap = max(
            10**6 * q - loss for q, loss in zip(prices_at_size, losses, strict=True)
        )
        assert ceil(gap) - 1 < gap <= ceil(gap)
        result.append(ceil(gap))
    return result


def constants():
    for d in range(-8, 8):
        assert 126976 * d * d <= 3 * max(0, 256 * abs(d) - 136) ** 2 + 83776
    assert 83776 * 448 <= 296 * 126976
    assert F(3, 126976) * F(54408, 1000) <= F(1286, 10**6)
    factor = F(3 * 258048, 5 * 126976)
    assert factor == F(189, 155)
    assert factor * 11 <= 14
    assert factor * F(1774, 1000) * F(14, 100000) * 8 <= F(2424, 10**6)
    assert 72 + 1480 * F(1580, 1600) ** 4 <= 1480
    assert 14 + F(2424 * 153000, 10**6) + max(0, F(1286 * 153000, 10**6) - 104) <= 480
    s = 512 * 10**9
    g = s - F(3, 5) * 509958579976
    vmax = F(5, 3) * (s - g / 100)
    transfer = F(1003291, 10**6)
    assert 1 / ((1 - F(32792826, 10**10)) * (1 - F(15, 10**10))) < transfer
    multiplier = F(1000, 199) / g
    opening_fee = F(204, 1000) * multiplier * (s - F(15037, 25000) * 7726610880)
    coefficient = 1000 * transfer * multiplier * vmax
    assert 2 < opening_fee < F(2525, 1000) and 20798 < coefficient < 20799
    assert F(2525, 1000) + 20799 * F(24, 5) < 99838
    print("opening_ppb", opening_fee, "raw_coefficient_ppb", coefficient)


def run(path):
    guide, rates, _ = prices(path)
    constants()
    print("band cap scale charges_for_equal_subsets_ppm")
    for i in range(4):
        for cap, profile in ratios(i, guide, rates):
            if i >= 2 and cap != 14336:
                continue
            quotes = table(i, profile)
            for scale in SCALES:
                delta = maxima(quotes, scale)
                if i < 2 and cap <= 6000 and scale == 1600:
                    assert max(delta[3:]) <= 72
                if i >= 2:
                    assert delta == [0]
                print(i, cap, scale, *delta, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run(sys.argv[1])

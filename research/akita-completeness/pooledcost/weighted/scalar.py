import json
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions to verify the scalar comparison.")

BANDS = (80, 160, 32, 240)
CELLS = (5, 4, 5, 5)
POLYNOMIALS = (
    (3680, 3259, 552, 61, 2453, 1043),
    (3350, 3126, 600, 55, 2032, 884),
)
LOWER = (3347, 3100)
DENSITY = F(201, 200)
COUNT = 16**4
OPENINGS = Counter(56 * sum(d * d for d in t) for t in product(range(-8, 8), repeat=4))


def minor_prices(levels, tariff, band):
    m = CELLS[band]
    units = 50 * 4096
    profile = [0] * (1148 + 287)
    left = 0
    for cap in (5500, 6000, 7000, 8000, 10000, 14336):
        while left <= cap:
            right = min(left + 7, cap)
            offset = (m * (right + 1) - 1 + 224 * band + 49 + 49) // 50
            den = m * (tariff[left] - 1)
            for t in range(len(profile)):
                q = (levels[min(offset + t, len(levels) - 1)] * units + den - 1) // den
                profile[t] = max(profile[t], q - 30 * 4096)
            left = right + 1
    assert left == 14337 and sum(OPENINGS.values()) == COUNT
    return [
        10**6
        * sum(freq * profile[j + (u + 49) // 50] for u, freq in OPENINGS.items())
        // (units * COUNT)
        for j in range(1148)
    ]


def price_check(levels, tariff, band):
    a, b, c, d, s, t = POLYNOMIALS[band]
    ref = tariff[4816]
    prices = minor_prices(levels, tariff, band)
    residues = [s * z * 1000 - t * z * z for z in range(-4816, 9521)]
    top = max(residues)
    error = 1000 * s + 9632 * t
    lo = 0
    checked = 0
    peak = 0
    for j, price in enumerate(prices):
        hi = min(57344, 50 * j)
        assert 0 <= lo <= hi and (lo + 49) // 50 == j == (hi + 49) // 50
        ypart = max(
            a * 10**12 + b * x * 10**9 + c * x * x * 10**6 - d * x**4
            for x in range(lo - 19264, hi - 19264 + 1)
        )
        lo = hi + 1
        peak = max(peak, ypart + top * 10**6)
        if ypart + (top + error) * 10**6 <= 0:
            continue
        rhs = ypart + error * 10**6
        assert all(
            (w - 1) * price * 10**12 >= ref * (rhs + z * 10**6)
            for w, z in zip(tariff, residues, strict=True)
        ), (band, j)
        checked += 1
    assert lo == 57345 and peak + error * 10**6 <= 15000 * 10**12
    mean = 996 * a - 78 * b + 499 * c - 1590 * d - 22 * s - 180 * t
    assert mean > LOWER[band] * 1000
    print(
        "band, checked price rows, upper quote, lower mean in thousandths",
        band,
        checked,
        ceil(F(peak, 10**12)),
        mean,
    )
    return BANDS[band] * CELLS[band] * ref


def grid(double):
    n = 2 if double else 1
    counts = [1]
    for i in range(128 // n):
        masses = Counter(n * (1 + int(i % 4 != 0)) * x * x for x in range(-8, 8))
        accu = [0] * (len(counts) + max(masses))
        for delta, w in masses.items():
            for j, c in enumerate(counts):
                accu[j + delta] += w * c
        counts = accu
    assert len(counts) == 14337 and sum(counts) == 16 ** (128 // n)
    assert sum((j - 4816) ** 2 * c for j, c in enumerate(counts)) == n * 157352 * sum(
        counts
    )
    fourth = sum((j - 4816) ** 4 * c for j, c in enumerate(counts)) // sum(counts)
    assert fourth == (295887061216 if double else 74125360508)
    t = 1900 if double else 1300
    loss = t * (DENSITY - F(99672, 100000)) + DENSITY * F(27 * fourth, 256 * t**3)
    assert loss < 22
    return counts


def envelope(p):
    hull = []
    for i, w in enumerate(p):
        while len(hull) >= 2:
            a, b = hull[-2:]
            if (p[b] - p[a]) * (i - b) < (w - p[b]) * (b - a):
                break
            hull.pop()
        hull.append(i)
    for a, b in zip(hull, hull[1:]):
        for j in range(a, b):
            assert 0 <= (p[j] - p[a]) * (b - a) - (j - a) * (p[b] - p[a]) < b - a


def image_check(rates, bands):
    assert bands == [i for i, n in enumerate(BANDS) for _ in range(n)]
    assert [sum(t % 512 == j for t in range(3312, 5712)) for j in range(512)] == [
        CELLS[b] for b in bands
    ]
    assert [(3312 + 80 * 29 + j) % 512 for j in range(32)] == list(range(32))
    whole, halves = grid(False), grid(True)
    total = 0
    for i, row in enumerate(rates):
        assert len(row) == 14337 and row == sorted(row) and row[0] > 1
        envelope(row)
        full, split = (
            F(sum(x * y for x, y in zip(row, freq, strict=True)), sum(freq))
            for freq in (whole, halves)
        )
        count = CELLS[i] * BANDS[i]
        extra = 32 if i == 0 else 0
        assert DENSITY * 157352 * (count + extra) < 180000 * count
        total += DENSITY * (count * full + extra * max(0, split + 1 - full))
    assert total < 513 * 10**9
    print("upper reached raw image integral", ceil(total))


def main():
    levels, rates, bands = json.loads(Path(sys.argv[1]).read_bytes())
    assert (
        sha256(json.dumps([levels, rates]).encode()).hexdigest()
        == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    image_check(rates, bands)
    bases = [price_check(levels, rates[i], i) for i in range(2)]
    upper = sum(bases) * 15000
    lower = sum(a * b for a, b in zip(bases, LOWER, strict=True))
    assert (lower, upper) == (910384108169200, 4230865623600000)
    margin = lower - 1480 * 513 * 10**9
    assert upper >= 920 * 850 * 10**9
    assert F(margin, upper) > F(35, 1000) and 920 * margin > 32 * upper
    print(
        "probability floor in billionths, excess floor in thousandths",
        10**9 * margin // upper,
        920000 * margin // upper,
    )


if __name__ == "__main__":
    main()

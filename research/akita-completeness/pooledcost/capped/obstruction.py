import json
import os
from ast import Assign, literal_eval, parse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import ceil
from pathlib import Path

ROOT = Path(os.environ["SRC"])
LEVELS, RATES, BANDS = json.loads(Path(os.environ["TARIFF"]).read_text())
assert (
    sha256(json.dumps([LEVELS, RATES]).encode()).hexdigest()
    == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
assert [BANDS.count(i) for i in range(4)] == [80, 160, 32, 240]
S = 512 * 10**9
M = 509958579976
G = S - F(3, 5) * M
BETA = F(37, 25000)
GAMMA = F(200, 199)
T = 1 - G / (100 * S)
PAIR = 20632
PROB = F(177, 1000)
SPREAD = 157352


def grid(half):
    ways = [1]
    factors = Counter(i * i for i in range(-8, 8))
    for w in [2] * 16 + [4] * 48 if half else [1] * 32 + [2] * 96:
        nxt = [0] * (len(ways) + 64 * w)
        for square, num in factors.items():
            offset = w * square
            for i, count in enumerate(ways):
                nxt[i + offset] += num * count
        ways = nxt
    total = 16 ** (64 if half else 128)
    assert sum(ways) == total and len(ways) == 14337
    assert sum(i * c for i, c in enumerate(ways)) == 4816 * total
    assert (
        sum((i - 4816) ** 2 * c for i, c in enumerate(ways))
        == SPREAD * (1 + half) * total
    )
    return ways


def check_middle(full):
    assert 0 < PAIR <= 28672 and PAIR % 2 == 0 and full[PAIR // 2] > 0
    lower, upper, prices = json.loads(Path("bands.json").read_text())[-1]
    assert (lower, upper) == (54000, 430081)
    knots = [(896 * i, F(b, 10**6)) for i, b in enumerate(prices + [0])]
    positive = [b / (PAIR - k) for k, b in knots if k < PAIR]
    for k, b in knots:
        assert PROB * max(0, PAIR - k) <= b
    print("Middle limit at", PAIR, min(positive), "chosen", PROB)


def check_low(full):
    total = sum(full)
    low = json.loads(Path("fine.json").read_text())[64][2]
    (sector,) = (
        knots
        for n, d, knots in json.loads(Path("sectors.json").read_text())
        if (n, d) == (64, 32)
    )
    base = []
    for i in range(8):
        arr = [224 * max(0, k * k - i * i) for k in range(-8, 8)]
        upper = (sum(arr) + abs(sum(x * (-1) ** j for j, x in enumerate(arr)))) // 16
        base.append((i * i, upper * 10**6))
    for t, b in low + sector + base:
        call = sum(c * max(0, i - 224 * t) for i, c in enumerate(full))
        assert call * 10**6 <= b * total
    assert (
        sum(i * c for i, c in enumerate(full)) <= 4820 * sum(full) and SPREAD <= 425**2
    )
    print("Low knots", len(low), len(sector), len(base), "marked error zero")


def moments(counts, prices, den=1):
    total = sum(counts)
    m = ceil(F(sum(n * x for n, x in zip(counts, prices, strict=True)), den * total))
    second = F(
        sum(n * (x - den * m) ** 2 for n, x in zip(counts, prices, strict=True)),
        total * den * den,
    )
    return m, ceil(second)


def centered(full, half):
    source = parse((ROOT / "collective" / "mixture.py").read_text())
    (coeffs,) = (
        literal_eval(a.value)
        for a in source.body
        if isinstance(a, Assign) and a.targets[0].id == "COEFFICIENTS"
    )
    means = []
    peak = 0
    for i, row in enumerate(RATES):
        den = 1000 * 400**4
        qt = [
            sum(a * (e - 4816) ** k * 400 ** (4 - k) for k, a in enumerate(coeffs[i]))
            for e in range(14337)
        ]
        assert min(q - den * p for p, q in zip(row, qt, strict=True)) >= 0
        refs = moments(full, row), moments(half, row), moments(full, qt, den)
        means.append([m for m, v in refs])
        peak = max(peak, *(v for m, v in refs))
    print("Means by band", means, "second moment bound", peak)
    half_blocks = (0, 1, 2, 3, 4, 5, 10, 11)
    base = 0
    slots = [0] * 3
    for block in range(30):
        bands = [BANDS[(3312 + 80 * block + 8 * k) % 512] for k in range(10)]
        assert all(
            BANDS[(3312 + 80 * block + 8 * k + j) % 512] == bands[k]
            for k in range(10)
            for j in range(8)
        )
        h = int(block in half_blocks)
        n = (
            10
            if block in (12, 13, *range(16, 23))
            else 4
            if 23 <= block <= 28
            else 2 + int(block in (0, 3))
            if h
            else 0
        )
        for i, count in enumerate([n, h, 10 - n - h]):
            slots[i] += count
        options = []
        for chosen in combinations(range(10), n):
            for idx in [k for k in range(10) if k not in chosen] if h else [-1]:
                options.append(
                    8
                    * sum(
                        means[b][0 if k in chosen else 1 if k == idx else 2]
                        + int(k == idx)
                        for k, b in enumerate(bands)
                    )
                )
        base += max(options)
    assert slots == [132, 8, 160] and base <= M
    ex2 = (F(3, 5) / G) ** 2 * (2400 * peak + 2400**2)
    print(
        "Maximum assigned base", base, "second x moment billionths", ceil(10**9 * ex2)
    )
    return ex2


def loss():
    a = 170000
    b = min(q - 50 * i * a for i, q in enumerate(LEVELS))
    assert b == -7971776792
    assert 7 * 14336 + PAIR <= 50 * (len(LEVELS) - 1)
    mean = a * (3424 * 4816 + 512 * PAIR) + 512 * b - S
    assert mean > 0
    cost = F(a * a * 3424 * SPREAD, 4 * mean)
    print("Sum margin", mean, "expected shortfall upper", ceil(cost))
    return cost


def estimate(ex2, shortfall, blocks):
    p = PROB**blocks
    aa = p * G - BETA * M
    bb = G * (p + F(5, 3) * BETA)
    assert 0 < aa <= bb and bb - aa == BETA * S * F(5, 3)
    assert p * (1 - T) <= BETA * F(5, 3) * T
    lower = GAMMA / G * (aa - 5 * bb * ex2 - 5 * p * shortfall)
    print(
        "Independent middle blocks",
        blocks,
        "all hit",
        p,
        "charge lower billionths",
        int(lower * 10**9),
    )
    return lower


if __name__ == "__main__":
    assert __debug__
    full, half = grid(False), grid(True)
    check_middle(full)
    check_low(full)
    ex2 = centered(full, half)
    shortfall = loss()
    assert estimate(ex2, shortfall, 1) >= F(170609563, 10**9)
    assert estimate(ex2, shortfall, 3) >= F(1770984, 10**9)

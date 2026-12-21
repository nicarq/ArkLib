from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import pairwise, product
from math import ceil, isqrt

Q = 4294967197
S = 512 * 10**9
GAP = S - F(3, 5) * 509958579976
CUTOFF = S - GAP / 100
CREDIT = F(37, 25000)
DENSITY = F(2**32, Q) ** 4
TV = F(9, 2 * Q**2)
WORDS = 16**4
GRID = sorted(
    Counter(56 * sum(x * x for x in t) for t in product(range(-8, 8), repeat=4)).items()
)


def ramp(x):
    return max(x, 0)


class Guide:
    def __init__(self, levels):
        self.levels = levels
        self.knots = [0, levels[1]]
        for cost in levels[2:]:
            a, b = self.knots[-2:]
            self.knots.append(max(cost, 2 * b - a))
        assert levels == sorted(levels) and levels[0] == 0 and levels[-1] == S
        assert all(x <= y for x, y in zip(levels, self.knots, strict=True))
        assert all(
            2 * y <= x + z
            for x, y, z in zip(self.knots, self.knots[1:], self.knots[2:])
        )

    def price(self, energy):
        return self.levels[min(2850, (energy + 49) // 50)]

    def ticks(self, energy):
        if energy < 0:
            raise ValueError("Negative energy")
        level = min(2849, (energy + 49) // 50)
        v = self.knots[level]
        return 50 * v + (self.knots[level + 1] - v) * (energy + 49 - 50 * level)

    def column(self, base):
        return [(self.ticks(base + d), mass) for d, mass in GRID]


def below_counts(columns, bins, width, base):
    denominator = (WORDS * width) ** len(columns)
    stride = (denominator.bit_length() + 7) // 8
    mask = (1 << (stride * 8 * bins)) - 1
    poly = 1
    for atoms, start in zip(columns, base, strict=True):
        counts = [0] * bins
        for price, mass in atoms:
            k, rem = divmod(price - start, width)
            if k < bins:
                counts[k] += mass * (width - rem)
                if k + 1 < bins:
                    counts[k + 1] += mass * rem
        packed = b"".join(t.to_bytes(stride, "little") for t in counts)
        poly = poly * int.from_bytes(packed, "little") & mask
    packed = poly.to_bytes(bins * stride, "little")
    low = [
        int.from_bytes(packed[j : j + stride], "little")
        for j in range(0, len(packed), stride)
    ]
    return low, denominator


@dataclass
class Block:
    columns: list

    def __post_init__(self):
        self.minima = [atoms[0][0] for atoms in self.columns]
        self.low = sum(self.minima)
        self.high = sum(atoms[-1][0] for atoms in self.columns)
        self.mean = F()
        self.variance = F()
        for atoms in self.columns:
            assert all(u[0] <= v[0] for u, v in pairwise(atoms))
            assert sum(w for _, w in atoms) == WORDS
            a = F(sum(x * w for x, w in atoms), WORDS)
            b = F(sum(x * x * w for x, w in atoms), WORDS)
            self.mean += a
            self.variance += b - a * a
        self.weight = 1 + isqrt(int(self.variance))

    def stoploss(self, threshold, resolution):
        if resolution <= 0:
            raise ValueError("Resolution must be positive")
        if threshold >= self.high:
            return F()
        d = self.mean - threshold
        gap = threshold - self.low
        if gap <= 0:
            return d
        width = ceil(gap / resolution)
        bins = ceil(gap / width)
        low, den = below_counts(self.columns, bins, width, self.minima)
        loss = F(gap * sum(low) - width * sum(j * n for j, n in enumerate(low)), den)
        return d + loss

    def upper(self, threshold, resolution):
        value = self.stoploss(threshold, resolution)
        assert value >= 0
        return DENSITY * value + TV * ramp(self.high - threshold)


def joint(guide, bases, allowance, resolution=128):
    fixed = sum(guide.price(x) for x in bases[240:])
    blocks = [
        Block([guide.column(x) for x in bases[i : i + 8]]) for i in range(0, 240, 8)
    ]
    budget = 50 * (allowance - fixed)
    slack = budget - sum(b.mean for b in blocks)
    weight = sum(b.weight for b in blocks)
    targets = [b.mean + slack * F(b.weight, weight) for b in blocks]
    assert sum(targets) == budget
    quotes = [b.upper(z, resolution) for b, z in zip(blocks, targets, strict=True)]
    return min(S - allowance, sum(quotes) / 50)


def scalar(guide, bases, allowance):
    rho = F(2**32, Q) * (1 + F(9, Q**3))
    fixed = sum(guide.price(x) for x in bases[240:])
    result = F()
    for d in range(-8, 8):
        mass = rho / 16 if d else 1 - 15 * rho / 16
        ticks = sum(guide.ticks(x + 224 * d * d) for x in bases[:240])
        result += mass * ramp(F(ticks, 50) + fixed - allowance)
    return min(S - allowance, result)

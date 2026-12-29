from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product as tuples
from math import comb
from pathlib import Path

from balance import gate
from polynomial import Q

assert __debug__

UNIT = 10**9
HERE = Path(__file__).resolve().parent
LIMIT = 152
TOTAL = 191
BINS = 1024
DEN = 1 << 184


def price_table():
    table = [
        tuple(map(int, line.split()))
        for line in (HERE.parent / "l3/direct11.txt").read_text().splitlines()
    ]
    assert all(
        a == 50 * i and 0 <= b < 512 * UNIT for i, (a, b) in enumerate(table[:1725])
    )
    costs = [b for _, b in table]
    assert costs == sorted(costs)
    lines = []
    for j in range(1722):
        lo, hi = max(0, j - 7), j + 7
        slope = -((costs[lo + 1] - costs[hi + 1]) // (hi - lo))
        lines.append((costs[j + 1] - slope * j, slope))
    top = [max(a + b * j for a, b in lines) for j in range(1723)]
    assert all(0 <= b - a <= c - b for a, b, c in zip(top, top[1:], top[2:]))
    assert all(top[i] >= costs[i + 1] for i in range(1722))
    return [
        top[e // 50] + (top[e // 50 + 1] - top[e // 50]) * (e % 50) // 50 + 1
        for e in range(86017)
    ]


PRICE = price_table()


@cache
def grid(defect):
    assert 0 <= defect <= 128
    counts = [1]
    for i in range(128 - defect):
        w = 1 if i < 32 else 2
        z = [0] * (len(counts) + 64 * w)
        for s, m in Counter(w * a * a for a in range(-8, 8)).items():
            for j, b in enumerate(counts):
                z[j + s] += m * b
        counts = z
    total = 16 ** (128 - defect)
    assert sum(counts) == total
    p = [0] * (14337 - len(counts)) + counts
    tail = 0
    caps = [0] * LIMIT
    for j in range(14336, -1, -1):
        tail += p[j]
        if not tail:
            continue
        bit = total.bit_length() - tail.bit_length()
        if (tail << bit) > total:
            bit -= 1
        assert 0 <= bit and (tail << bit) <= total < (tail << (bit + 1))
        if bit < LIMIT:
            caps[bit] = max(caps[bit], j)
    for j in range(1, LIMIT):
        caps[j] = max(caps[j], caps[j - 1])
    assert all(sum(p[e + 1 :]) << (k + 1) <= total for k, e in enumerate(caps))
    return caps, p


def pack(values, planes=8, total=TOTAL):
    budget = [0] * total
    for _ in range(planes):
        budget = [
            max(values[i] + budget[j - i] for i in range(min(len(values), j + 1)))
            for j in range(total)
        ]
    return budget[-1]


@cache
def allocation(defect, n, extra):
    return pack([PRICE[n * e + extra] for e in grid(defect)[0]])


def square(p):
    raw = int.from_bytes(b"".join(x.to_bytes(48, "little") for x in p), "little")
    assert sum(p) < 2 * DEN
    data = (raw * raw).to_bytes(48 * (2 * len(p) - 1), "little")
    return [
        (int.from_bytes(data[j : j + 48], "little") + DEN - 1) // DEN
        for j in range(0, len(data), 48)
    ]


@cache
def discrete(defect, n, extra, bins=BINS):
    caps, p = grid(defect)
    limit = caps[-1]
    ceiling = PRICE[n * limit + extra]
    cells = [0] * (bins + 1)
    for e in range(limit + 1):
        j = (bins * PRICE[n * e + extra] + ceiling - 1) // ceiling
        cells[j] += p[e]
    den = sum(p)
    h = [(v * DEN + den - 1) // den for v in cells]
    for _ in range(3):
        h = square(h)
    tail = 0
    for i in range(len(h) - 1, -1, -1):
        tail += h[i]
        if (tail << 150) > DEN:
            return (i * ceiling + bins - 1) // bins
    raise ValueError("empty energy grid")


def ordered(defect, n, extra):
    caps, _ = grid(defect)
    out = PRICE[n * caps[-1] + extra]
    for m in range(2, 9):
        k = next(k for k in range(LIMIT) if (comb(8, m) << 154) <= 1 << (m * (k + 1)))
        out += PRICE[n * caps[k] + extra]
    return out


def aggregate(d, upper, product=discrete):
    a = product(d, 5, 14336 if upper else 224)
    b = product(d, 4, 14560 if upper else 448)
    c = product(d, 5, 224)
    return F(10 * a + 20 * b + 34 * c, 512 * UNIT)


def check_small():
    for weights in tuples(range(4), repeat=3):
        p = [v * (DEN // 10) for v in weights]
        result = square(p)
        for k, v in enumerate(result):
            z = sum(
                a * b for i, a in enumerate(p) for j, b in enumerate(p) if i + j == k
            )
            assert (v - 1) * DEN < z <= v * DEN
    cs = (1, 4, 6, 8, 13)
    for planes in (1, 2, 3, 4):
        for lim in range(1, 10):
            assert pack(cs, planes, lim) == max(
                sum(cs[j] for j in v)
                for v in tuples(range(5), repeat=planes)
                if sum(v) < lim
            )
    for defect in range(4):

        def exact(weights, d=defect):
            return sorted(
                sum(
                    w * x * x
                    for w, x in zip(weights, (*digits, *([3] * d)), strict=True)
                )
                for digits in tuples(range(4), repeat=3 - d)
            )

        cap = exact((1, 2, 2))
        for weights in [(2, 1, 2), (2, 2, 1)]:
            assert all(x <= y for x, y in zip(exact(weights), cap, strict=True))


def check():
    check_small()
    density = 300 * F(2**32, Q) ** 128
    planes = 8 * F(1, 2**LIMIT)
    costs = [7 * F(1, 2**154), F(comb(TOTAL + 7, 7), 2**TOTAL), F(1, 2**150)]
    assert all((planes + v) * density < F(1, 2**140) for v in costs)
    print(
        "image exception in units 2^-136, ceiling millionths",
        -(-(planes + costs[-1]) * density * 2**136 * 10**6 // 1),
    )
    for d in (0, 8, 16, 24, 31, 32, 33, 34, 35, 40, 64, 96, 128):
        print(
            "rank",
            128 - d,
            "ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening)",
            *[
                -(-c * 10**6 // 1)
                for c in (
                    aggregate(d, True, ordered),
                    aggregate(d, True, allocation),
                    aggregate(d, True, lambda *a: discrete(*a, bins=256)),
                    aggregate(d, True),
                    aggregate(d, False),
                )
            ],
            flush=True,
        )
    assert (
        aggregate(31, True, allocation)
        < F(949, 1000)
        < F(975, 1000)
        < aggregate(32, True, allocation)
    )
    assert aggregate(34, True) < F(969, 1000) < F(975, 1000) < aggregate(35, True)
    assert aggregate(0, True) < F(275, 1000)
    assert aggregate(0, False) < F(95, 1000)
    assert aggregate(40, False) < F(49, 100)
    dense = F(
        44 * discrete(0, 5, 224) + 19 * discrete(0, 4, 448) + discrete(0, 4, 14560),
        512 * UNIT,
    )
    score = gate(comb(126, 31), 63, 6) * (1 - dense) - F(52129284, 10**9)
    assert dense < F(98, 1000) and score > F(274, 10000)
    print("dense suffix", dense, "shift score floor x10^6", score * 10**6 // 1)


if __name__ == "__main__":
    check()

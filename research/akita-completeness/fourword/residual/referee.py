import json
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise, product
from math import ceil, comb, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

levels, rates, bands = json.loads(Path(sys.argv[1]).read_text())
assert (
    sha256(json.dumps([levels, rates]).encode()).hexdigest()
    == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
q = 2**32 - 99
floor = 0
for j, i in enumerate(bands):
    positions = range(j, 6144, 512)
    assert sum(x < 3072 for x in positions) == 6
    assert sum(3072 <= x < 3312 for x in positions) == int(i < 2)
    assert sum(3312 <= x < 5712 for x in positions) == (4 if i == 1 else 5)
    assert sum(5712 <= x < 5904 for x in positions) == int(i in (1, 2))
    floor += rates[i][0] * (4 if i == 1 else 5)
    for d in range(3):
        assert [x // 3 for x in positions if x < 3072 and x % 3 == d] == [
            (171 * (j - d)) % 512 + t for t in [0, 512]
        ]
assert floor == 7726610880
for r in rates:
    hull = []
    for j, y in enumerate(r):
        while len(hull) > 1:
            a, b = hull[-2:]
            if (r[b] - r[a]) * (j - b) < (y - r[b]) * (b - a):
                break
            hull.pop()
        hull.append(j)
    for a, b in pairwise(hull):
        assert r[b] >= r[a]
        for j in range(a, b + 1):
            assert (
                (r[j] - 1) * (b - a)
                <= r[a] * (b - j) + r[b] * (j - a)
                <= r[j] * (b - a)
            )
print("layout, physical floor, convex minorants passed", flush=True)

for l, m, h in product(range(-8, 8), repeat=3):
    z = l + 16 * m + 256 * h
    assert 126976 * h * h <= 3 * z * z + 83776
    assert (z + 8) % 16 - 8 == l and ((z - l) // 16 + 8) % 16 - 8 == m
for d in range(128):
    assert (
        sum((2 - int(i % 4 == 0)) * (2 - int((i + d) % 4 == 0)) for i in range(128))
        <= 416
    )
n = 1 << 98


def hits(length, weight, cut, sites):
    if not sites:
        return cut
    if cut == 0 or len(sites) > weight:
        return 0
    if cut == comb(length, weight):
        return comb(length - len(sites), weight - len(sites))
    top = length - 1
    first = comb(top, weight)
    left = 0 if top in sites else hits(top, weight, min(first, cut), sites)
    return left + hits(top, weight - 1, max(cut - first, 0), sites - {top})


means = [F(sum(hits(128, 31, n, {i}) for i in range(r, 128, 4)), n) for r in range(4)]
assert sum(means) == 31 and max(abs(m - F(31, 4)) for m in means) < F(16, 100)
assert 62 - min(means) <= F(54408, 1000)
p = F(246, 1000)
for d in range(1, 5):
    assert F(hits(128, 31, n, set(range(d))), n) <= p**d


def lower(length, weight, cut, d):
    if length < 121 or weight < d:
        return 0
    if cut == comb(length, weight):
        return comb(length - d, weight - d)
    first = comb(length - 1, weight)
    return lower(length - 1, weight, min(first, cut), d) + lower(
        length - 1, weight - 1, max(0, cut - first), d
    )


b = [F(lower(128, 31, n, d), n) for d in range(1, 5)]
for part in [[1, 1, 1, 1], [1, 1, 2], [1, 3], [2, 2], [4]]:
    assert 256 * F(24, 32) * prod(b[d - 1] for d in part) >= F(3, 5)
z2, z3, z4 = [256 * p**i for i in (2, 3, 4)]
assert (
    12 * z4 - F(9, 5) + max(0, z2 - 9 * z4, 6 * z3 - 18 * z4) / 16 < F(1774, 1000) ** 4
)
for d, bound in [(2, 7), (4, F(31, 10) ** 4)]:
    assert (
        sum(
            F(comb(32, j) * comb(96, 31 - j), n) * (j - F(31, 4)) ** d
            for j in range(32)
        )
        < bound
    )
c = F(5, 258048)
cp = F(3, 126976)
assert (F(31, 10) + F(16, 100)) ** 4 < 147 and 6 * 7**2 == 2 * 147
assert c**4 * 147 * (30 * 28672**2) ** 2 < 11**4
assert 2 * c**2 * 416 <= 16 * F(14, 100000) ** 2
assert cp * F(54408, 1000) <= F(1286, 10**6) and 83776 * 448 <= 296 * 126976
assert cp / c * 11 < 14 and cp / c * F(1774, 1000) * F(14, 100000) < F(303, 10**6)
print("raw fourth moment constants, carried digits, high scaling passed", flush=True)

s = 512 * 10**9
g = s - F(3, 5) * 509958579976
d = F(1003291, 10**6)
assert (1 - F(32792826, 10**10)) * (1 - F(15, 10**10)) * d > 1
fee = F(204, 1000) * F(1000, 199) / g * (s - F(15037, 25000) * floor)
coefficient = 1000 * d * F(1000, 199) / g * F(5, 3) * (s - g / 100)
assert fee < F(2525, 1000) and coefficient < 20799
print("opening and response coefficients", fee, coefficient, flush=True)
guide = [0]
slope = 0
for y in levels[1:] + [s] * 700:
    slope = max(slope, y - guide[-1])
    guide.append(guide[-1] + slope)
assert all(x <= y for x, y in zip(levels, guide))
mass = 2**28
squares = Counter(sum(d * d for d in ds) for ds in product(range(-8, 8), repeat=4))
bins = Counter()
for x, count in squares.items():
    bins[(56 * x + 49) // 50] += count
assert max(bins) == 287 and sum(bins.values()) == 65536
fees = {}
for line in Path(sys.argv[2]).read_text().splitlines()[2:]:
    i, cap, scale, *row = map(int, line.split())
    fees[i, cap, scale] = row
assert len(fees) == 70
scales = [1200, 1400, 1500, 1550, 1600]
for i, r in enumerate(rates):
    m = 4 if i == 1 else 5
    extra = 224 * int(i in (1, 2)) + 49 * int(i < 2)
    profile = [0] * 2009
    start = 0
    for cap in [5500, 6000, 7000, 8000, 10000, 14336]:
        denoms = {}
        while start <= cap:
            end = min(cap, start + 7)
            j = (m * end + m - 1 + extra + 49) // 50
            denoms.setdefault(j, m * (r[start] - 1))
            start = end + 1
        for offset, den in denoms.items():
            for k, v in enumerate(guide[offset : offset + len(profile)]):
                profile[k] = max(profile[k], -(-204800 * v // den))
        if i >= 2 and cap != 14336:
            continue
        quotes = []
        for v in range(1722):
            if i >= 2:
                quotes.append([max(0, F(profile[v], 204800) - F(3, 5))])
                continue
            law = Counter()
            for x, count in bins.items():
                a, b = divmod(profile[v + x], 4096)
                law[a] += count * (4096 - b)
                if b:
                    law[a + 1] += count * b
            assert sum(law.values()) == mass
            mu = F(sum((x - 30) * n for x, n in law.items()), 50 * mass)
            tv = F(9, 2 * q**2) * max(0, F(profile[v + 287], 204800) - F(3, 5))
            density = F(2**128, q**4)
            if min(law) >= 30 or max(law) <= 30:
                quotes.append([density * max(0, mu) + tv] * 8)
                continue
            partial = {0: 1}
            row = []
            for k in range(1, 9):
                nxt = {}
                lim = 240 - (8 - k) * min(law)
                for a, count in partial.items():
                    for j, num in law.items():
                        if a + j < lim:
                            nxt[a + j] = nxt.get(a + j, 0) + count * num
                partial = nxt
                below = sum(
                    (30 * k - j) * count for j, count in partial.items() if j < 30 * k
                )
                row.append(density * (mu + F(below, 50 * k * mass**k)) + tv)
            quotes.append(row)
        for scale in scales:
            losses = [
                1480 * F(max(0, 50 * v - 49 - 19664), scale) ** 4 for v in range(1722)
            ]
            row = [
                ceil(max(10**6 * y - pen for y, pen in zip(column, losses)))
                for column in zip(*quotes)
            ]
            assert row == fees[i, cap, scale], (i, cap, scale, row, fees[i, cap, scale])
        print("direct dynamic programming matched five rows", i, cap, flush=True)

import json
import sys
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

M = 10**6
Q = 2**32 - 99
S = 512 * 10**9
V0 = 7726610880
rate = F(1000, 199) / (S - F(3, 5) * 509958579976)
E = F(1003291, M) * rate * (S - F(3, 5) * V0)
assert ceil(E * 10**9) == 12415777081
assert 3 + F(12415777081 * 8078, 10**9) < 100309
assert 3 + F(12415777081 * 8079, 10**9) > 100309


def distribution(weights):
    xs = [1]
    for w in weights:
        nxt = [0] * (len(xs) + 64 * w)
        for d in range(-8, 8):
            for i, n in enumerate(xs):
                nxt[i + d * d * w] += n
        xs = nxt
    return xs


cdf = distribution([1, 2, 2, 2] * 32)
assert sum(cdf) == 16**128
energy = F(201, 200) * F(sum(cdf[8201:]), 16**128)
sigma = F(352, 7)
u = F(28, sigma)
mom = [
    factorial(2 * j)
    * sum(comb(2 * j, h) * u**h / factorial(h) for h in range(2 * j + 1))
    for j in range(23)
]
for _ in range(63):
    mom = [
        sum(comb(j, h) * mom[j - h] * factorial(2 * h) for h in range(j + 1))
        for j in range(23)
    ]
spec = F(201, 200) * (16 * sigma / 38000) ** 44 * mom[-1]
assert energy * 10**18 < 343 and spec * 10**18 < 451
fee = 10**9 * rate * S * (F(251 * 218, 250 * 2**289) + 13888 * (energy + spec))
opening = F(204, 1000) * rate * (S - F(15037, 25000) * V0)
assert fee < F(137542, M) and opening < F(2524454, M) and fee + opening < 3
print(
    "T1 event masses scaled by 10^18 and fees in millionths of a ppb",
    ceil(energy * 10**18),
    ceil(spec * 10**18),
    ceil(fee * M),
    ceil(opening * M),
    flush=True,
)

levels, rates, bands = json.loads(Path(sys.argv[1]).read_text())
guide = [0]
inc = 0
for y in levels[1:] + [S] * 700:
    inc = max(inc, y - guide[-1])
    guide.append(guide[-1] + inc)
grid = Counter()
for cost, n in enumerate(distribution([1] * 4)):
    if n:
        grid[(56 * cost + 49) // 50] += n
assert sum(grid.values()) == 16**4
max_bin = (16972 + 28672 + 49) // 50
widest = [F(0)] * (max_bin + 1)
for i, tariff in enumerate(rates):
    mul = 4 if i == 1 else 5
    offsets = {}
    start = 0
    for cap in (5500, 6000, 7000, 8000, 10000, 14336):
        while start <= cap:
            last = min(cap, start + 7)
            j = (
                mul * last + mul - 1 + 224 * int(i in (1, 2)) + 49 * int(i < 2) + 49
            ) // 50
            offsets.setdefault(j, mul * (tariff[start] - 1))
            start = last + 1
    hinge = []
    for n in range(max_bin + 1 + max(grid)):
        peak = max(-(-204800 * guide[s + n] // den) for s, den in offsets.items())
        hinge.append(max(0, peak - 122880))
    for v in range(max_bin + 1):
        charge = F(hinge[v], 204800)
        if i < 2:
            charge = F(
                sum(m * hinge[v + j] for j, m in grid.items()), 16**4 * 204800
            ) * F(2**32, Q) ** 4 + F(9 * hinge[v + max(grid)], 2 * Q**2 * 204800)
        widest[v] = max(widest[v], F(ceil(charge * M**2), M))

for y, U, R, k, s, a, b, t in [
    (16496, 860160, 6180000, 1885, 1056, 20, 405, F(94, 100)),
    (16971, 694488, 4425000, 1354, 756, 31, 460, F(108, 100)),
]:
    assert F(189, 155) * (11 + F(1774, 1000) * F(14, 100000) * R) <= k
    assert F(189, 155) ** 2 * (121 + (F(14, 100000) * R) ** 2) <= s * s
    budget = a * (F(k, 1000) ** 4 + 3 * t**4) + b * (F(s, 1000) ** 2 + t**2)
    for y1 in (14336, y, y + 1):
        candidates = [(0, -1)]
        for v in range((y1 + 28672 + 49) // 50 + 1):
            h = max(0, 50 * v - 49 - y1)
            r = F(17 * (isqrt(y1 * 4096**2 - 1) + 1), 4096)
            x = F(isqrt(256**2 * h * 4096**2), 4096)
            lo = (
                max(126976 * h - 448 * 83776, 3 * max(0, x - r) ** 2)
                - 3 * F(54408, 1000) * U
            ) / 126976
            lo = F(lo * 1000 // 1, M)
            arg = max(-t, lo)
            pen = (arg + t) ** 2 * (a * ((arg - t) ** 2 + 2 * t**2) + b)
            assert pen == a * (arg**4 + 4 * t**3 * arg + 3 * t**4) + b * (arg + t) ** 2
            candidates.append((widest[v] - pen, v))
        value, idx = max(candidates)
        print(
            "Y limit, active bin and price in micro-ppm",
            y1,
            idx,
            ceil(M * (value + budget)),
        )
        assert (value + budget <= 1480) == (y1 <= y)

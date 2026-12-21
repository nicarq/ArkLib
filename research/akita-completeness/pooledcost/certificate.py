import json
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

levels, prices, bands = json.loads(Path(sys.argv[1]).read_text())
assert sha256(json.dumps([levels, prices]).encode()).hexdigest() == (
    "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
assert all(len(p) == 14337 and p == sorted(p) for p in prices)

coefficients = (
    (364449842473, 114127452044, 15042460219, 1007761968, 32328084),
    (212966067335, 59505508419, 7260410543, 458190698, 21983534),
    (156343692543, 56055983181, 8711112934, 707806167, 34233712),
    (150011867241, 54080190891, 8468750757, 692213209, 34361309),
)
centers = (
    (379379979, 394630180, 379401844),
    (220185918, 227580744, 220199474),
    (165042150, 174027437, 165055335),
    (158470798, 167215101, 158484524),
)
den = 1000 * 400**4
m = (5, 4, 5, 5)
blocks = (0, 1, 2, 3, 4, 5, 10, 11)
whole = (
    3,
    2,
    2,
    3,
    2,
    2,
    0,
    0,
    0,
    0,
    2,
    2,
    10,
    10,
    0,
    0,
    10,
    10,
    10,
    10,
    10,
    10,
    10,
    4,
    4,
    4,
    4,
    4,
    4,
    0,
)
assert len(whole) == 30 and sum(whole) == 132 and len(blocks) == 8
residual = [10 - n - int(b in blocks) for b, n in enumerate(whole)]
assert sum(residual) == 160

grid = [1]
for w in [1] * 16 + [2] * 48 + [1] * 16 + [2] * 48:
    counts = [0] * (len(grid) + 64 * w)
    for e, n in enumerate(grid):
        if n:
            for digit in range(-8, 8):
                counts[e + w * digit * digit] += n
    grid = counts
    if len(grid) == 7169:
        halves = grid
assert sum(grid) == 16**128 and sum(halves) == 16**64

offset = []
absolute = F(0)
unsplit = F(0)
budgets = []
for i, p in enumerate(prices):
    a, b, c = centers[i]
    q = [
        sum(k * (e - 4816) ** j * 400 ** (4 - j) for j, k in enumerate(coefficients[i]))
        for e in range(14337)
    ]
    assert a == ceil(F(sum(n * p[e] for e, n in enumerate(grid)), 16**128))
    assert b == ceil(F(sum(n * p[2 * e] for e, n in enumerate(halves)), 16**64))
    assert c == ceil(F(sum(n * q[e] for e, n in enumerate(grid)), den * 16**128))
    shift = max(0, q[0] - c * den)
    offset.append(F(shift, den))
    lower = [F(0)] * 14337
    rate = None
    for t in range(14336 * m[i], 0, -1):
        candidate = F(m[i] * (p[t // m[i]] - p[0]), t)
        rate = candidate if rate is None else min(rate, candidate)
        if t <= 14336:
            rate = min(rate, F(p[t] - p[0], t))
            lower[t] = t * rate
    for t, budget in enumerate(lower):
        cost = max(0, (p[t] - a) * den, q[t] - c * den - shift)
        half = max(0, p[2 * t] - b + 1) * (den // 2) if t <= 7168 else 0
        if budget:
            unsplit = max(unsplit, cost / (den * budget))
            absolute = max(absolute, cost / (den * budget), half / (den * budget))
        else:
            assert cost == half == 0
    budgets.append(lower)

cells = [bands[(3312 + j) % 512] for j in range(2400)]
assert [cells.count(i) for i in range(4)] == [m[i] * bands.count(i) for i in range(4)]
floor = sum(prices[i][0] for i in cells)
assert floor == 7726610880
baseline = F(0)
inventory = sum(centers[i][0] for i in cells)
for b in range(30):
    rows = [cells[80 * b + 8 * r] for r in range(10)]
    assert cells[80 * b : 80 * b + 80] == [i for i in rows for _ in range(8)]
    baseline += 8 * sum(sorted((offset[i] for i in rows), reverse=True)[: residual[b]])
    if b in blocks:
        inventory += 8 * max(centers[i][1] + 1 - centers[i][0] for i in rows)
    for j in range(residual[b]):
        choices = sorted(rows)[j : j + 11 - residual[b]]
        inventory += 8 * max(centers[i][2] - centers[i][0] for i in choices)
assert inventory == 509958579976
alpha, beta0, gamma = F(3, 5), F(37, 25000), F(200, 199)
S = 512 * 10**9
g = S - alpha * inventory
d = alpha + beta0
print("floor", floor, "offset", baseline)
print("ceiling from floor in ppb", ceil(5 * gamma * (S - d * floor) / g * 10**9))

for ratio in (absolute, unsplit):
    assert ratio > 0 and alpha * baseline / g < F(4, 5)
    knee = floor + (F(4, 5) * g / alpha - baseline) / ratio
    assert floor < knee < S / d
    assert d * g <= 5 * alpha * ratio * (S - d * knee)
    bound = 5 * gamma * (S - d * knee) / g
    print("ratio", ratio, "knee", knee)
    if ratio == absolute:
        deterministic = bound
        assert ceil(bound * 10**9) == 12371612136
        print("deterministic ppb", ceil(bound * 10**9))
        continue
    for i, lower in enumerate(budgets):
        charge = 0
        for t, count in enumerate(halves):
            unpaid = F(prices[i][2 * t] - centers[i][1] + 1, 2) - ratio * lower[t]
            charge += count * max(0, ceil(unpaid))
        print("per-half mean ceiling", i, ceil(F(charge, 16**64)))
        assert charge <= 10 * 16**64
    qf = 2**32 - 99
    density = F(201, 200)
    assert density >= F(251, 250) * F(2**32, qf) ** 1280
    correction = 5 * gamma * d * 128 * 10 * density / (g * ratio)
    expected = bound + correction + deterministic / 2**76
    print("split correction in trillionths", ceil(correction * 10**12))
    print("local comparison ppb", ceil(expected * 10**9))
    assert ceil(expected * 10**9) == 12362585656

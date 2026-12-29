import csv
import sys
from fractions import Fraction as Q
from functools import cache
from math import log2
from pathlib import Path

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sys.path.extend((str(base), str(base.parent / "l3")))
import propagate as p
from separate import log_upper, scale
from tiles import COUNTS, TABLE, UNIT, quantile

assert __debug__
assert quantile(1) == 10941
assert Q(2**32, 2**32 - 99) ** (296 * 128) * Q(1000000002, 1000000000) < Q(1001, 1000)
assert Q(1001, 1000) * (2368 * Q(1, 2**160) + Q(1, 2**144)) + Q(1, 2**153) + Q(
    39, 40
) ** 4096 < Q(1, 2**143)
assert [
    sum(1 for i in range(300) if i not in range(290, 294) and (30 + i) % 64 == b // 8)
    for b in range(512)
] == [n - (b < 32) for b, n in enumerate(COUNTS)]


def power(x):
    j = x // 1
    y = p.exp2up(x - j)
    return y << j if j >= 0 else p.up(y, 1 << (-j))


m = p.counts(1)
mode = m.index(max(m))
t = 22
pen = []
for i, h in enumerate(m):
    x = max(-Q(1, 15), Q(50 * i - 4816, 10000))
    z = Q(2, 5) * x + 3 * x * x
    if i > mode:
        z = max(z, Q(round((512 - log2(h) - 9) * 10**6), t * 10**6))
    pen.append(round(z * UNIT))
assert pen == sorted(pen)
H = log_upper(sum(h * power(Q(t * w, UNIT)) for h, w in zip(m, pen)), p.ONE << 512)
assert H == 40559893
costs = [[0]]
for _ in range(5):
    a = costs[-1]
    costs.append(
        [
            min(
                a[k - j] + pen[j]
                for j in range(max(0, k - len(a) + 1), min(k + 1, len(pen)))
            )
            for k in range(len(a) + len(pen) - 1)
        ]
    )


@cache
def price(i, n):
    return max(TABLE[min(len(TABLE) - 1, i + k)] - h for k, h in enumerate(costs[n]))


def evaluate(residual, groups):
    assert len(residual) == 512 and min(residual) >= 0
    fee = Q(144 * groups * scale + 2368 * H, t * scale)
    bill = sum(
        price(p.up(v + 14336 * (b < 32), 50), COUNTS[b] - (b < 32))
        for b, v in enumerate(residual)
    )
    return (fee + Q(bill, UNIT)) / 512


def maximum(o, g):
    l, r = 0, 80000
    while l + 1 < r:
        z = (l + r) // 2
        if evaluate(
            [z + o * (b < 240) + 224 * (80 <= b < 272) for b in range(512)], g
        ) <= Q(39, 40):
            l = z
        else:
            r = z
    return l


print("mgf", H)
assert maximum(5800, 26) == 20214
for g in (26, 13, 7):
    print(
        "groups",
        g,
        "uniform z by opening",
        [(o, maximum(o, g)) for o in (5000, 5800, 6000, 7000, 14336)],
    )
for tag in ("first", "second"):
    scores = []
    with (
        (base.parent / "l3" / (tag + ".csv")).open() as f,
        (base.parent / "l3" / (tag + "_z.csv")).open() as h,
    ):
        for row, data in zip(csv.reader(f), csv.reader(h), strict=True):
            assert len(row) == len(data) == 514 and row[:2] == data[:2]
            residual = [int(x) - 4816 * n for x, n in zip(row[2:], COUNTS)]
            for b, z in enumerate(data[2:]):
                o = residual[b] - int(z) - 224 * (80 <= b < 272)
                assert 0 <= o <= 14336 * (b < 240)
            scores.append(evaluate(residual, 26))
    print(tag, len(scores), float(max(scores)))
    assert len(scores) == 48 and max(scores) < Q(849, 1000)

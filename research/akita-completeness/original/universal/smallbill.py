import sys
from fractions import Fraction as Q
from functools import cache
from math import log2
from pathlib import Path

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sys.path.extend((str(base), str(base.parent / "l3")))
import propagate as p
from separate import log_upper, scale
from tiles import TABLE, UNIT, quantile

assert __debug__
assert quantile(1) == 10941
assert Q(2**32, 2**32 - 99) ** (296 * 128) * Q(1000000002, 1000000000) < Q(1001, 1000)
assert Q(1001, 1000) * (2368 * Q(1, 2**160) + Q(1, 2**144)) + Q(1, 2**153) + Q(
    39, 40
) ** 4096 < Q(1, 2**143)


def power(x):
    j = x // 1
    y = p.exp2up(x - j)
    return y << j if j >= 0 else p.up(y, 1 << (-j))


m = p.counts(1)
mode = m.index(max(m))
t = 30
pen = []
for i, h in enumerate(m):
    x = max(-Q(3, 25), Q(50 * i - 4816, 10000))
    z = Q(6, 5) * x + 5 * x * x
    if i > mode:
        z = max(z, Q(round((512 - log2(h) - 10) * 10**6), t * 10**6))
    pen.append(round(z * UNIT))
assert pen == sorted(pen)
H = log_upper(sum(h * power(Q(t * w, UNIT)) for h, w in zip(m, pen)), p.ONE << 512)
assert H > 0
costs = [[0]]
for _ in range(3):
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


fee = Q(13 * 144 * scale + 768 * H, t * 512 * scale)
for n in range(4):
    v = next(i for i in range(2000) if fee + Q(price(i, n), UNIT) > Q(39, 40))
    print(n, 50 * (v - 1))
print(H)
assert H == 159247360
for n, v in enumerate([52450, 47600, 42750, 37900]):
    assert fee + Q(price(v // 50, n), UNIT) <= Q(39, 40)
assert len({(30 + i) % 64 for i in range(230, 290)}) == 60
assert (
    max(
        sum(
            (30 + 10 * r + j) % 64 == i
            for r in (12, 13, *range(16, 23))
            for j in range(10)
        )
        for i in range(64)
    )
    == 2
)

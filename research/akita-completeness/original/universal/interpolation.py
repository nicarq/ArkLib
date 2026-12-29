from fractions import Fraction as F
from functools import cache
from math import comb

from openingband import Q, q, scale, up

assert __debug__


@cache
def leaf(p, full):
    if not full:
        return scale
    return up(
        sum(comb(p, j) * comb(2 * j, j) * 4 ** (p - j) for j in range(p + 1)) * scale,
        8**p,
    )


@cache
def mom(a, k, p, full):
    if a == 0:
        return up(leaf(p, full) ** k, scale ** (k - 1))
    first = mom(a - 1, k * 2, p, full)
    if k == 1:
        return first
    return first + up(comb(k, 2) * mom(a - 1, k - 1, p * 2, full), 2**127)


for a, v in [(11, 410), (12, 490)]:
    assert mom(a, 1, 1, True) * 2**v < scale
    assert mom(a, 1, 1, False) < 2 * scale

for bit in range(-1, 12):
    mn = min(
        sum(
            1
            for i in range(4096)
            if ((8 * (i // 16) + j) % 11) < 9 and (bit < 0 or (i >> bit & 1) == z)
        )
        for j in range(11)
        for z in [0, 1]
    )
    assert mn >= (3344 if bit < 0 else 1648)


def phi(bits, beta, v, size):
    return min(128, max(0, beta + 1 - F(v * bits, size)))


for initial, sz, v, beta in [(3344, 4096, 490, 285), (1648, 2048, 410, 160)]:
    for removed in range(1 + initial - 352):
        assert phi(initial - 352 - removed, beta, v, sz) <= F(115, 1000) * removed

density = F(Q - 1, Q - 2) ** 12
G0 = 10 * density * (Q - 1) * (F(1, 2**265) + 24 * F(1, Q * 2**139)) / (2**17 - 1)
G1 = 10 * density * (Q - 1) * (F(1, 2**285) + 24 * F(1, Q * 2**160))
total = G0 + G1 + 4 * comb(12, 2) * F(1, Q**2)
print(
    "point costs in 2^-146",
    float(G0 * 2**146),
    float(G1 * 2**146),
    float(total * 2**146),
)
assert total * 2**146 < F(1, 2)
assert 99 * 513 < 52000
assert all(
    F(4, 7) * (1 - F(1, 8 ** (9 - j)) / F(3, 7) ** (8 - j)) >= F(1, 2) for j in range(9)
)
assert 1470000 * 52000 < 18 * q
assert 3**18 < 2**29
assert total + 10 * F(1, 2**182) < F(1, 2**145)
assert all(
    sum(1 for d in range(88) if d % 11 < 9 and d % 8 == j) == 9 for j in range(8)
)
for h in range(1, 31):
    n = 4096 * h
    w = F(686, 1000)
    z = F(115, 1000)
    a = 2048 * h + 112 * h * 17 + w * (n + 4608 * h)
    b = 128 * h + 9 * z * n
    extra = 16384 * (31 - h)
    limit = (4 * n - a - b - extra - 2 * 2250) / (2 * w + 2 * 9 * z + 32)
    if h >= 28:
        print(h, float((4 * n - a - b - extra) / 2), int(limit))
        assert int(limit) == [140, 661, 1182][h - 28]

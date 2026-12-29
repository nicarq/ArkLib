from fractions import Fraction as F
from itertools import combinations
from math import log2

from tentiles import Q, partial, q, strong
from tenz import A, bad, ordinary

assert __debug__
hidden = set(range(10, 34))
for r in [6, 7, 8, 10]:
    vertices = {
        v
        for v in range(64)
        if (k := 64 * r - 414 + v) >= 0
        and k % 10 >= 4
        and k // 10 in [*range(12), 14, 15, *range(23, 30)]
    } - hidden
    assert (
        len(vertices) >= 18
        and sum(v % 2 == 0 and v + 1 in vertices for v in vertices) >= 5
    )
    partial(vertices, hidden)
    if r != 6:
        assert all({(v >> i) & 1 for v in vertices} == {0, 1} for i in range(6))

cells = range(32, 80)


def rank(axes, mask, common):
    E = {(j & mask, j & ~mask) for j in cells if j & axes}
    R = {x for x, y in E}
    C = {y for x, y in E}
    dr = {x: sum(u == x for u, v in E) for x in R}
    dc = {y: sum(v == y for u, v in E) for y in C}
    groups = [R]
    if common:
        for a in (16, 32, 64, 128, 256):
            if mask & a:
                groups.extend([{x for x in R if x & a == z} for z in [0, a]])
    costs = []
    for H in groups:
        costs.append(
            len(E)
            - max(
                u + v - int((x, y) in E)
                for x, u in [(i, dr[i]) for i in H] + [(-1, 0)]
                for y, v in [*dc.items(), (-1, 0)]
            )
        )
    return max(costs)


for x, y in combinations((1, 2, 4, 8), 2):
    assert min(rank(x + y, s, True) for s in range(1, 512) if not s & (x + y)) >= 15
for x, y, z in [(1, 2, 4), (2, 1, 4), (4, 1, 2)]:
    assert (
        min(rank(x, s, False) for s in range(1, 512) if s & y and not s & (x + z)) >= 11
    )
h = F(1, 2**16)
e = 6 * 127 * 512 * h**15
e += 3 * 64 * 512 * h**11 * 3 * (4 * h**3 + h**4) * 2 * h
e += 2 * h**23
assert F(2**32, q) ** (126 * 128) * (1 + F(1, 2**128)) < F("1.001")
weak = F("1.001") * h**23
assert 864 * q ** (3 * 128 + 511) < F(q**1024, 2**3000)
assert max(weak, ordinary) < F(1, 2**350)
alg = max(F("1.001") * e, bad, strong)
assert A + F(1, 2**193) + F(8, Q - 2) * F(1, 2**67) < F(1, 2**189)
loss = 20 * (alg * 2**67 + F(1, 2**350) * 2**193)
print(-log2(alg), -log2(loss))
assert loss + F(1, 2**141) + F(1, 2**155) < F(1, 2**140)

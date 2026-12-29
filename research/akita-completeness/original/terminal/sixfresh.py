from fractions import Fraction as F
from itertools import combinations
from math import comb, log2

from tentiles import Q, face, q, strong, weak

assert __debug__
u = F(1, 2**12)
d = u**2
ratio = (9 * d**4) ** 2 + 6 * d * (12 * d**3 + 9 * d**4) ** 2
pencil = 3 * (4 * d**3 + d**4) ** 2 * 2 * d
algebra = ratio + pencil + 3 * d**10 + (d**2 + d**3) ** 5
print("algebra", -log2(algebra))


def geometry(r):
    t = (5, 6, 7, 1, 2, 3)[r]
    k = (15808 + 128 * t) % 1024
    J = {
        j
        for j in range(510)
        if not (512 * r + j) % 3 and k <= (512 * r + j) // 3 < k + 128
    }
    B = [
        b
        for b in range(8)
        if all(
            sum(j in J for j in range(8 * y, 8 * y + 6)) >= 2
            for y in range(8 * b, 8 * b + 8)
        )
    ]
    edges = [{x, y} for x, y in combinations(B, 2) if (x ^ y).bit_count() == 1]
    assert len(B) >= 5 and any(a.isdisjoint(b) for a, b in combinations(edges, 2))
    faces = min(sum(j >> z & 1 == x for j in J) for z in range(3, 9) for x in [0, 1])
    loss = F(0)
    for S in range(1, 512):
        if S & 56:
            continue
        R = {}
        for j in J:
            if j & 48:
                R[j & S] = R.get(j & S, 0) + 1
        N = sum(R.values()) - max(R.values())
        h = len(R) - 1
        assert N > h
        loss += len(R) * comb(N, h) * u ** (N - h)
    print(r, k, len(J), B, faces, -log2(loss))
    return loss, faces


costs = [geometry(r) for r in range(6)]
fee = F(2**20)
n = min(k for _, k in costs)
bad = fee * (algebra + max(y for y, _ in costs) + 6 * u ** (n - 1))
assert max(bad, strong) < F(1, 2**137)
assert 5 * max(fee * d**39, weak) * 2**192 < F(1, 2**155)
assert F(7, Q) + max(fee * u ** (n - 1), face) < F(1, 2**110)
assert 4096 * F(2**32, q) ** (65 * 2048) < fee
print("after total fee", -log2(bad))

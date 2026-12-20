from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from singlelow import ceiling, code, collision, radical


def binary_remainder(x, r):
    m = sum(1 << j for j in range(r + 1) if j & r == j)
    while x.bit_length() > r:
        x ^= m << (x.bit_length() - r - 1)
    return x


@cache
def packed_rank(r):
    rows = {}
    for i in range(16):
        entries = [1 << i, 1 << (64 + i)]
        for j in range(1, 4):
            entries.append((1 << (i + 16 * j)) ^ (1 << (i + 64 + 16 * (4 - j))))
        for v in entries:
            x = binary_remainder(v, r)
            while x:
                k = x.bit_length()
                if k in rows:
                    x ^= rows[k]
                else:
                    rows[k] = x
                    break
    n = len(rows)
    assert max(r - 48, min(r, 16)) <= n <= min(r, 80)
    return n


@cache
def two_masks(j):
    if j > 62:
        return 0
    assert j % 2 == 0
    return comb(j, j // 2) * comb(128 - j, 31 - j // 2)


@cache
def opposite():
    a = [1]
    for n in [2] * 16 + [4] * 16 + [1] * 32:
        b = [comb(n, j) if n == 1 or j % 2 == 0 else 0 for j in range(n + 1)]
        result = [0] * (len(a) + n)
        for j, x in enumerate(a):
            for k, y in enumerate(b):
                result[j + k] += x * y
        a = result
    assert sum(a) == 2**96
    return F(sum(x * two_masks(i) for i, x in enumerate(a) if i % 2 == 0), 2**196)


@cache
def binary_mass(r):
    theta = F(31, 128)
    density = F(1, 2**98) / theta**31 / (1 - theta) ** 97
    assert all(two_masks(j + 2) <= two_masks(j) for j in range(0, 62, 2))
    count = sum(comb(128 - r, i) * two_masks(i + i % 2) for i in range(63))
    return min(
        F(1),
        F(2 ** (128 - r), 2**98),
        density * (1 - theta) ** r,
        density**2 * (theta**2 + (1 - theta) ** 2) ** r,
        F(count, 2**196),
    )


@cache
def loss(v, k):
    if v < 2:
        return radical(F(1, 2 ** (129 if not v else 98)))
    bounds = []
    for order in range(128):
        count = code(128, order)[k] - code(128, order + 1)[k]
        if not count:
            continue
        t = F(count * factorial(k), 96**k)
        rank = 128 - order
        mass = collision(rank) if v == 2 else binary_mass(packed_rank(rank))
        if v == 3 and k == 2 and order == 64:
            mass = min(mass, opposite())
        bounds.append((radical(mass), t))
    remain = F(1)
    total = F()
    for x, t in sorted(bounds, reverse=True):
        a = min(remain, t)
        total += a * x
        remain -= a
        if not remain:
            break
    return ceiling(total)


if __name__ == "__main__":
    print(
        "packing",
        [
            (r, packed_rank(r), float(binary_mass(packed_rank(r))))
            for r in range(16, 129, 16)
        ],
    )
    print("opposite integer pairs", float(opposite()))
    for v in range(4):
        print(v, [f"{float(loss(v, k)):.4g}" for k in range(1, 17)])

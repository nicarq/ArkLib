from functools import cache
from itertools import product
from math import log2

assert __debug__
q = 2**32 - 99


def vector(n):
    p = [n - abs(i) for i in range(-n + 1, n)]
    return [
        sum(a * b for i, a in enumerate(p) for j, b in enumerate(p) if j - i == d)
        for d in range(2 * n - 1)
    ]


L = vector(8)
T = vector(4)
Z = L[0] ** 10 * T[0]


@cache
def top(i, u):
    s = 0
    for x, y, z, w in product(range(-4, 4), repeat=4):
        if x - y - z + w != i:
            continue
        lo = (x < 0) - (y <= 0) - (z <= 0) + (w < 0)
        hi = (x <= 0) - (y < 0) - (z < 0) + (w <= 0)
        a = max(0, lo - u, u - hi)
        if a < len(T):
            s += T[a]
    return s


@cache
def envelope(mask, k, x):
    values = [
        top(i, (x - i) // 8)
        if k == 9
        else L[abs(i)] * envelope(mask >> 1, k + 1, (x - i) // 8)
        for i in range(-14, 15)
        if (x - i) % 8 == 0
    ]
    return sum(values) if mask & 1 else max(values)


def weight():
    assert 6**6 * 14**12 < q**2
    assert envelope(0, 0, 0) <= Z
    agg = []
    for b in range(11):
        seq = [a for a in range(1024) if a.bit_count() == b]
        zero = max(envelope(a, 0, 0) for a in seq)
        one = max(envelope(a, 0, q) for a in seq)
        agg.append((zero, one))
    for b in range(1, 11):
        m = agg[b][0]
        if b <= 5:
            m = max(m, agg[b - 1][0] + 2 * agg[b - 1][1])
        else:
            m += 2 * agg[b][1]
        assert m**1000 < Z**1000 * 2 ** (683 * b)
        print("dimension", b, "mass", m / Z, "exponent", log2(m / Z) / b)


if __name__ == "__main__":
    weight()

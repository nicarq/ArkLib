from functools import cache
from math import ceil, log2

from blocklow import CUTS, Q, cost, rho, subgroup
from dyadic import cell, mul

assert __debug__


@cache
def sequence(h, l, n, w):
    if n == 0:
        return (1,) + (0,) * 96
    if n == 1:
        return tuple(x * w**i for i, x in enumerate(cell(h, l)[::2]))
    return mul(sequence(h, l, n // 2, w), sequence(h, l, (n + 1) // 2, w))


@cache
def spectrum(n, c):
    prev = (0,) * 97
    rows = []
    for t in CUTS:
        h, l = subgroup(t)
        row = mul(sequence(h, l, n - c, 25), sequence(h, l, c, 60))
        assert all(x >= y for x, y in zip(row, prev))
        rows.append(tuple(x - y for x, y in zip(row, prev)))
        prev = row
    return tuple(zip(*rows))


def charge(early, late, j):
    a = sum(cost(k - k % 2, j) + cost(k + k % 2, j) for k in (early, late))
    return Q(1, 2 ** (a // 2)) * (Q(708, 1000) if a % 2 else 1)


def price(n, c, early, late, bits):
    weights = [charge(early, late, j) for j in [0] + [t + 1 for t in CUTS[:-1]]]
    values = [sum(q * x for q, x in zip(weights, row)) for row in spectrum(n, c)]
    h, i = min(
        (ceil(2 ** ((log2(p.numerator) - log2(p.denominator) + bits) / i - 2)), i)
        for i, p in enumerate(values)
        if i
    )
    assert values[i] * 2**bits <= (4 * h) ** i
    return h, i


def check(bits, counts=None):
    z = 0
    for a in range(8):
        blocks = [(28 + 8 * a + b) % 64 for b in range(8)]
        parts = [blocks] if a != 4 else [blocks[:4], blocks[4:]]
        early, late = counts or (7 + int(a < 4), 5 + int(1 <= a <= 4))
        assert 2 <= early <= 7 + int(a < 4)
        assert 2 <= late <= 5 + int(1 <= a <= 4)
        for part in parts:
            n = len(part) * 16
            c = sum((3 * (16 * k + i)) % 512 < 240 for k in part for i in range(16))
            h, i = price(n, c, early, late, bits)
            z += h
            if not counts and bits == 146:
                print(a, n, c, h, i)
    d = Q(4 * z, 1024 * 10**9)
    for u in range(1400, -1, -1):
        m = Q(u**2 * 21200, 512 * 10**9)
        rem = Q(485, 1000) - d - m
        if rem >= 0 and rem**2 >= 4 * d * m:
            print(bits, counts, z, ceil(d * 10**6), u)
            return d, u
    print(bits, counts, z, ceil(d * 10**6), "none")
    return d, None


if __name__ == "__main__":
    assert 240 * 60 + 272 * 25 == 21200
    assert rho**4096 < Q(1001, 1000)
    assert Q(9, 2**146) * rho**4096 + Q(60, 2**158) + Q(1, 2**40000) < Q(
        9, 1000 * 2**136
    )
    for counts in [None, (7, 5), (6, 5), (6, 4), (5, 4), (4, 4), (4, 3)]:
        check(146, counts)
    for bits in (142, 144, 148):
        check(bits)

from fractions import Fraction as Q
from functools import cache
from math import comb

assert __debug__


@cache
def moments(h, n):
    k = 192
    values = [(x - 8) ** 2 * 2 - 43 for x in range(0, 16, h)]

    def mul(a, b):
        return [
            sum(comb(j, i) * a[i] * b[j - i] for i in range(j + 1))
            for j in range(k + 1)
        ]

    sums = [sum(x**j for x in values) for j in range(k + 1)]
    assert all(t >= 0 and t % len(values) == 0 for t in sums)
    a = [t // len(values) for t in sums]
    b = [x * 2**j for j, x in enumerate(a)]
    c = mul(mul(a, b), mul(b, b))
    for _ in range((32 * n).bit_length() - 1):
        c = mul(c, c)
    return c


@cache
def concentration(m, e):
    if m == 2:
        return Q(1, 2 ** (98 if e == 1 else 129))
    s = 0
    for i in range(129) if e == 2 else [128]:
        for j in range(i + 1):
            p = sum((-1) ** k * comb(j, k) * comb(i - j, 31 - k) for k in range(32))
            s += comb(128, i) * comb(i, j) * p**m * 2 ** (128 - i)
    return Q(s, 2 ** (128 * e + 98 * m))


def cap(k, n, q2, q4):
    v = moments(4, n)[k] + q2 * moments(8, n)[k] + q4 * moments(16, n)[k]
    a, b = 4816, 15000
    while b - a > 1:
        t = (a + b) // 2
        if 2**148 * v <= (2 * n * (t - 4816)) ** k:
            b = t
        else:
            a = t
    if b < 15000:
        assert 2**148 * v <= (2 * n * (b - 4816)) ** k
    return b, k


for m, d in [
    (4, 1),
    (6, 1),
    (8, 1),
    (10, 1),
    (12, 1),
    (2, 2),
    (2, 3),
    (2, 4),
    (2, 5),
    (4, 2),
    (4, 3),
]:
    q2 = concentration(m, 1) ** d
    q4 = concentration(m, 2) ** d
    density = Q(2**32, 2**32 - 99) ** (2048 * d)
    assert density < Q(101, 100)

    for n in [128, 64]:
        best = min(cap(k, n, q2, q4) for k in range(2, 194, 2))
        assert best[0] < 14336
        print(m, d, n, best)
assert Q(101, 100) ** 2 * 9 * Q(1, 2**148) < Q(1, 2**144)

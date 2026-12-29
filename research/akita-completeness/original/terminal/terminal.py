from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

Q = 10**220
p = 2**32 - 99
density = F(2**32, p)
wrap = 1 + F(1, 4 * 64**3)


def mul(a, b):
    return (a * b + Q - 1) // Q


def powup(a, n):
    out = Q
    while n:
        if n % 2:
            out = mul(out, a)
        n //= 2
        a = mul(a, a)
    return out


@cache
def expup(x):
    assert isinstance(x, (int, F))
    x = F(x)
    assert 0 <= x <= 1
    vals = [x**k / factorial(k) for k in range(21)]
    return ceil(Q * (sum(vals) + vals[-1]))


def explow(x):
    assert isinstance(x, (int, F))
    x = F(x)
    assert x > 0
    n = 1 << ceil(x).bit_length()
    s = sum((x / n) ** k / factorial(k) for k in range(21))
    b = int(Q * s)
    while n > 1:
        b = b * b // Q
        n //= 2
    return b


def mgf(s, grid):
    return (sum(expup(s * x * x) for x in grid) + len(grid) - 1) // len(grid)


def low(s):
    return max(mgf(s, range(-32, 32, 2)), mgf(s, range(-31, 32, 2)))


def image(s):
    return mul(powup(mgf(s, range(-32, 32)), 5), mgf(s, [0, 1, 1, 2]))


def product(terms):
    out = Q
    for v in terms:
        out = mul(out, v)
    return out


def verify(n, images, opens, s, h, cap, price, threshold, loss, wrapfee=wrap**128):
    s = F(s, 10**6)
    terms = [
        ceil(Q * price),
        ceil(Q * wrapfee),
        powup(ceil(Q * density), 128 * (images + 56 + opens)),
    ]
    gamma = F(2, 4096) * (1 + 1 / h)
    fixed = F(2, 4096) * (1 + h) * cap
    for w, c in [(1, 32), (2, 96)]:
        terms += [
            powup(low(s * (w + gamma)), n * c),
            powup(image(s * w), (56 + opens) * c),
        ]
    m = product(terms)
    rhs = explow(s * (threshold - fixed) - 96 - loss)
    assert m < rhs
    print(
        "cells",
        n,
        "extra openings",
        opens,
        "price",
        price,
        "H",
        threshold,
        "guaranteed log slack",
        loss,
        "remaining",
        (1457283367 if n == 256 else 1135350370) // 31 - threshold,
    )


def layout():
    assert 128 * 560 == 512 * 128 + 8 * 6 * 128
    assert 128 * 896 == 114688
    for j in range(128):
        i = 640 + j if j % 6 != 3 else 768 + j
        assert 560 <= i < 896
        k = (i - 560) % 6
        assert k < 5
        high = i + 5 - k
        if j == 3:
            assert i == 771 and high == 775 and k == 1
        else:
            assert (j - 4) % 128 < (high - 4) % 128
        if 772 <= i <= 775:
            raise AssertionError
    assert 128 * (6 * 56) == 43008
    assert F(2**32, 2**32 - 99) == density
    assert wrap == F(4 * 64**3 + 1, 4 * 64**3)


if __name__ == "__main__":
    assert __debug__
    layout()
    for a, b, s, h, loss in [
        (0, 40, 110, 33842000, F("0.10")),
        (0, 4096, 113, 33883000, F("0.05")),
        (7, 40, 106, 36624205, F("3.05")),
    ]:
        verify(128, 56, a, s, F(1, 16), 1457283367, b, h, loss)
    assert explow(96) > Q * 2**138

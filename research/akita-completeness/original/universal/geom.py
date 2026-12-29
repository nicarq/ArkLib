from fractions import Fraction as Q
from functools import cache
from math import comb

assert __debug__

K = 192


def mul(a, b):
    return [
        sum(comb(j, i) * a[i] * b[j - i] for i in range(j + 1))
        for j in range(min(len(a), len(b)))
    ]


def square(a):
    return mul(a, a)


def digits(p):
    v = [(j - 8) ** 2 - 22 for j in range(p, 16, 4)]
    z = [sum(x**i for x in v) for i in range(K + 1)]
    assert all(x % 4 == 0 for x in z)
    return [x // 4 for x in z]


@cache
def one():
    va, vb = [square(square(digits(i))) for i in (0, 2)]
    assert all((a + b) % 2 == 0 for a, b in zip(va, vb))
    w = [(a + b) // 2 for a, b in zip(va, vb)]
    assert min(w) >= 0 and w[1] == 0
    u = [x << i for i, x in enumerate(w)]
    c = mul(mul(u, w), square(u))
    return square(square(square(c)))


@cache
def law(n, k):
    if n == 1:
        return one()[::k]
    return square(law(n // 2, k))


def price(n, k, bits=310):
    def cap(i, y):
        a, b = 0, 9409
        while b - a > 1:
            h = (a + b) // 2
            if (y << bits) * (9408 ** (k * i)) <= (n * h ** (2 * k)) ** i:
                b = h
            else:
                a = h
        return b, i

    return min(cap(i, y) for i, y in enumerate(law(n, k)) if i > 0 and i % 2 == 0)


if __name__ == "__main__":
    for n in (128, 64, 32, 16, 8):
        print(n, [price(n, k) for k in (1, 2, 4)], flush=True)
    for n in (128, 64, 32, 16, 8):
        for k in (1, 2, 4):
            u, i = price(n, k)
            assert (law(n, k)[i] << 310) * (9408 ** (k * i)) <= (n * u ** (2 * k)) ** i
            assert Q(9408, u) ** (2 * k) < 2**32
    q = 4294967197
    assert Q(1 << 32, q) ** 4096 < Q(1001, 1000)
    for r in range(1, 25):
        assert (8 ** (2048 * (r + 3))) << 40959 < q ** (1024 * (r + 1))
    assert Q(101, 100) * (8 * Q(1, 2**143) + 9 * (Q(1, 2**151) + Q(1, 2**1000))) < Q(
        1, 2**139
    )
    assert Q(1, 2**152) + Q(1001, 1000) * Q(1, 2**155) * Q(4096, 4095) ** 96 < Q(
        1, 2**151
    )

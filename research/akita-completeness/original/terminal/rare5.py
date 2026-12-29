from math import comb

import bias
from tail3 import Q, bigexp, q

from terminal import F, density

assert __debug__


def rankcost():
    base = F(1, 32**4)
    pre = 2 * base**12
    root = F(64 * 2 * 12, q * (q - 2))
    H = F(3 * 63, 32**2)
    assert all(128 > 4 * i for i in range(1, 32))
    loss = (
        67
        * (
            2 * comb(16, 6) * base**16
            + 8 * base**32
            + 64 * (pre + F(2, q - 1) * 50 * H**48)
            + F(12 * 64 * 2, q) * base**30
        )
        + root
        + F(4 * comb(7, 2), q**2)
    )
    print("rank cost relative", float(loss * bigexp(96) / Q))
    return loss


def tailfn(n):
    m = 24
    if n == 128:
        terms = [x / F(2) ** k for k, x in enumerate(bias.moments(64, 1, m))]
        total = 224
    else:
        terms = bias.power(
            [
                F(sum((2 * x * x - 683) ** k for x in range(-32, 32)), 64 * 2**k)
                for k in range(m + 1)
            ],
            5 * n,
        )
        total = n
    r = [
        (density**n * terms[k] + F(8 * (total * 38000) ** k, q)) / total**k
        for k in range(0, m + 1, 2)
    ]

    def prob(x):
        z = F(x, 896) - F(3423, 2)
        return min([1] + [r[j] / z ** (2 * j) for j in range(1, len(r))])

    return prob


def rare():
    rank = rankcost()
    a, b, c = map(tailfn, [4, 8, 128])

    def regular(x):
        return F(1, q) * (a(x) + (128 + 1 + 11) * b(x) + comb(16, 6) * 48 * c(x))

    def fallback(x):
        return b(x) / q

    return rank, regular, fallback

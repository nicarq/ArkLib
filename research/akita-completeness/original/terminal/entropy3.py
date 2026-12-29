from functools import cache
from math import comb, isqrt, log

from e4 import bigexp
from tail3 import q

from terminal import F, Q

assert __debug__


def sqrtup(x):
    return F(isqrt(x * 2**3200 // 1) + 1, 2**1600)


@cache
def rec(x, k):
    if len(x) == 1:
        return F(1, 2 ** (11 * k)) if x[0] else F(1)
    a, b = x[: len(x) // 2], x[len(x) // 2 :]
    if not any(a):
        return rec(b, k)
    if not any(b):
        return rec(a, k)
    y = sqrtup(rec(a, 2 * k) * rec(b, 2 * k))
    if k >= 2:
        y += F(comb(k, 2), 2**127) * sqrtup(rec(a, k - 1) * rec(b, k - 1))
    return y


def endpoint():
    assert F(q, (q - 1) ** 2) < F(1, 2**127)
    full = rec((1,) * 32, 1)
    one = max(rec(tuple(int(j % 3 == i) for j in range(32)), 1) for i in [0, 1, 2])
    cost = F(q - 1, q - 2) ** 6
    bad = 2 * 64 * F(4096, q - 2)
    double = (22 * F(4096, q - 2)) ** 2
    print(
        "full",
        -log(float(full)) / log(2),
        "one",
        -log(float(one)) / log(2),
        "total",
        -log(float(cost * (full + bad * one) + double)) / log(2),
    )
    assert cost * (full + bad * one) + double <= F(1, 2**210)


def boolean():
    assert all(
        sum(j % 3 == r % 3 and ((j >> i) & 1) == v for j in range(510)) >= 80
        for r in range(6)
        for i in range(9)
        for v in range(2)
    )
    price = F(2 * 4096 * 6 * comb(768, 12), 8 ** (80 - 12))
    for t in range(1, 13):
        price *= F(8**t, 8**t - 1)
    print(
        "rank",
        -log(float(price)) / log(2),
        "boolean",
        -log(float(18 * (price + F(1, 2**52)) / q)),
    )
    assert price < F(1, 2**100)
    assert 18 * (price + F(1, 2**52)) * bigexp(115) < Q * q


if __name__ == "__main__":
    endpoint()
    boolean()

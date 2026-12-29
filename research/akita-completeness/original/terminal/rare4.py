from collections import Counter
from functools import cache
from math import comb, factorial, isqrt

from e4 import P, bigexp

from terminal import F, Q, explow

assert __debug__


def down(x):
    return explow(x) if x > 0 else Q


def pos(x):
    return bigexp(x) if x >= 0 else -(-Q * Q // down(-x))


def to(x):
    return -(-x.numerator // x.denominator)


@cache
def cos256(j):
    j %= 512
    if j == 0:
        return P, P
    if j == 128:
        return 0, 0
    if j > 256:
        return cos256(512 - j)
    if j > 128:
        l, h = cos256(256 - j)
        return -h, -l
    l, h = cos256(2 * j)
    return isqrt(P * (P + l) // 2), isqrt(P * (P + h) // 2) + 1


S = 10**24


def ef(x):
    k = 16
    assert 0 <= x <= k
    y = to(S * x / k)
    z = f = S
    for i in range(1, 21):
        z = -(-z * y // (i * S))
        f += z
    f += z
    for _ in range(4):
        f = -(-f * f // S)
    return f


def angular(v):
    h = F(1, 2)
    t = F(isqrt(to(2 * v * P * P)) + 1, P)
    assert t * 31 < 14
    nums = [max(abs(j) for j in cos256(2 * i + 1)) for i in range(128)]

    def partition(k):
        b = [S] + [0] * 31
        for n, num in enumerate(nums):
            a = ef(k * h * t * num / P)
            for i in range(min(31, n + 1), 0, -1):
                b[i] += -(-b[i - 1] * a // S)
        return F(b[-1], S * (1 << 98))

    z = F(0)
    tail_endpoint = 44
    for k in range(tail_endpoint + 1):
        z += (
            partition(k)
            * F(pos(-k * k * h * h / 2), Q)
            * h
            * (2 if k == tail_endpoint else 1)
        )
    z = F(1, 2) + z * F(bigexp(h * h / 8), Q) * F(399, 1000)
    den = sum(
        F(2, 128) * F(Q, bigexp(v * 961 * F(cos256(128 - 2 * k)[1], P) ** 2))
        for k in range(1, 65)
    )
    return z / den


def dcost(X, v, a):
    return 128 * a**5 * F(pos(-v * X / 4), Q)


def moment_proof():
    for k in [1, 2]:
        counts = Counter()
        for i in range(16):
            singles = 31 - 2 * i
            weight = comb(64, i) * comb(64 - i, singles) * 2**singles
            for j in range(k * singles + 1):
                counts[abs(2 * j - k * singles)] += (
                    weight * comb(k * singles, j) * 2 ** (k * (31 - singles))
                )
        assert sum(counts.values()) == comb(128, 31) * 2 ** (k * 31)
        for n in range(1, 43):
            assert (
                sum(c * a ** (2 * n) for a, c in counts.items()) * factorial(n) * 2**n
                <= factorial(2 * n) * sum(counts.values()) * (24 * k) ** n
            )
        assert 31**2 < (2 * 42 + 1) * F(24, k)

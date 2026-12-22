from math import comb, log2, ceil, floor
from fractions import Fraction as Q
from functools import cache

D = 2**196
N = 128


@cache
def shell(n):
    return min(1, Q(sum(comb(n, i) * comb(N - n, 31 - i) ** 2 for i in range(32)), D))


@cache
def submass(count):
    total = 0
    for u, v in sorted(
        [
            (comb(2 * i, i) * comb(N - 2 * i, 31 - i), comb(127, 2 * i))
            for i in range(32)
        ],
        reverse=True,
    ):
        m = min(v, count)
        total += m * u
        count -= m
    return min(1, Q(total, D))


@cache
def union(d, l):
    m = 126 - l
    size = sum(
        (2 ** (r + 1) - 1) * (2 ** (m - r + 1) - 1) * (2 ** (l - r + 1) - 1)
        for r in range(d, min(m, l) + 1)
    )
    return submass(size)


@cache
def prob(l):
    if l == 127:
        return Q(1)
    m = 126 - l
    base = (
        Q(1, 2**98)
        + shell(l + 1) * Q(1, 2 ** max(0, l - 87))
        + shell(m + 1) * Q(1, 2 ** max(0, m - 86))
    )
    z = Q(1, 2**39)
    for r in range(1, min(39, l, m) + 1):
        z += Q(union(r, l), 2 ** (40 - r))
    return min(1, base + z)


@cache
def scalar(l, d):
    from math import isqrt

    p = prob(l)
    rho = Q(isqrt(ceil(p * 10**18) - 1) + 1, 10**9)
    B = 16 ** (d + 1)
    if d == 0:
        return min(64, Q(43, 2) + Q(85, 2) * (17 * rho + Q(99, 2**32 - 99)))
    f = Q(307, 12)
    for k in range(1, 101):
        weight = Q(256 + 32 * (k % 2), 1) / (Q(31415, 10000) ** 2 * k * k)
        density = 1 + 16 * min(1, Q(99 * 22 * k, 7 * B))
        f += weight * min(1, rho * density + Q(99, 2**32 - 99))
    f += Q(288, 9 * 100)
    return min(64, f)


def packet(i, d):
    return ceil(28 * sum(scalar(l, d) for l in range(8 * i, 8 * i + 8)))


def check():
    from math import factorial

    assert sum(Q(222**k, 10**k * factorial(k)) for k in range(90)) > 2**32
    assert Q(1) + Q(2 * 232, 10) / Q(31415, 10000) < 16
    assert (
        sum(
            comb(2 * i, i) * comb(N - 2 * i, 31 - i) * comb(N, 2 * i) for i in range(32)
        )
        == comb(N, 31) ** 2
    )
    print(
        "A1 full energy under one-row column criterion",
        sum(packet(i, d) for i in range(16) for d in range(8)),
    )


if __name__ == "__main__":
    check()
    for l in range(64):
        p = prob(l)
        if not l % 4:
            print(
                l, float(p), log2(p), [round(float(scalar(l, d)), 2) for d in range(8)]
            )
    print("cell budgets")
    print(
        [
            [
                ceil(28 * sum(scalar(l, d) for l in range(8 * i, 8 * i + 8)))
                for d in range(8)
            ]
            for i in range(16)
        ]
    )

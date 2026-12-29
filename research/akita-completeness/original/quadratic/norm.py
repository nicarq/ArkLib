from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, isqrt
from pathlib import Path

D = 128
R = 8
S = 2**128
A = 433
B = 10**9
cap = 776026197


@cache
def cos(j):
    if j < 0 or j >= 256:
        return cos(j % 256)
    if j == 0:
        return S, S
    if j == 64:
        return 0, 0
    if j > 128:
        return cos(256 - j)
    if j > 64:
        a, b = cos(128 - j)
        return -b, -a
    a, b = cos(2 * j)
    return isqrt((S + a) * S // 2), 1 + isqrt((S + b) * S // 2)


def mul(x, y):
    d = len(x)
    assert d == len(y)
    z = [0] * (2 * d)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i + j] += u * v
    return [z[k] - z[k + d] for k in range(d)]


def adj(x):
    return x[:1] + [-v for v in reversed(x[1:])]


def norm(x):
    while len(x) > 1:
        a, b = x[::2], x[1::2]
        aa, bb = mul(a, a), mul(b, b)
        bb = [-bb[-1]] + bb[:-1]
        x = [u - v for u, v in zip(aa, bb, strict=True)]
    return x[0]


def minordet(m):
    dp = {0: [1] + [0] * (D - 1)}
    for bits in range(1, 1 << R):
        i = bits.bit_count() - 1
        row = [0] * D
        for j in range(R):
            if bits >> j & 1:
                c = mul(dp[bits ^ (1 << j)], m[i][j])
                sign = (-1) ** ((bits >> (j + 1)).bit_count())
                row = [u + sign * v for u, v in zip(row, c, strict=True)]
        dp[bits] = row
        if bits == (1 << (i + 1)) - 1:
            assert row == adj(row)
            lo = min(
                sum(v * cos(k * t)[int(v < 0)] for t, v in enumerate(row))
                for k in range(1, D, 2)
            )
            assert lo > 0
            print(
                "minor",
                i + 1,
                "minimum scaled by 10^8 >",
                (lo * 10**8 - 1) // (S * B ** (i + 1)),
            )
    return dp[(1 << R) - 1]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = iter(
        [
            list(map(int, line.split()))
            for line in Path("corr.txt").read_text().splitlines()
        ]
    )
    m = [[None] * R for _ in range(R)]
    energies = []
    for i in range(R):
        for j in range(i + 1):
            r = next(rows)
            assert len(r) == D
            p = [v * A for v in r]
            if i == j:
                assert r == adj(r)
                energies.append(r[0])
                p[0] = B
            m[i][j], m[j][i] = p, adj(p)
    assert not list(rows)
    gap = 31 * sum(energies) - cap
    assert gap == 192064371
    print("energies", energies, "gap", gap)
    t = minordet(m)
    n = norm(t)
    root = isqrt(n)
    assert root**2 == n
    bound = F(root, B ** (R * D // 2))
    print("exact conjugate-half determinant floor at 10^50", int(bound * 10**50))
    assert bound**31 * 5275**128 > 1
    l, r = 0, 5275 * 10**9
    while r - l > 1:
        k = (l + r) // 2
        if F(k, 10**9) ** 128 * bound**31 > 1:
            r = k
        else:
            l = k
    print("determinant cost upper in billionths", r)
    e = F(A * gap, 2 * B)
    z = sum(e**j / factorial(j) for j in range(120))
    for alpha in [F(13, 20), F(12, 25)]:
        u = F(r, 10**9) / (z * alpha**8)
        p = 5275 / (z * alpha**8)
        print(
            "shell",
            alpha,
            "attempt bound at 10^19 exact-cost and 5275",
            ceil(u * 10**19),
            ceil(p * 10**19),
            "any pass at 10^15",
            ceil(p * 4096 * 10**15),
        )
        if alpha == F(13, 20):
            assert p < F(145, 10**15)


if __name__ == "__main__":
    main()

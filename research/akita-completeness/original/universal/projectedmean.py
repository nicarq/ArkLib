from fractions import Fraction as F
from functools import cache
from math import ceil

from rawlinear import B, P, cos_range, m2, op, polynomial_log, root, sin_range, up

assert __debug__
size = 10**18
sigma = F(".45")


def packing():
    entries = [[] for _ in range(128)]
    for i in range(128):
        k = i // 16 % 4
        j = 4 * (i % 16)
        entries[j + k + 64 * (i // 64)].append((i, 1))
        if k:
            entries[j + 4 - k + 64 * (1 - i // 64)].append((i, 1 - 2 * (i // 64)))
    assert all(len(v) == 1 + int(i % 4 != 0) for i, v in enumerate(entries))
    return entries


def diagonal(matrix):
    weights = [1798, 3338, 2596, 1448] * 32
    assert sum(weights) == 293760
    rows = list(zip(*matrix, strict=True))
    M = [
        [
            (weights[i] * 1000 - 1) * (i == j) * (size**2 // 10**9)
            - sum(x * y for x, y in zip(a, b, strict=True))
            for j, b in enumerate(rows)
        ]
        for i, a in enumerate(rows)
    ]
    for k in range(128):
        p = M[k][k]
        assert p > 0
        for i in range(k + 1, 128):
            for j in range(k + 1, i + 1):
                value = M[i][j] - M[i][k] * M[j][k] // p
                M[i][j] = M[j][i] = value - 128 * (i == j)


def grams():
    for i in range(1024):
        lo, hi = cos_range(i)
        assert -P <= lo <= hi <= P and hi - lo <= 10**4
    A = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    A /= 10**6 * (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2)
    m = [1] * 16 + [2] * 48 + [1] * 16
    p = packing()
    g0 = [
        -A * sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m)) / (2 * P)
        for i in range(128)
    ]
    g = [ceil(size * sum(s * g0[j] for j, s in ev)) for ev in p]
    assert A * sum(m) * 10**4 * size <= P
    assert max(map(abs, g)) < size // 1000
    LP = [
        [
            4
            * sum(
                z * (g[i + j] if i + j < 128 else -g[i + j - 128]) for i, z in entries
            )
            for entries in p
        ]
        for j in range(128)
    ]
    diagonal(LP)
    for j in range(3, 128, 2):
        x, y = (
            sum(z * f(4 * i * j)[0] for i, z in enumerate(g))
            for f in [cos_range, sin_range]
        )
        assert 16 * F(x * x + y * y, (size * P) ** 2) + F(1, 10**8) <= F(".000087")

    def support(k):
        return sum(
            abs(sum(x * cos_range(4 * i - k)[0] for i, x in entries)) + 2 * 10**4
            for entries in p
        )

    z = F(max(support(i) for i in range(512)), cos_range(1)[0]) ** 2 / 64
    assert z < 200 and z * op + (224 - z) * F(".000087") < F(".291")
    for r in range(1, 128, 2):
        if r % 32 not in (1, 31):
            assert 16 * op * P**2 / min(map(abs, sin_range(16 * r))) ** 2 < F(".987")
            continue

        def columns(trig, r=r):
            weights = [
                sum(trig(4 * r * (8 * k + i))[0] for k in range(16)) for i in range(8)
            ]
            return [
                [sum(row[16 * i + b] * x for i, x in enumerate(weights)) for row in LP]
                for b in range(16)
            ]

        groups = list(zip(columns(cos_range), columns(sin_range), strict=True))
        total = 0
        for u, v in groups:
            for x, y in groups:
                c = sum(a * b + h * k for a, h, b, k in zip(u, v, x, y, strict=True))
                s = sum(a * k - h * b for a, h, b, k in zip(u, v, x, y, strict=True))
                total += c * c + s * s
        target = F("2.092") if r == 1 else F(".987")
        assert F(total, (size * P) ** 4) < (target - F(1, 10**7)) ** 2
    assert F(2 * 4 * 256 * size * 10**4, P) + 16 * 128 < 3000
    assert F(3000 * 2 * 64, size) < F(1, 10**11)


def constants():
    mean = rem = amount = F(0)
    for j in range(12):
        c = [i for i in range(j * 64, j * 64 + 64) if i // 3 not in range(129, 141)]
        div = sigma if j == 6 else F(1)
        low, m, h = [sum(i % 3 == k for i in c) for k in range(3)]
        mean += m2 * ((low + m - F(17 * h, 256)) / 64) ** 2 / div
        rem += (
            F(".291")
            * ((F(".827") * (m + F(h, 16)) + F(".0001") * (low + F(h, 256))) / 64) ** 2
            / div
        )
        amount += (h + 12 * int(j == 6)) ** 2 / div
        n = F(len({i // 3 for i in c})) + int(j == 6) * F(12, 103)
        assert n / div < 23
    assert mean < F(".345") and rem < F(".286")
    z = F(2 * P**2, 128**2 * sin_range(2)[0] ** 2)
    H = F(".987") + (F("2.092") - F(".987")) * z
    assert F(".2625") * 2048 * 1067 * amount * H / (1024 * 256) ** 2 < F(".095")
    assert F(".291") * F(12 * 4 * 31, 64 * 256) ** 2 < F(".05") ** 2
    assert F(62 * 103 * 23 * 16 * 128, 16 * 64**2) * B < F(".0081")
    assert F(62 * 103 * 23 * 12 * 16 * 224, 16 * 64**2) * B < F(".17")
    assert F(44 * 31 * 83, 4 * 256**2) < 1


@cache
def included(t, n):
    K = t / (1 - 2 * t * F(".0081"))
    T = F(".095") * F(16 * n + 27, 1067)
    assert K > 0 and K * 2 * T < 1
    return up(
        K * F(".17")
        + K
        * (F(".286") + F(".345") + T + 2 * root(F(".286") * (F(".345") + T)))
        / (1 - 2 * T * K)
    )


@cache
def price(t, n):
    assert t > 0 and 0 <= n <= 65
    opts = []
    for j in range(5, 61, 2):
        f = F(j, 100)
        tt = t / (1 - f)
        if tt * (F(".0162") + F(".19") * F(16 * n + 27, 1067)) >= 1:
            continue
        y = t / (f * (1 - sigma))
        for k in range(67, 99, 2):
            h = F(k, 100)
            z = F(ceil(4 * y / h), 4)
            if z > 25:
                continue
            opts.append(
                (1 - f) * included(tt, n)
                + f * (polynomial_log(z) + y * F(".05") ** 2 / (1 - h))
            )
    assert opts
    return up(min(opts))


if __name__ == "__main__":
    grams()
    constants()
    for t, cap in [
        (F(1), F("2.50")),
        (F("1.5"), F("4.41")),
        (F(2), F("7.37")),
        (F("2.5"), F("13.22")),
        (F(3), F("27.19")),
    ]:
        z = price(t, 65)
        assert z < cap
        print(float(t), float(z))

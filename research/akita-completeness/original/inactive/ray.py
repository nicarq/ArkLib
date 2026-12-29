from fractions import Fraction as F
from math import comb, factorial

assert __debug__
q = 2**32 - 99
rho = F(2**32, q)
assert comb(126, 31) < 2**98 <= comb(127, 31)
from collections import defaultdict
from functools import cache

N = 127


def conv(x, y):
    return [
        sum(comb(k, j) * x[j] * y[k - j] for j in range(k + 1)) for k in range(len(x))
    ]


@cache
def stash(n, m):
    return list(walks(n, m))


def walks(n, m):
    z = {(0, 0): 1}
    for t in range(1, 33):
        a = defaultdict(int)
        for (u, v), p in z.items():
            a[u, v] += p * (2 * N - 2 * (n + m))
            for i, j in ((0, 1), (0, -1), (1, 0), (-1, 0)):
                a[(u + i) % 16, (v + j) % 16] += p * (n if i else m)
        z = a
        if t >= 30:
            yield z


def letters(t):
    if t == 0:
        return [(i, 2**29) for i in range(-4, 4)]
    b = 4 * (8**10 - 1) // 7
    return [
        (i, max(0, min(2**31, (i + 1) * 8**10 - b) - max(-(2**31), i * 8**10 - b)))
        for i in range(-2, 3)
    ]


@cache
def score(u, v, shift, a, b):
    z = [0] * 9
    for i, k in letters(a):
        for j, l in letters(b):
            x = ((u * i + v * j + shift + 8) % 16 - 8) ** 2
            for h in range(9):
                z[h] += x**h * k * l
    s = conv(z, z)
    s = conv(s, s)
    t = [x * 2**j for j, x in enumerate(s)]
    return conv(conv(t, t), conv(t, s))


@cache
def compute(n, m, a, b):
    z = [0] * 9
    for j, p in enumerate(stash(n, m), 30):
        for (u, v), w in p.items():
            g = score(u, v, 8 if j % 2 == 0 else 0, a, b)
            for i in range(9):
                z[i] += w * g[i] * (2 * N) ** (32 - j) * (1 if j % 2 == 0 else 2)
    return [
        (F(x, 4 * 2**1024 * (2 * N) ** 32 * 28**i) * rho**32 + F(64**i, 10**5))
        * 224 ** (2 * i)
        * factorial(i)
        * F(comb(N, 31), 2**98)
        for i, x in enumerate(z)
    ]


def sparse(n, k):
    z = [1] + [0] * k
    one = [sum(i ** (2 * j) * p for i, p in letters(1)) for j in range(k + 1)]
    for w in [1, 2, 2, 2] * 4:
        z = conv(z, [v * w**i for i, v in enumerate(one)])
    s = sum(
        comb(2 * n, j)
        * comb(N - 2 * n, 31 - j)
        * F(sum(comb(j, r) * (2 * r - j) ** (2 * k) for r in range(j + 1)), 2**j)
        for j in range(32)
    )
    return F(224 ** (2 * k) * factorial(k) * z[k], 28**k * q**16) * s / 2**98


def replay():
    from cellcaps import UPPER

    check = {"head": "a129", "mixed": "a139", "tail": "a140"}
    for name, lo, hi, types in [
        ("head", 9, 40, [0]),
        ("body", 21, 63, [0]),
        ("body41", 41, 63, [0]),
        ("mixed", 21, 63, [0, 1]),
        ("tail", 1, 24, [1]),
    ]:
        values = []
        for n in range(lo, hi + 1):
            row = []
            for k in range(4, 9):
                v = max(
                    compute(n, n - j, a, b)[k]
                    for j in [0, 1]
                    for a in types
                    for b in types
                )
                if name == "tail":
                    v = min(v, sparse(n, k))
                row.append(v)
            values.append(row)
        summary = []
        for k, col in enumerate(zip(*values), 4):
            v = max(col)
            u = int(float(v) ** (1 / k) / 1000) + 1
            assert (1000 * (u - 1)) ** k < v <= (1000 * u) ** k
            summary.append(u)
        if name in check:
            assert all(
                x <= y for x, y in zip(summary[::2], UPPER[check[name]], strict=True)
            )
        print(name, summary)


if __name__ == "__main__":
    replay()

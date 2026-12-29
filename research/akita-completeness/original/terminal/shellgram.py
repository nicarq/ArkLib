from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial

assert __debug__
d = 128
weight = 31
total = comb(d, weight)
roots = range(1, 128, 2)
variables = tuple(
    h
    for h in product(range(-4, 5), range(-1, 2), range(-4, 5), range(-1, 2))
    if sum(h) % 2 == 0 and h > (0, 0, 0, 0)
)
zero = (0, 0, 0, 0)


@cache
def even_partitions(m, j):
    if j == 0:
        return int(m == 0)
    return sum(
        comb(m - 1, b - 1) * even_partitions(m - b, j - 1) for b in range(2, m + 1, 2)
    )


def cumulant(m):
    return tuple(
        d * (-1) ** (j + 1) * factorial(j - 1) * even_partitions(m, j)
        for j in range(1, m // 2 + 1)
    )


@cache
def blocks(n):
    i = next(i for i, k in enumerate(n) if k)
    groups = {}
    for b in product(*(range(int(k == i), v + 1) for k, v in enumerate(n))):
        if sum(b) % 2:
            continue
        h = tuple(x - y for x, y in zip(b[::2], b[1::2], strict=True))
        match = max(h, tuple(-z for z in h))
        rest = tuple(x - y for x, y in zip(n, b, strict=True))
        count = 1
        for k, (x, y) in enumerate(zip(n, b, strict=True)):
            fixed = int(k == i)
            count *= comb(x - fixed, y - fixed)
        groups.setdefault(match, []).append(
            (rest, tuple(count * x for x in cumulant(sum(b))))
        )
    return groups


@cache
def relevant(n):
    def fits(h):
        return any(
            all(-x <= y <= z for x, y, z in zip(u, h, v, strict=True))
            for u, v in [(n[1::2], n[::2]), (n[::2], n[1::2])]
        )

    return {k for k, h in enumerate(variables) if fits(h)}


@cache
def parts(n, resonant):
    if not any(n):
        return (1,)
    out = [0] * (sum(n) // 2 + 1)
    groups = blocks(n)
    for h in (zero, *(variables[k] for k in resonant)):
        for rest, coeffs in groups.get(h, ()):
            keep = tuple(i for i in resonant if i in relevant(rest))
            sub = parts(rest, keep)
            for j, x in enumerate(coeffs, 1):
                for k, y in enumerate(sub):
                    out[j + k] += x * y
    return tuple(out)


@cache
def insert(poly):
    return sum(x * comb(d - i, weight - i) for i, x in enumerate(poly))


def count(n, resonant):
    assert all(
        max(a, b) <= k for a, b, k in zip(n[::2], n[1::2], (4, 1, 4, 1), strict=True)
    )
    return insert(parts(n, tuple(i for i in resonant if i in relevant(n))))


def harmonic(n, g):
    resonant = tuple(
        i
        for i, (a, b, c, h) in enumerate(variables)
        if (a + 3 * b + g * (c + 3 * h)) % 256 == 0
    )
    return F(count(n, resonant), total * weight ** (sum(n) // 2))


def harmonics():
    m = [harmonic((3 + i, i, 0, 1, 0, 0, 0, 0), 1) for i in range(2)]

    def cov(i, j):
        return (
            sum(harmonic((3 + i, i, 0, 1, 3 + j, j, 0, 1), g) for g in range(1, 256, 2))
            / 128
            - m[i] * m[j]
        )

    return m, [[cov(i, j) for j in range(2)] for i in range(2)]


@cache
def terms(resonant):
    return tuple(
        count((x, x, 1, 1, y, y, 1, 1), resonant) * weight ** (6 - x - y)
        for x in range(1, 4)
        for y in range(1, 4)
    )


def gram():
    table = [[] for _ in roots]
    for v, row in zip(roots, table, strict=True):
        kernel = [
            (i, (a + b * v) % 256, c, h)
            for i, (a, b, c, h) in enumerate(variables)
            if abs(a) <= 3 and abs(c) <= 3
        ]
        for w in roots:
            relations = [(i, x, (c + h * w) % 256) for i, x, c, h in kernel]
            counts = [
                terms(tuple(i for i, x, y in relations if (x + g * y) % 256 == 0))
                for g in roots
            ]
            row.append(tuple(map(sum, zip(*counts, strict=True))))
    assert all(
        table[i][j][3 * p + q] == table[j][i][3 * q + p]
        for i, j, p, q in product(range(64), range(64), range(3), range(3))
    )
    den = 64 * total * weight**8
    means = [
        [F(sum(vec[3 * p] for vec in row), 64 * den) for p in range(3)] for row in table
    ]

    def cov(i, j, p, q):
        return F(table[i][j][3 * p + q], den) - means[i][p] * means[j][q]

    return means, cov


if __name__ == "__main__":
    print(harmonics(), flush=True)
    vals, cov = gram()
    print(vals[0], cov(0, 0, 0, 0), parts.cache_info())

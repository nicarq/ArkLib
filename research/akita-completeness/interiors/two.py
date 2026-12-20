from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from rank_tests import rank, rotations


def costs():
    for d, n, labels, bits, upper in [
        (4, 600, 7 * 2**58, 232, 12677),
        (4, 425, 2 * 1025**2, 166, 12677),
        (6, 850, 1025**4, 107, 3614),
    ]:
        value = F(upper, 10**6) ** n * labels
        assert value * 2 ** (bits * 2**d) < 1
        print("order", d, "words", n, "mean bits", bits)


def level(a):
    n = len(a)
    support = [i for i, v in enumerate(a) if v]
    assert support
    m = n
    while any((i - support[0]) % m for i in support):
        m //= 2
    return m


def matrix(c, d, sign, p):
    plus, minus = rotations(c, sign, p), rotations(d, -sign, p)
    add = [tuple((x + y) % p for x, y in zip(a, b)) for a, b in zip(plus, minus)]
    sub = [tuple((x - y) % p for x, y in zip(a, b)) for a, b in zip(plus, minus)]
    return [a + b for a, b in zip(add, sub)] + [b + a for a, b in zip(add, sub)]


def parts(n, m):
    return [[j for j in range(2 * n) if j // m % 2 == a] for a in (0, 1)]


def check(c, d, sign, p):
    n = len(c)
    v = matrix(c, d, sign, p)
    i, j = level(c), level(d)
    if min(i, j) == n:
        if c == d or all((x + y) % p == 0 for x, y in zip(c, d)):
            assert all(sum(z != 0 for z in col) == 1 for col in v)
            assert any(
                rank([tuple(col[r] for r in rows) for col in v[:n]], p) < n
                for rows in parts(n, n)
            )
            return "aligned"
        kind = "two monomials"
    elif i == j:
        kind = "equal levels"
    else:
        kind = "unequal levels"
    for cols, rows in product(parts(n, i if i == j else n), parts(n, min(i, j))):
        assert rank([tuple(v[k][r] for r in rows) for k in cols], p) == n
    return kind


def mono(n, j, c):
    return tuple(c if i == j else 0 for i in range(n))


def level_sample(n, p, m, rng):
    r = rng.randrange(m)
    while True:
        a = tuple(rng.randrange(p) if i % m == r else 0 for i in range(n))
        if any(a) and level(a) == m:
            return a


def splits(rng):
    totals = Counter()
    for p, z in ((5, 2), (13, 5), (29, 12)):
        assert z * z % p == p - 1 and pow(z, (p - 1) // 2, p) == p - 1
        for n in (2, 4, 8):
            levels = [m for m in (1, 2, 4, 8) if m <= n]
            for sign in (z, -z):
                for j, k, a in product(range(n), range(n), range(1, p)):
                    totals[check(mono(n, j, a), mono(n, k, 1), sign, p)] += 1
                for i, j in product(levels, repeat=2):
                    for _ in range(20):
                        c = level_sample(n, p, i, rng)
                        d = level_sample(n, p, j, rng)
                        totals[check(c, d, sign, p)] += 1
    for x, y in product(list(product(range(5), repeat=2))[1:], repeat=2):
        totals[check(x, y, 2, 5)] += 1
    assert len(totals) == 4 and min(totals.values()) >= 100
    print("interior splits", dict(totals))


def multiply(a, b, sign):
    return tuple(
        sum(x * y for x, y in zip(row, b)) % 5 for row in zip(*rotations(a, sign))
    )


def endpoint_shifts(a, m, sign):
    n = len(a)
    cols = rotations(a, sign)
    for u, v in product((0, 1), repeat=2):
        assert (
            rank(
                [
                    tuple(col[j] for j in range(n) if j // m % 2 == v)
                    for i, col in enumerate(cols)
                    if i // m % 2 == u
                ]
            )
            == n // 2
        )


def simultaneous(rng):
    totals = Counter()
    for n in (2, 4, 8, 16):
        for m in (1, 2, 4, 8):
            if m >= n:
                continue
            for sign in (2, -2):
                for _ in range(32):
                    ratio = level_sample(n, 5, m, rng)
                    for _ in range(2):
                        while True:
                            over_j = level_sample(n, 5, m, rng)
                            over_i = multiply(over_j, ratio, sign)
                            if level(over_i) == m:
                                break
                        for a in (over_i, over_j):
                            endpoint_shifts(a, m, sign)
                    totals[(n, m)] += 1
    print("joint sections", sum(totals.values()), "by degree and level", dict(totals))


def joint_ranks():
    for n in (2, 4, 8, 16):
        for r in range(n + 1):
            columns = []
            for sign in (2, -2):
                for j in range(n):
                    col = mono(n, j, 1)
                    columns.append(
                        col + mono(n, (j + r) % n, sign if j + r >= n else 1)
                    )
            assert rank(columns) == n + r
            assert rank([col[:n] for col in columns]) == n
            assert rank([col[n:] for col in columns]) == n
        print("joint endpoint ranks", n, "through", 2 * n)


if __name__ == "__main__":
    costs()
    rng = Random(61735)
    splits(rng)
    simultaneous(rng)
    joint_ranks()

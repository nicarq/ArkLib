from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, log2, prod

assert __debug__
q = 2**32 - 99
density = F(comb(127, 31), 2**98)


def moment_certificate(h):
    n = 2 * h
    fact = [1]
    for j in range(1, n * (2 * h - 1) + 1):
        fact.append(j * fact[-1] % q)
    inv = [pow(fact[k * n], -1, q) for k in range(2 * h)]
    m = [n - 1] + [
        n * fact[k * n] * sum(inv[j] * inv[k - j] for j in range(k + 1)) % q
        for k in range(1, 2 * h - 1)
    ]
    H = [[m[i + j] for j in range(h)] for i in range(h)]
    for i in range(h):
        p = next(j for j in range(i, h) if H[j][i])
        H[i], H[p] = H[p], H[i]
        for j in range(i + 1, h):
            v = H[j][i] * pow(H[i][i], -1, q) % q
            H[j][i:] = [
                (x - v * y) % q for x, y in zip(H[j][i:], H[i][i:], strict=True)
            ]


def walk(h):
    moment_certificate(h)
    n = 2 * h
    p = F((126 + h) // h, 254)
    s = 1 + 105 * p + 455 * 2 * p**2
    return density * (s / 2**15 + (3 * n**2 - 3 * n) * p**4)


def six(h):
    n = 2 * h
    r = {
        8: [1] + [0] * 7,
        9: [1, 0, 0, -1, 0, 0],
        10: [1, 0, -1, 0, 1, 0, -1, 0],
        11: [1, -1] * 5,
        12: [1, 0, 0, 0, -1, 0, 0, 0],
        13: [1, -1] * 6,
        14: [1, 0, -1, 0] * 3,
    }[h]
    assert 6 ** len(r) < q
    v = (1,) + (0,) * (len(r) - 1)
    roots = []
    for j in range(n):
        roots.append(v)
        v = tuple(x - v[-1] * y for x, y in zip((0,) + v[:-1], r, strict=True))
    assert v == roots[0] and len(set(roots)) == n
    assert all(roots[i + h] == tuple(-x for x in roots[i]) for i in range(h))
    m = [1]
    for j in range(1, 4):
        counts = Counter(tuple(map(sum, zip(*t))) for t in product(roots, repeat=j))
        m.append(sum(x * x for x in counts.values()))
    p = F((126 + h) // h, 254)
    b = [1, 0, p, 2 * p**2, m[2] * p**4, m[2] * p**4, m[3] * p**6]
    return density * sum(comb(15, j) * b[min(j, 6)] for j in range(16)) / 2**15


def counts_by_size(h, indices):
    total = [0] * 32
    for a in range(-31, 32):
        counts = [1] + [0] * 31
        for j in indices:
            n = (126 - j) // h + 1
            counts = [
                sum(
                    counts[m - k] * comb(n, k) * comb(k, (k + a) // 2)
                    for k in range(abs(a), min(n, m) + 1, 2)
                )
                for m in range(32)
            ]
        total = [x + y for x, y in zip(total, counts, strict=True)]
    return total


def classes(h):
    if h == 6:
        a, b = (counts_by_size(6, range(i, 6, 2)) for i in (0, 1))
        return F(sum(x * y for x, y in zip(a, b[::-1], strict=True)), 2**129)
    return F(counts_by_size(h, range(h))[31], 2**129)


def check():
    assert comb(126, 31) < 2**98 < comb(127, 31)
    assert 31**6 < q
    powers = {h: classes(h) for h in (3, 5, 6, 7)}
    powers.update({h: six(h) for h in range(8, 15)})
    powers.update({h: walk(h) for h in range(15, 127)})
    p = density * (F(1, 254) + F(1, 2**15))
    weak = {h: v for h, v in powers.items() if v > p}
    print("Weak orders", [(h, float(x)) for h, x in weak.items()])

    def batch(k):
        return 126 * p ** (k - 1) + sum(2 * h * x**k for h, x in weak.items())

    def pair(skip, n):
        m = 43 - skip
        b = [batch(m // n + (i < m % n)) for i in range(n)]
        return comb(43, skip) * sum(prod(b) / x for x in b)

    for skip, n, bits in [(0, 7, 190), (2, 6, 177), (4, 5, 161)]:
        loss = pair(skip, n)
        print(skip, n, -log2(loss))
        assert loss * 2**bits < 1
    x = 1 - F(comb(126, 31), 2**98)
    assert 43 * x * (1 - x) ** 42 > F(1, 64)


if __name__ == "__main__":
    check()

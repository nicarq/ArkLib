from math import isqrt, log2

from spectrum import GRID, F, M, P, averages, cos_range, entries, prices

assert __debug__


def coefficient(s, p):
    D = [0] * 7
    N = [0] * 7
    for i, a in enumerate(s):
        for j, b in enumerate(p):
            D[i + j] += a * b
            N[i + j] += (32 * i + 48 * j) * a * b
    c = [s[0] ** 32 * p[0] ** 48]
    for h in range(1, 63):
        x = sum((N[k] - (h - k) * D[k]) * c[h - k] for k in range(1, min(h, 6) + 1))
        y, r = divmod(x, h * D[0])
        assert not r and y >= 0
        c.append(y)
    return c[-1]


bits = 190
den = (1 << 196) * GRID**80


def term(q, j):
    c = coefficient(*averages(entries(q, j)))
    w = 25 * ((1 - q) ** 2 + 2 * q * (1 - F(cos_range(j)[1], P)))
    assert 0 < c < den and w > 0
    return [
        isqrt(((c**n * w.denominator) << (2 * bits)) // (den**n * w.numerator)) + 1
        for n in range(3, 6)
    ]


def total(q):
    y = [0, 0, 0]
    for j in range(40, M // 2 + 1):
        for i, u in enumerate(term(q, j)):
            y[i] += (1 + (j < M // 2)) * u
    return y


if __name__ == "__main__":
    assert M == 1024 and len(prices()) == 67
    A = [total(q) for q in prices()]
    for d, T in zip([0, 15, 30], zip(*A)):
        z = 512 * sum(y * y for y in T)
        print("omissions", d, "bits", 2 * bits + 20 - 40 - log2(z))
        assert z << (40 + 148 + 4 * d) < (M << bits) ** 2

from functools import cache
from math import comb, isqrt, log2

from certificate import PROB, exp_up, root_up, up
from spectrum import PAIR, SINGLE, product
from spectrum3 import (
    GRID,
    F,
    M,
    P,
    averages,
    coefficient,
    cos_range,
    den,
    entries,
    prices,
)

assert __debug__


@cache
def damping(q):
    a = 4 * PROB * ((q**16 + q ** (-16)) / 2 - 1) / 256
    return [up(exp_up(-a * x * x) * GRID, P) for x in range(17)]


def poly(q, z):
    D = damping(q)
    assert max(D) <= GRID and min(D) > 0
    U = [(x, y, comb(2, x) * comb(2, y)) for x in range(3) for y in range(3)]
    C = {}
    for x, y, _ in U:
        arr = []
        for i, r in enumerate(z):
            a, b = r[1]
            assert a % GRID == b % GRID == 0
            w = (D[i] * GRID ** (4 - x - y), 0)
            for _ in range(x):
                w = product(w, (a // GRID, b // GRID))
            for _ in range(y):
                w = product(w, (a // GRID, -b // GRID))
            arr.append(w)
        C[x, y] = arr
    S = [0] * 5
    V = [0] * 9
    for x, y, m in U:
        a = b = 0
        for i, k in SINGLE.items():
            t, u = C[x, y][i]
            a += t * k
            b += u * k
        S[x + y] += m * (up(root_up(a * a + b * b), 16 * GRID**4) + 128)
        for h, l, w in U:
            a = b = 0
            for (i, j), k in PAIR.items():
                t, u = product(C[x, y][i], C[h, l][j])
                a += t * k
                b += u * k
            V[x + y + h + l] += (
                m * w * (up(root_up(a * a + b * b), 256 * GRID**9) + 128)
            )
    return S, V


def exact(s, p):
    D = [0] * 13
    N = [0] * 13
    for i, a in enumerate(s):
        for j, b in enumerate(p):
            D[i + j] += a * b
            N[i + j] += (32 * i + 48 * j) * a * b
    c = [s[0] ** 32 * p[0] ** 48]
    for h in range(1, 125):
        x = sum((N[k] - (h - k) * D[k]) * c[h - k] for k in range(1, min(h, 12) + 1))
        y, r = divmod(x, h * D[0])
        assert not r and y >= 0
        c.append(y)
    return c[-1]


bits = 180
den4 = (1 << 392) * GRID**80


def total(q):
    y = 0
    count = 0
    for j in range(40, M // 2 + 1):
        z = entries(q, j)
        c = coefficient(*averages(z))
        t = F(cos_range(j)[1], P)
        w = 25 * ((1 - q) ** 2 + 2 * q * (1 - t))
        assert w >= 1
        if c << 100 <= den:
            continue
        count += 1
        u = exact(*poly(q, z))
        W = ((1 + t) / 2) ** 2 / w
        y += (1 + (j < M // 2)) * (
            isqrt(((u * W.numerator) << (2 * bits)) // (den4 * W.denominator)) + 1
        )
    return y, count


if __name__ == "__main__":
    assert M == 1024 and len(prices()) == 67
    assert 8 * 2 * F(127, 100) ** 7 + 2 * F(127, 100) ** 8 <= 128
    A = []
    for i, q in enumerate(prices()):
        t, count = total(q)
        A.append(t)
        if i % 10 == 0:
            print(i, count, log2(t) - 10 - bits, flush=True)
    v = F(512 * sum(t**4 for t in A) << (4 * 13), (M << bits) ** 4) + F(
        512 * 67, 1 << 168
    )
    print("bits", log2(v.denominator) - log2(v.numerator))
    assert v < F(1, 1 << 151)

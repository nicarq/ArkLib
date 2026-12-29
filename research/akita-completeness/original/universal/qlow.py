from functools import cache
from math import comb

from actual import CYL, MASS, P, Q, ceil, cos_range, d, dd, dm, exp_up, upper, x


@cache
def mgf(h, t):
    return Q(sum(exp_up(t * Q(cos_range(64 * h * i)[1], P)) for i in range(16)), 16 * P)


@cache
def lp(h, n, t):
    return upper(mgf(h, t) ** n)


def interval(h, n, g, j):
    def test(a):
        w = Q(a, 10000)
        t = Q(1, 4) if h == 4 else Q(4, 10)
        y = 1
        for _ in range(10):
            a = lp(h, n, t) * Q(exp_up(-t * n * w / 32), P) ** 32
            y = min(y, 2 ** (49 + g) * a)
            t *= Q(3, 2)
        return y**j * comb(128, j) * 2**186 <= 1

    a, b = 0, 10000
    while a + 1 < b:
        c = (a + b) // 2
        if test(c):
            b = c
        else:
            a = c
    return Q(b, 10000)


def contour(n, k, w):
    if w == 1:
        return Q(1)
    r = Q(420, 1000) - Q(8, 100) * w
    t = (n + 1) // 2
    a = sum(
        comb(t, 2 * i)
        * comb(2 * i, i)
        * (r * w) ** (2 * i)
        * (1 + r * r) ** (t - 2 * i)
        for i in range(t // 2 + 1)
    )
    return min(Q(1), upper(a / (comb(n, k) * r**k)))


L = [1, 2, 3, 4, 8, 16, 32, 64, 129]


@cache
def rate(h, n, k, g):
    return [contour(n, k, interval(h, n, g, j)) for j in L[:-1]]


def bound(h, g, m):
    out = Q(0)
    for n, k, _, count in CYL[:6]:
        s = rate(h, n, k, g)
        out += count * sum((b - a) * z**m for a, b, z in zip(L, L[1:], s)) / 128
    out += sum(c[3] for c in CYL[6:])
    return upper(out / MASS)


G = [1, 2, 4, 8, 16, 32, 64]
assert Q(109 * 128**2 * 16**2 * 6 * 8, 2**186) * Q(101, 100) + Q(1, 2**320) < Q(
    1, 2**151
)
assert all(d[i] == d[i % 16] for i in x)
assert Q(2**32, 2**32 - 99) ** 2048 < Q(101, 100)
for m in [1, 2, 4, 8, 12]:
    T = 0
    B = 0
    for h, u in [(1, 42**2 - 10**2), (2, 10**2 - 2**2), (4, 4)]:
        H = sum(dm[(i if i <= 4 else 8 - i) * 16] for i in range(1, 5) if i & -i == h)
        assert H <= {1: 32, 2: 8, 4: 2}[h] * Q(1000001, 1000000)
        B += bound(h, 1, m) * sum(dd[i * 16] for i in range(1, 5) if i & -i == h)
        for g in G:
            T += 416 * (64 // g) * u * Q(1000003, 1000000) * bound(h, g, m)
    C = T + 416 * (B + dd[0])
    assert ceil(upper(C, 1)) + 112 == {1: 680, 2: 561, 4: 534, 8: 532, 12: 531}[m]
    print(m, float(T), float(C), ceil(upper(C, 1)) + 112, flush=True)

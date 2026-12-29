import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range

assert __debug__

weights = [1000, 700, 640, 310, 250, 190, 260, 180, 250]
G = [Q(weights[min(j, 16 - j)], 1000) for j in range(16)]


top = [1000, 970, 840, 650, 590, 590, 590, 590, 590]
T = [Q(top[min(j, 16 - j)], 1000) for j in range(16)]
X = Q(721, 1000)


def norm(poly):
    total = 0
    for a, x in poly:
        for b, y in poly:
            v = a * b
            total += v * cos_range(64 * (x - y))[v >= 0]
    return Q(isqrt(total * P) + 1, P)


def taps():
    for y in range(16):
        f = [(7, y * i) for i in range(-4, 4)]
        g = [(7, y * i) for i in range(-4, 0)] + [(4, 0)]
        if y:
            assert norm(f) / 56 < Q(924, 1000) * G[y]
        diff = [(7 * a, j) for a, j in g] + [(-4 * a, j) for a, j in f]
        assert norm(diff) / 392 + Q(3, 40) < Q(3, 5) * G[y]
        for h in range(16):
            if y == h == 0:
                continue
            v = norm(f + [(a, j + h) for a, j in g] + [(-a, j) for a, j in g]) / 56
            t = norm([(1, i * h) for i in range(4)]) / 4
            u = norm([(1, h), (-1, 0)])
            assert (
                t * max(v + Q(3, 5 * 8**10) * u, Q(924, 1000) * v + Q(3, 40) * u)
                < G[y] * T[h]
            )
    for h in range(4):
        a, b = [sum(G[y] ** 24 for y in range(i, 16, 2 << h)) for i in (0, 1 << h)]
        t, u = [sum(T[y] ** 24 for y in range(i, 16, 2 << h)) for i in (0, 1 << h)]
        assert a**112 * t**16 < 2
        assert b <= X**24 and u <= 1
        assert G == [min(g, z) for g, z in zip(G, T)]
    for c in range(256):
        p = [
            8 * (256 * b + c - 16768) % 11
            for b in range(65, 110)
            if 16768 <= 256 * b + c < 28032
        ]
        assert len(p) == 44 and sum(x <= 2 for x in p) == 12
        for x in p:
            live = [(x + j // 16) % 11 < 10 for j in range(128)]
            assert any(all((live + live)[i : i + 112]) for i in range(128))


@cache
def parity(r):
    k = 128 // r

    def count(h):
        t = [1] + [0] * 31
        for i in range(r):
            t = [
                sum(t[a - j] * comb(k, j) for j in range(i < h, min(a, k) + 1, 2))
                for a in range(32)
            ]
        return t[31]

    return max(count(h) for h in range(1, min(r, 31) + 1, 2))


@cache
def cap(d):
    z = 128 - d
    w = 1 << ((4 * z + 4) // 5)
    return Q(
        min(
            1 << 98, w, *(parity(1 << j) * 2 ** max(0, (1 << j) - d) for j in range(8))
        ),
        1 << 98,
    )


S = 1 << 140


def roof(q):
    return -(-q.numerator // q.denominator)


def upper(q, k):
    lo, hi = 0, S
    a, b = q.numerator * S**k, q.denominator
    while hi - lo > 1:
        t = (lo + hi) // 2
        if t**k * b >= a:
            hi = t
        else:
            lo = t
    return Q(hi, S)


@cache
def block(d, n, t, x):
    rem = Q(1)
    v = Q(0)
    for i in range(int(n == d), n + 1):
        u = min(rem, cap(d) * 2 ** (d - n) * comb(n, i))
        v += u * x ** (t * i)
        rem -= u
        if not rem:
            break
    assert not rem
    return Q(roof(v * S), S)


def power(d, L, x):
    def value(t):
        n = min(d, L // t)
        r = L % t if n < d else 0
        v = block(d, n, t, x) ** (t - r)
        if r:
            v *= block(d, n + 1, t, x) ** r
        return upper(v, t)

    return min(
        value(t)
        for t in {max(1, L // d), (L + d - 1) // d, (L + d - 1) // d + 1}
        if t <= L
    )


@cache
def windows(d):
    counts = Counter(sum((i + j) % 128 < 112 for j in range(d)) for i in range(128))
    x = upper(X**128, d)
    z = Q(1)
    for n, m in counts.items():
        z *= block(d, n, 1, x) ** m
    return upper(z, 128)


def check():
    taps()
    assert 128 ** (128 * 5) < 2 ** (128 * 4) * (31**31 * 97**97) ** 5
    results = {24: Q(0), 37: Q(0), 44: Q(0)}
    for d in range(1, 129):
        a = min(windows(d), power(d, 112, X))
        u = min(d, 112)
        charged = [
            min(Q(2 ** (d - 1)), 2 ** (d - u) * (1 + X**r) ** u) for r in range(14)
        ]
        for k in results:
            results[k] += 8 * min(t * a ** (k - r) for r, t in enumerate(charged))
    for k, n in [(24, 166), (37, 301), (44, 367)]:
        print(k, float(results[k] * 2**n))
        assert results[k] < Q(1, 2**n)
        assert 2 * 256 * 16 * results[k] * 2000 < Q(1, 2 ** (n - 24))


if __name__ == "__main__":
    check()

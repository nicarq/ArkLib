from collections import Counter
from functools import cache
from math import ceil

from angles4 import sinc
from l5 import P, cosine
from law import F, p

assert __debug__


@cache
def hist(a, t):
    g = [max(0, min(j, 64 - j) ** 2 - a * a) for j in range(64)]
    counts = Counter()
    bottom = t.denominator - 2 * t.numerator
    for j, b in enumerate(g):
        n = (p // 2 - j) // 64 + 1
        c = g[(j - p) % 64]
        if c == 0:
            counts[16 * b] += 2 * n
            continue
        last = 0
        for k in range(1, 16 * c + 1):
            m = ceil(
                F(
                    16 * c * (bottom * p - 2 * t.denominator * j)
                    + 2 * k * t.numerator * p,
                    16 * c * 128 * t.denominator,
                )
            )
            m = min(n, max(0, m))
            assert last <= m
            counts[16 * b + k - 1] += 2 * (m - last)
            last = m
        counts[16 * b + 16 * c] += 2 * (n - last)
    counts[0] -= 1
    assert sum(counts.values()) == p and min(counts.values()) >= 0
    return list(counts.items())


def envelope(a, t):
    N = 180
    total = F(0)
    for h in range(33):
        w = []
        for side in [0, 1]:
            w.append(
                F(
                    sum(
                        max(0, j * j - a * a) * cosine(h * j)[side]
                        for j in range(-32, 32)
                    ),
                    64 * P,
                )
            )
        d = F(h * p, 64) - round(F(h * p, 64))
        s = sum(
            ceil((1 + t) * sinc((1 + t) * (i + d)) * sinc(t * (i + d)) * 10**8)
            for i in range(-N, N + 1)
            if i or h
        )
        cost = F(s, 10**8) + F(2, 9 * (N - 1) * t)
        total += max(map(abs, w)) * cost * (1 if h in [0, 32] else 2)
    return total

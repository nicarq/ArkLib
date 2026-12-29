from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil

assert __debug__


@cache
def convolution(k):
    a = [1] + [0] * 255
    for _ in range(k):
        a = [sum(a[i - j] for j in range(16)) for i in range(256)]
    assert sum(a) == 16**k and a[15 * k // 2 % 256] == max(a)
    return a[15 * k // 2 % 256]


@cache
def atom(k):
    assert k > 0 and k % 2 == 0
    return Q(convolution(k), 16 ** (k - 1)) ** 6


@cache
def counts():
    z = Counter({0: 1})
    for _ in range(6):
        d = Counter()
        for v, n in z.items():
            for i in range(-8, 8):
                d[v + i * i] += n
        z = d
    assert sum(z.values()) == 16**6
    return sorted(z.items(), reverse=True)


@cache
def upper(mu, v, k):
    r = Q(1)
    s = Q(mu)
    q = Q(mu**2 + 1000 * v)
    a = atom(k) if k else Q(1)
    out = []
    for u, n in counts():
        t = Q(224 * u, 6)
        assert t > mu and r > 0 and s < t * r and r * q > s * s
        mass = (r * q - s * s) / (t * t * r - 2 * t * s + q)
        if mass <= n * a:
            x = (s - t * mass) / (r - mass)
            assert 0 <= x <= mu and mass > 0
            out.extend([(t, mass), (x, r - mass)])
            assert sum(b for _, b in out) == 1
            assert sum(y * b for y, b in out) == mu
            assert sum(y * y * b for y, b in out) == mu**2 + 1000 * v
            return out
        p = n * a
        r -= p
        s -= t * p
        q -= t * t * p
        out.append((t, p))
    raise ValueError


@cache
def stacked(a, b, va, vb, k, h):
    z = Counter()
    for x, p in upper(a, va, k):
        for y, r in upper(b, vb, h):
            z[ceil(x + y)] += p * r
    den = 1 << 100
    return 1, [(j, ceil(x * den)) for j, x in z.items()], den


checks = {
    0: (80, 96),
    1: (78, 96),
    2: (78, 96),
    3: (78, 94),
    4: (78, 94),
    5: (76, 94),
    7: (76, 92),
    9: (74, 92),
    12: (74, 90),
    15: (72, 88),
    18: (72, 88),
    22: (70, 86),
    26: (68, 84),
    30: (66, 82),
    35: (64, 80),
    40: (60, 80),
    45: (54, 76),
    50: (48, 70),
    55: (42, 64),
    60: (38, 58),
    70: (28, 48),
    80: (20, 38),
    90: (14, 30),
    100: (8, 24),
    110: (4, 16),
    120: (0, 12),
    130: (0, 6),
    140: (0, 0),
    150: (0, 0),
}

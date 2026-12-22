from fractions import Fraction as Q
from math import comb
from pathlib import Path

assert __debug__
r, *weights = map(int, Path("walk.in").read_text().split())
assert r == 12 and len(weights) == 373
assert 0 <= 224 * 10**8 - sum(weights) < len(weights)


def d(x):
    return x - 16 * ((x + 8) // 16)


def f(x):
    return d(x) ** 2 + d((x - d(x)) // 16) ** 2


n = 31 * r
mu = Q(224 * sum(comb(n, h) * f(4 * (2 * h - n)) for h in range(n + 1)), 2**n)
l = Q(224 * sum(comb(n, h) * d(4 * (2 * h - n)) ** 2 for h in range(n + 1)), 2**n)
assert l == 7168 and 0 < mu - l < 4917
reach = sum(comb(n, h) for h in range(160, 213))
_, a, j, *v = map(int, Path("walk.out").read_text().split())
assert (a, j) == (4, 1) and len(v) % 2 == 0
assert len(set(v[::2])) * 2 == len(v)
counts = dict(zip(v[::2], v[1::2]))
m = Q(sum(counts.values()), 2**120)
assert 0 <= Q(reach, 2**n) - m < Q(1, 10**23)
stored = Q(sum(k * z for k, z in counts.items()), 2**120)
assert 0 <= mu - stored <= (1 - m) * 28672 + 2 * 373 + Q(373 * 128, 10**8)
print(
    "mass, mean per millionth, retained rounded mean per millionth",
    int(10**6 * m),
    int(10**6 * mu),
    int(10**6 * stored),
)

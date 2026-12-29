from fractions import Fraction as F
from functools import lru_cache
from math import comb

assert __debug__
q = 2**32 - 99
Q = q**4
p = lambda n: F(1, 2**n)


@lru_cache(None)
def moment(n, k):
    if n == 0:
        return p(16 * k)
    ans = moment(n - 1, 2 * k)
    if k > 1:
        ans += comb(k, 2) * p(127) * moment(n - 1, k - 1)
    return ans


def loss(n):
    return (Q - 1) * F(Q - 1, Q - 2) ** n * moment(n, 1)


assert loss(6) < p(189) and loss(7) < p(189)
assert (1 + p(10)) ** 352 < 2
assert (84 * F(1, Q**2) + 2**10 * p(189)) < p(178)
idx = lambda r: {(1024 * r + j - 15808) // 128 % 11 for j in range(1024)}
assert len(idx(24) | idx(28)) == 10
assert all(
    (1024 * r + 128 * k + h - 15808) // 128 == 4 + 8 * (r - 16) + k + (h >= 64)
    for r in (24, 28)
    for k in range(8)
    for h in range(128)
)
assert all(2 * 10 * 1024 * s - 128 * s * 32 - 660 > 15000 for s in (1, 2))
assert 8 * (8 * 64 - 191) - 2048 == 520
assert all((8 // s) * (16 * 64 * s - 255 - 9) - 1024 - 2048 * s > 1900 for s in (1, 2))
assert F(2**32, q) ** (10 * 2048 + 2048) < 2
assert F(2**32, q) ** 2048 < F(1001, 1000)
assert len({(j // 16, j % 2) for j in range(272, 464)}) == 24
assert [sum(j % 8 >= 4 for j in range(a, 256)) for a in (64, 168)] == [96, 44]


def gcd(n, k):
    return p(256) + comb(127, k) * p(k * (n - 2))


assert gcd(24, 10) < p(172)
assert gcd(24, 4) < p(64)
assert gcd(96, 2) < p(175)
assert gcd(44, 5) < p(182)


@lru_cache(None)
def cert(n, b, c, d, miss, t):
    if 128 * n - 2 * min(b, n * c) - 32 * d + 128 * miss >= t:
        return True
    if n == 0:
        return False
    for e in range(min(c, b) + 1):
        if not cert(n - 1, b - e, e, min(d, 4 * (d + e) // 5), miss, t):
            return False
        if not miss and not cert(n - 1, b - e, e, d, 1, t):
            return False
    return True


assert cert(29, 168, 128, 512, 0, 176)
assert cert(29, 174, 128, 512, 0, 122)
greedy = comb(29, 2) * 16 * p(256) + (1 + 29 * 4) * (p(176) + 2 * p(64 + 122))
assert 4 * 2 * greedy < p(165)
assert 7 * q**13 * 32**128 < p(540) * 2**1600
assert 18 * F(1, Q) * (F(4, Q - 2) / (p(50) - p(64)) + p(270)) + F(144, Q**2) < p(190)
print("C and D prices checked")

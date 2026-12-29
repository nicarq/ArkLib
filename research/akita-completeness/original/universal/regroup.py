from fractions import Fraction as F
from functools import cache
from math import comb, log2

assert __debug__


@cache
def price(m, b):
    assert m >= 2 and m % 2 == 0
    h = [1]
    for _ in range(m):
        h = [sum(h[max(0, j - b + 1) : j + 1]) for j in range(len(h) + b - 1)]
    t = round(1000 * (m * log2(b) - log2(max(h)))) - 1
    while 2 ** (t + 1) * max(h) ** 1000 < b ** (1000 * m):
        t += 1
    assert 2**t * max(h) ** 1000 <= b ** (1000 * m)
    return F(t, 1000)


def listcost(a):
    return (
        (comb(a + 126, 127) << (4 * a + 508))
        + 2 * (comb(a // 2 + 62, 63) << (8 * (a // 2 + 63)))
    ).bit_length()


def maxdim(K):
    lo, hi = 1, 65536
    while hi - lo > 1:
        t = (lo + hi) // 2
        if listcost(t) <= K:
            lo = t
        else:
            hi = t
    assert listcost(lo) <= K < listcost(hi)
    return lo


def price2(m, b):
    a = (int(m) // 2) * 2
    x = (m - a) / 2
    return (1 - x) * price(a, b) + x * price(a + 2, b)


def optimize2(j, cols):
    q = []
    for s in range(1, (j - 1) // 2 + 1):
        m = F(j - 1, s)
        u = price2(m, 8)
        t = price2(m, 4)
        H = (u - (u - t) * min(F(1, 8), F(4, j - 1))) * 2048 * s * cols - 1
        k = int((H - 170) / (s + 1)) - 171
        q.append((k, s, m))
    return max(q)


assert 44 * 2**44 * F(1, 2**258) < F(1, 2**171)
assert 44 * F(1, 2**258) < F(1, 2**171)
assert 8 * 10 * 2 * F(1000000002, 1000000000) * 2**161 < 2**170
for c in range(256):
    starts = [
        (8 * (256 * t + c - 16768)) % 11
        for t in range(110)
        if 0 <= 256 * t + c - 16768 < 11264
    ]
    assert len(starts) == 44 and sum(a >= 3 for a in starts) == 32
for cols in [20, 21]:
    floor = 38 if cols == 20 else 31
    for j in [17, 21, 25, 29, 31, 33, 37, 38, 41, 44]:
        K, s, m = optimize2(j, cols)
        print(cols, j, s, m, K, maxdim(K))
    assert maxdim(optimize2(floor, cols)[0]) >= (744 * 256 + 72 * 64) // 6

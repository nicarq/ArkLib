from functools import cache
from math import comb

assert __debug__


def layers():
    left = 2**98
    forced = []
    for k in range(31, 0, -1):
        n = k - 1
        while comb(n + 1, k) <= left:
            n += 1
        if n < k:
            break
        yield n, k, tuple(forced)
        forced.append(n)
        left -= comb(n, k)
        if not left:
            break
    assert left == 0


def conv(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


D = 2**98
W = [2 - (i % 4 == 0) for i in range(128)]
L = list(layers())
assert sum(comb(n, k) for n, k, z in L) == D and len(L) == 30


@cache
def power(c, r):
    p = [1]
    for _ in range(r):
        p = conv(p, c)
    return tuple(p)


def before(i):
    c = [0] * 32
    for n, k, z in L:
        m = min(n, i + 1)
        r = sum(s <= i for s in z)
        for d in range(max(0, m - n + k), min(m, k) + 1):
            c[d + r] += comb(m, d) * comb(n - m, k - d)
    assert sum(c) == D
    return tuple(c)


def weights(r):
    a = [0] * (1 + 31 * r)
    for i, w in enumerate(W):
        for n, p in enumerate(power(before(i), r)):
            a[n] += w * p
    assert sum(a) == 224 * D**r
    return a


assert __debug__
a = weights(12)
print(12, *(z * 10**8 // D**12 for z in a))

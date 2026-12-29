import itertools
from fractions import Fraction as Q
from functools import cache
from math import comb

assert __debug__


S = 2**98
SCALE = 10**6
STD = 2**144


def inclusions():
    a = [0] * 32
    n, k, r = 128, 31, S
    while r:
        while comb(n, k) > r:
            n -= 1
        for d in range(k + 1):
            a[d] += comb(n - d, k - d)
        r -= comb(n, k)
        k -= 1
    assert a[0] == S
    return a


A = inclusions()


@cache
def odd(k):
    return odd(k - 1) * (2 * k - 1) if k else 1


def positive(p, depth=20):
    if min(p) >= 0:
        return True
    if depth == 0 or min(p[0], p[-1]) < 0:
        return False
    b, c = [], []
    for _ in range(len(p)):
        b.append(p[0] << (len(p) - 1))
        c.append(p[-1] << (len(p) - 1))
        p = [v + w for v, w in itertools.pairwise(p)]
    return positive(b, depth - 1) and positive(c[::-1], depth - 1)


def search(f, lo=0, hi=S):
    assert f(hi)
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m
    return hi


@cache
def upper(k, r=0):
    if k <= 1:
        return A[r + k]
    a = [0] + [upper(k - j, r + 1) * (odd(k) // odd(j)) for j in range(1, k + 1)]

    def valid(u):
        return positive([0] + [u * odd(k) - v for v in a[1:]])

    return search(valid)


@cache
def slope(k, r=0):
    if k <= 1:
        return 0

    def constraints(t):
        d = comb(k, 2)
        a = [0]
        b = [0]
        for j in range(1, k + 1):
            a.append((comb(j, 2) + t * comb(k - j, 2)) * odd(k))
            v = A[r + k - j + 1] + t * slope(k - j, r + 1)
            b.append(d * (v * (odd(k) // odd(j)) - A[r + k] * odd(k)))
        return a, b

    tests = [constraints(t) for t in (0, 1)]

    def valid(u):
        return all(positive([u * v - w for v, w in zip(a, b)]) for a, b in tests)

    return search(valid)


@cache
def weight(k):
    def cost(a):
        return max(
            8 * u * (u - 1 + 2 * v) * 100
            + 8 * a * u * (z - 2 * v)
            + 28 * (100 - a) * (v * v - z)
            for u in range(k + 1)
            if (v := k - u) != 1
            for z in (2 * v, v * v)
        )

    a = min(range(101), key=cost)
    return a, Q(128 * 700 * k * (k - 1), cost(a))


@cache
def fractional(u, k, j):
    return search(lambda x: x**j * S**k >= STD**j * u**k, hi=STD)


@cache
def mixed(k, j, N):
    q = A[j]
    u = upper(j)
    if u == q:
        return fractional(q, k, j)
    x = min(1, 3 * slope(j) / Q(N) / (u - q))
    return (1 - x) * fractional(q, k, j) + x * fractional(u, k, j)


def coefficient(k, N, allrows=True):
    T = max(mixed(k, j, N) for j in range(1 if allrows else k, k + 1))
    return search(lambda z: z**k * STD >= SCALE**k * T, hi=SCALE)


def report():
    for k in range(2, 21):
        a, N = weight(k)
        print(
            k,
            a,
            float(N),
            coefficient(k, N),
            *[
                coefficient(k, n, allrows)
                for n in (168, 224, 140)
                for allrows in (True, False)
            ],
        )


if __name__ == "__main__":
    report()

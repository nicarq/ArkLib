from fractions import Fraction as F
from functools import cache
from math import comb


def layers():
    left = 2**98
    k = 31
    while left:
        n = k
        while comb(n + 1, k) <= left:
            n += 1
        yield n, k
        left -= comb(n, k)
        k -= 1


@cache
def kraw(n, k, w):
    return sum((-1) ** j * comb(w, j) * comb(n - w, k - j) for j in range(k + 1))


@cache
def bias(n, k, d):
    return F(
        sum(
            comb(d, w) * max(abs(kraw(n, k, u)) for u in range(w, n - d + w + 1))
            for w in range(d + 1)
        ),
        2**d,
    )


def fits(d):
    return sum(bias(n, k, max(0, n - 128 + d)) for n, k in layers()) / 2**98


def window(d, s):
    J = {(s - u) % 128 for u in range(d)}
    return sum(bias(n, k, sum(j < n for j in J)) for n, k in layers()) / 2**98


def uniform(c):
    return ((1 + c) / 2) * ((1 + c * c) / 2) ** 15

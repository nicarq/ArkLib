from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, prod

assert __debug__


def conv(a, b):
    s = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                s[i + j] += x * y
    return s


@cache
def pv(ls, u):
    if ls:
        return conv(pv(ls[:-1], u), [1, 0] * (ls[-1] - 1) + [1])
    if u:
        return conv(pv((), u - 1), [1] * 16)
    return [1]


def val(n, w):
    t = 0
    for lengths in combinations_with_replacement(range(1, 17), w):
        v = pv(lengths, n - w)
        s = [0]
        for x in v:
            s.append(s[-1] + x)
        h = sum(
            max(
                s[min(i + 32, len(v))] - s[max(i, 0)] for i in range(r - 32, len(v), 32)
            )
            for r in range(32)
        )
        c = (
            2 ** (w - lengths.count(16))
            * factorial(w)
            // prod(factorial(lengths.count(x)) for x in set(lengths))
        )
        t += c * h
    return F(t, (16 ** (n + w)) * 32)

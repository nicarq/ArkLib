from fractions import Fraction as F
from itertools import pairwise
from math import comb, factorial

assert __debug__


def positive(c, depth=0):
    if min(c) >= 0:
        return
    assert depth < 20
    left, right = [], []
    while c:
        left.append(c[0])
        right.append(c[-1])
        c = [(x + y) / 2 for x, y in pairwise(c)]
    positive(left, depth + 1)
    positive(right[::-1], depth + 1)


def check(m=F(".2391"), steps=2000):
    a = F(".27")
    p = a / (1 + a)
    assert 13 * p < 4 and 1 - 2 * p < 4 * m
    for i in range(2 * steps):
        v = F(i, steps)
        V = v + F(1, steps)
        w = V / (2 * (1 + m * V))
        assert 0 < w < 1
        r = a * (
            sum(w**k / factorial(k) for k in range(11)) + 2 * w**11 / factorial(11)
        )
        p1 = r / (1 + r)
        slope = m * (1 + m * v)
        assert 29 * slope >= 1
        c = [
            (slope / 2) ** k / factorial(k) - p1 / factorial(2 * k)
            for k in range(1, 15)
        ]
        assert c[-1] > 0
        positive([x / comb(13, k) for k, x in enumerate(c)])


if __name__ == "__main__":
    check()

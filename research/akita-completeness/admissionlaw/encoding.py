"""Exact hinge comparison for the two excluded tails of the L4 digit encoding."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb

ALPHA = F(12, 25)
LAMBDA = F(31, 128)
SHELL = comb(128, 31) * 2**31
FULL = 7 * 224 * 16**2
CUT = FULL * 90 // 100


def vertex_counts():
    counts = Counter()
    for i in range(32):
        for j in range(32-i):
            k = 31-i-j
            choices = comb(48, i) * comb(32, j) * comb(48, k) * 2**k
            for a in range(i+1):
                for b in range(j+1):
                    counts[2*(2*a-i)+2*b-j] += choices * comb(i, a) * comb(j, b)
    assert sum(counts.values()) == SHELL
    assert all(counts[x] == counts[-x] for x in counts)
    assert sum(x*x*w for x, w in counts.items()) == LAMBDA * 224 * SHELL
    return counts


def convolve(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return result


@cache
def seven():
    one = vertex_counts()
    total = Counter({0: 1})
    for _ in range(7):
        total = convolve(total, one)
    assert sum(total.values()) == SHELL**7
    return total


def hinge(d):
    a = abs(d)
    if a == 0:
        return F(8, 2)
    extra = F(224 * LAMBDA, 8*a) if a < 62 else 0
    return max(d, 0) + extra


def tail(upper, pivot):
    assert pivot < upper
    return sum(n * hinge(16*z-pivot) for z, n in seven().items()) / (SHELL**7 * (upper-pivot))


def up(x):
    return F(ceil(x*2**96), 2**96)


@cache
def chord():
    assert 224*LAMBDA < 8**2
    assert 31*2 == 62 and 64*31+31 == 2015 and 64*32+32 == 2080
    factor = 128 / ALPHA**7
    cap = up(factor * (tail(2016, 1968) + tail(2081, 2032)))
    r = F(10238, 10000)

    def cosh(k):
        return (r**k + r**(-k)) / 2

    m = up((cosh(32)-1)/(32**2 * 7 * 128))
    c = up(factor * (r**(-2016) + r**(-2081)) * (1+224*LAMBDA*(cosh(62)-1)/62**2))
    assert 0 < c < cap and 0 < CUT <= FULL
    assert c * (1+m*CUT)**217 <= cap
    return c, cap


def encoding(energy):
    assert energy >= 0
    c, cap = chord()
    return min(256*cap, 256*c + F(energy, CUT) * (cap-c))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    c0, h = chord()
    print("per position intercept and ceiling in units of 2^-96", int(c0*2**96), int(h*2**96))
    print("cut", CUT)
    for e in [24_980_000, 25_033_103, 26_000_000, 256*FULL]:
        print("energy", e, "encoding upper ppb", ceil(10**9*encoding(e)))

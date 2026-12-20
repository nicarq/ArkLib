"""Rational certificates for the mask and trigonometric comparisons."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

from records import FAMILIES
from shifted_cosine import MASSES

ENDS = (121, 123, 126, 127)
RATES = (2455, 2400, 2050, 900)


def mask_check(rates):
    checked = 0
    for counts in product(range(122), range(3), range(4), range(2)):
        forbidden = {s for m, end in zip(counts, ENDS) for s in range(end-m, end)}
        count = sum(comb(n-sum(i < n for i in forbidden), k) for top, n, k in FAMILIES
                    if forbidden.isdisjoint(top))
        bound = 2**98
        for m, p in zip(counts, rates):
            bound *= (10000-p)**m
        if count*10000**sum(counts) > bound:
            return False, counts
        checked += 1
    return True, checked


def cosine(x, last):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(last+1))


def exponential(x, last):
    return sum(x**i/factorial(i) for i in range(last+1))


def check():
    ok, count = mask_check(RATES)
    assert ok and count == 2928
    assert not mask_check((2456, 2400, 2050, 900))[0]
    assert sum(comb(n, k) for _, n, k in FAMILIES) == 2**98
    assert MASSES == (7838266, 7833807, 7735531, 7592398)
    print("mask avoidance classes", count, "and stronger false bound rejected")
    lower_pi, upper_pi = F(333, 106), F(355, 113)
    for p in RATES:
        b = 12 if p == 900 else 7
        for t in range(65):
            rate = F(p*(301150*t*t-b*t**4), 10**13)
            assert 0 <= rate <= 1
            factor = 1-F(p, 10000)*(1-cosine(lower_pi*t/128, 10))
            assert factor <= exponential(-rate, 13)
    for t in range(49):
        loss = F(301200000*t*t+31000*t**4+9*t**6, 10**12)
        assert cosine(upper_pi*t/128, 11)*exponential(loss, 18) >= 1
    assert F(261, 10)**3*cosine(upper_pi*3/128, 3) >= 17730
    print("upper sign factors", 4*65, "lower sign factors", 49, "phase coefficient", 17730)
    for p, expected in [(0, 7104), (1, 3072)]:
        assert sum((z*z-22+p)**3 for z in range(-8+p, 8, 2)) == 8*expected
    assert sum((1 if i % 4 == 0 else 2)**3 for i in range(256)) == 1600
    print("low cubic means", 7104, 3072, "weight cube sum", 1600)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

assert __debug__
q = 2**32 - 99
unit = comb(64, 31)
double = comb(33, 10)
full = 2**87 // unit
p1 = F(484, 1000)
p2 = F(124, 1000)
assert F(unit * full, 2**87) * F(31, 64) >= p1
assert F(unit * (comb(32, 9) - (double - full)), 2**87) * F(33, 64) >= p2
scale = 10**12


@lru_cache(None)
def power(n, d):
    k = (2 * n) % d
    x = F(314159 * min(k, d - k), 100000 * d)
    upper = sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(9))
    return F(1 + int(upper**32 * scale), scale)


def rate(n, d):
    bound = 1 - p1 - p2 + p1 * power(n, d) + p2 * power(2 * n, d)
    return F(1 + int(bound**32 * scale), scale)


def check():
    omega = [a for a in range(73) if pow(a, 4, 73) == 72]
    assert omega == [10, 22, 51, 63]
    assert pow(6, 2, 19) == 17
    assert next(j for j in range(1, 129) if pow(73, j, 128) == 1) == 16
    assert next(j for j in range(1, 129) if pow(19, j, 128) == 1) == 32
    assert all((x**4 + y**4) % 73 for x in range(1, 4) for y in range(1, 4))
    assert all((j + 1) ** 2 * 32**j < q for j in (2, 4))
    assert 4161 == 1 + 64 + 4096 == 3 * 19 * 73
    p = sum(rate(n, 73) for n in range(73)) / 73
    assert p**32 < F(1, 2**169)
    z = [sum(rate(73 * j + 19 * k, 73 * 19) for j in range(19)) / 19 for k in range(73)]
    for a in omega:
        assert (sum(z[k] * z[a * k % 73] for k in range(73)) / 73) ** 16 < F(1, 2**169)
    assert all(
        (j + 275) % 5 == j % 5 and (j + 275) % 11 == j % 11 and 256 <= j + 275 < 1408
        for j in range(256)
    )
    assert 32 * 256 % 30 == 2
    assert 2 * (255 + 63) == 636
    assert 2 * 2 ** (17 * 512) < F(q**388, 2**3600)
    assert 2 * 2 ** (10 * 512) < F(q**1412, 2**39000)
    print("aggregate divisibility below 2^-169 per proposal")


if __name__ == "__main__":
    check()

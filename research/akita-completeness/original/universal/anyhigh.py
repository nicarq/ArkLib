from fractions import Fraction as F
from math import factorial

assert __debug__


def ex(x):
    x = F(x)
    assert 0 <= x <= 1
    return sum(x**i / factorial(i) for i in range(19)) + 2 * x**19 / factorial(19)


pi = F(314159, 100000)
s = pi / 256
assert 16 / (s - s**3 / 6) ** 2 < 106260
assert sorted((10 + 11 * i) % 8 for i in range(8)) == list(range(8))
assert 8 * 28 * 8**2 < 120**2
eta = F(2**32, 2**32 - 99)
assert eta**2048 < F(1001, 1000)
t = F(8, 1000)
digit = lambda w: sum(ex(t * w * j**2) for j in range(-4, 4)) / 8


def lower(x):
    return sum(F(x) ** i / factorial(i) for i in range(16))


assert (
    digit(1) ** 5120 * digit(2) ** 15360 * F(1001, 1000) * 2**300
    < lower(t * (245000 - 4 * 3584) / 2048) ** 2048
)
assert 66 * 256 * 16 * 3584 + 245000 * 1024 <= 1250000000
v = F(1, 4) * (1 + 4 + 16)
op = 2 * 64 * v
tr = 128 * 11 * 28 * v
assert tr / (2 * op) == 154
d = F(35, 100)
assert lower(F(431, 1000)) * (1 - d) > 1
assert (130 + 154 * F(431, 1000)) * 2 * op / d + (F(106260, 64) * 9 + 8 * 64) * 28 / (
    1 - d
) < 1200**2
assert 66 * 256 * 28 * 106260 + (1200 + 120) ** 2 * 1024 < 52100 * 10**6
assert lower(F(130, 256)) ** 256 > F(1001, 1000) * 64 * 2**181
assert F(128 * 1250, 2 * 52100) < F(154, 100)
print("anyhigh verified")

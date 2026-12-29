from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
n = 2048
m = 640
limit = 1670
assert n == 2**11
assert 2 * (2 * n) ** 2 < q
assert all(comb(n, j) % 2 == 0 for j in range(1, n))
assert n // 2 + m - 2 < n
assert n + 1 + m - n // 2 <= limit - 5
assert F(1, 2) < F(708, 1000) ** 2
assert F(854, 1000) ** m < F(1, 2**145)
upper = F(4 * 31 * 2**n, 2**limit * 2 ** (30 * 145))
assert upper * q**89 * F(2**32, q) ** 2048 < F(1, 2**1100)
print(n + 1 + m - n // 2, n + 6 - limit - 30 * 145 + 32 * 89 + 1)

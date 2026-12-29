from fractions import Fraction as F

from bitline import limit, n, q

assert __debug__
m = 514
s = 117
assert m + n // 2 - 2 < n
assert F(854, 1000) ** m < F(1, 2**s)
assert 2 * s + 1 <= n // 2
bad = 31 * 2 ** (1 + m + n // 2) * 2 ** (s + 2)
assert bad < 2 ** (limit - 6)
upper = F(4 * 31 * 2**n, 2**limit * 2 ** (30 * s))
assert upper * q**89 * F(2**32, q) ** 2048 < F(1, 2**270)
print(1 + m + n // 2 + s + 2 + 5, n + 7 - limit - 30 * s + 32 * 89 + 1)

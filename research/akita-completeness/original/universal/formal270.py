from fractions import Fraction

assert __debug__
q = 2**32 - 99
n = 256
length = 2 * n - 2
target = 270
m = 2 * n - target
assert m == 242 and q > length and 2 * m < q
assert q**1024 > 2**32767
assert 2 * 7**2 < q
assert 11 * 2048 == 88 * n
assert 8 * 88 * n == 8 * 11 * 2048
assert 2 * (n - m) == 28
cost = 4 * 6144 + 88 * 3 * (n - m)
assert cost == 28272
margin = 2 * (32767 - cost) - 32 * (2 * n - 1 - m)
assert margin == 382
assert Fraction(q, q - m) < 2
assert 1 - margin <= -381
print(target, margin)

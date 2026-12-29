from fractions import Fraction
from itertools import product

assert __debug__
q = 2**32 - 99
Q = q**4
assert next(i for i in range(1, 9) if pow(q, i, 16) in (1, 15)) == 4
assert (Q - 1) % 11
assert {(256 * b - 16768) % 11 for b in range(96, 107)} == set(range(11))
assert 96 * 32 + 12 * 1024 == 15 * 1024
assert all(
    16 * j + h == 256 * (j // 16) + 16 * (j % 16) + h
    for j, h in product(range(128), range(16))
)
for bit, value in product(range(4), range(2)):
    face = [j for j in range(16) if j >> bit & 1 == value]
    unique = {j for j in face if sum((j - k) % 11 == 0 for k in face) == 1}
    for axis in set(range(4)) - {bit}:
        assert any(j ^ (1 << axis) in unique for j in unique)
singular = 88 * Fraction((q + 8**8 - 1) // 8**8 + 1, q) ** 16
assert singular < Fraction(1, 2**376)
price = 18 * Fraction(q**9, Q**4) + Fraction(24, Q**2) + singular
assert price < Fraction(1, 2**190)
print("opening increment below 2^-190")

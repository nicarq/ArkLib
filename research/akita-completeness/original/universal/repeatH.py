from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
Q = q**4
assert (Q - 1) % 11 != 0
assert len({(256 * b - 16768) % 11 for b in range(66, 77)}) == 11
assert 66 * 512 * 8 == 132 * 2048 and 77 * 512 * 8 == 154 * 2048
assert 66 * 256 >= 16768 and 77 * 256 < 28032
point = F(2 * 15**4, Q) ** 2 + 2 * F(15**8, Q) ** 2
rank = sum(
    2
    * q ** (128 * s)
    * 2 ** ((8 // s) * (1024 * s + 2047))
    * F(8 ** (11 * 128 * 8), q**2048)
    for s in (1, 2)
)
assert point + rank < F(1, 2**185)
assert 4 * (32 * 64 - 1023) - 2048 == 2052
assert 2 * (F(1, 2**172) + F(32, 2**2052)) + point + rank < F(1, 2**170)
print("repeated D1 rank and no H tests")

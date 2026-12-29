assert __debug__
from fractions import Fraction as F

q = 2**32 - 99
groups = [
    [52, 20, 4, 6],
    [62, 30, 14, 16],
    [8, 0, 12, 26],
    [18, 54, 22, 36],
    [28, 40, 2, 24],
    [38, 10, 56, 34],
    [48, 60, 32, 44],
    [58, 50, 42, 46],
]
for g in groups:
    low = [
        (r, b)
        for r in range(15)
        for b in range(4)
        if (30 + 10 * r + b) % 64 // 2 * 2 in g
    ]
    assert len(low) <= 10
assert 104 * 256 - 2 * (511 + 1280) >= 90 * 256
assert 320 * 256 - 2 * (1022 + 1280) >= 302 * 256
assert 104 * 64 - 511 - 1280 >= 76 * 64
assert 160 * 64 - 1022 - 1280 >= 124 * 64
a = F(q**3, 16**90)
b = F(q**3, 16**76)
price = 2 * a / (1 - a) + 2 * b**64 / (1 - b) + F(q**1022, 16 ** (76 * 256))
assert 8 * 2 * 2 * price + F(1, 2**307) + F(1, 2**3067) < F(1, 2**257)
print("Only ten low outputs per earlier test, total loss below 2^-257.")

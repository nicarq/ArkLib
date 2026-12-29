from fractions import Fraction as F
from math import comb, log2

from suffix import window

assert __debug__
C = window(66) | set(range(16, 32))
n = len(C)
assert n == 224
x = (256 * 66 - 16768) * 8
assert all(
    (x + 8 * i) // 11 * 11 >= x and ((x + 8 * i + 7) // 11 + 1) * 11 <= x + 2048
    for i in C
)
top = max(sum((x + 8 * c + j) % 11 == 10 for c in C) for j in range(8))
assert top <= 22
assert sum(i % 10 < 4 for i in range(162, 226)) == 26
d = 4 * 511 + 255 + 34 * 128
assert 2 * (26 * 1024 - d) - 32 * 1024 > 6000
total = 0
for r in range(1, 2049):
    loss = (
        d * r // 128
        if r < 64
        else 4 * 511 * r // 256 + 255 + 34 * 128
        if r < 128
        else d
    )
    R = (n - 109) * r - loss
    h = max(2 * R, (8 * R - 2 * top * r) // 3) - 32 * (2 * r - 1)
    if r == 1:
        assert R == 64 and h >= 124
        miss = F(comb(8, 2) * comb(38, 31), 2**98)
        assert miss < F(1, 2**50)
        total += 4 * (F(33, 256) ** R * 2**32 + miss * F(1, 2**h))
        continue
    assert h >= 144
    total += F(4, 2 ** min(300, h))
for r in range(1, 257):
    loss = (d + 4095) * r // 128 if r < 64 else d + 4095
    R = 8 * (136 - 110) * r - loss
    assert 4 * R - 128 * r >= 340
    total += F(16, 2 ** min(500, 4 * R - 128 * r))
print(n, d, top, log2(total * F("2.01")))
assert total * F("2.01") + F(1, 2**160) < F(1, 2**141)

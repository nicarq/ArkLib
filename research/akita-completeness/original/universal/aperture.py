from fractions import Fraction as F
from math import comb, factorial

assert __debug__

one = comb(64, 31)
two = comb(33, 10)
full = 2**87 // one
p1, p2 = F(484, 1000), F(13, 100)
assert one * full * F(31, 64) >= 2**87 * p1
assert one * (comb(32, 9) - (two - full)) * F(33, 64) >= 2**87 * p2
assert 1 - 2 * F(31 * 33, 64 * 63) * F(one * full, 2**87) < F(51, 100)
assert F(1, 2**63) + F(51, 100) ** 1024 < F(1, 2**62)
scale = 10**12


def power(n):
    k = (2 * n) % 256
    x = F(314159 * min(k, 256 - k), 100000 * 256)
    upper = sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(9))
    return F(1 + int(upper**128 * scale), scale)


def rate(n):
    bound = 1 - p1 - p2 + p1 * power(n) + p2 * power(2 * n)
    return F(1 + int(bound**8 * scale), scale)


atom = F(1, 2**31) * (sum(rate(n) for n in range(256)) / 256) ** 64
assert atom * 8**64 < F(1, 2**170)
assert 4096 * atom * 8**64 < F(1, 2**158)
for t in range(4, 60, 8):
    groups = [
        i for i in range(2560) if 256 * t + 32 <= 6 * i and 6 * i + 6 <= 256 * (t + 1)
    ]
    assert len(groups) >= 36
    if t >= 36:
        assert min(groups) >= 1408
assert 8 * 64 < 2**10 and 18 - 9 - 1 >= 8
assert all(
    (1024 * r + j - 15808) // 128 == 4 + 8 * (r - 16)
    for r in range(16, 30)
    for j in range(48)
)
print("four late rows for all repeated blocks")

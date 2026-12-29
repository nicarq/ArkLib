from fractions import Fraction as F
from math import comb

from interpolation import G1, density
from openingband import Q, c

assert __debug__
prices = []
for i in range(11):
    p = 1 - c[i] / 2
    x = [967, 967, 967, 967, 967, 965, 949, 843, 0, 0, 0][i]
    assert p**10000 * 2**x >= 1
    prices.append(F(x, 10000))
print(prices)
assert sum(prices) * F(7, 8) < F(665, 1000)
assert sum(prices) - min(prices[:8]) < F(675, 1000)
boundary = 0
for t in range(66, 96):
    s = 8 * (256 * t - 16768)
    for j in range(2048):
        d = (s + j) % 11
        if j % 8 < 7 and (j < d or j + 11 - d > 2048):
            boundary += 256 * prices[d]
assert boundary < 30 * 158
print("boundary loss", float(boundary))
for start, N, v, b in [(3344, 4096, 490, 285), (1648, 2048, 410, 160)]:
    a = b + 1 - F(v * (start - 496), N)
    assert a <= -20
    assert (1 + F(1, 2**20)) ** 1000 < 2
    z = F(128 * 1000, 130)
    assert a + v * z / N <= F(255, 2)
    assert 2**127 * F(3, 2) + 1 < 2**128
assert 2 * 71**2 > 100**2
G0 = (
    F(71, 100)
    * 10
    * density
    * (Q - 1)
    * (F(1, 2**265) + 24 * F(1, Q * 2**139))
    / (2**16 - 1)
)
point = G0 + G1 + 4 * comb(12, 2) * F(1, Q**2)
assert point * 2**146 < F(41, 100)
print("point in 2^-146", float(point * 2**146))
for r in [0, 39]:
    L = 30 * (2048 + 112 * 16 + 158 + F(665, 1000) * 6144) + F(675, 1000) * (
        30 * 4096 + 2 * r
    )
    M = F(128 * 30, 1000) + F(13, 100) * 9 * (30 * 4096 + 2 * r)
    margin = 4 * 30 * 4096 - L - M - 32 * r - 16384
    print("r", r, "margin", float(margin))
    assert margin >= 4500

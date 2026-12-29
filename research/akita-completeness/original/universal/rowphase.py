from fractions import Fraction as Q
from math import comb

q = 2**32 - 99
D = 2048
assert __debug__ and pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
assert pow(q, 5, 11) == 1 and q % 11 != 1
assert comb(128, 31) >= 2**98
assert Q(2**32, q) ** D < 2
assert all(
    sorted((256 * b - 16768) % 11 for b in range(i, i + 44))
    == sorted(list(range(11)) * 4)
    for i in [65, 66]
)
start = 128 * D
a = start + 256 * 11
b = a + D * 11
d = b + 2048 * 11
y = d + 256 * 11
h = y + 2048 * 32
v = h + 256 * 32
assert (b, y, h, v) == (140 * D + 768, 152 * D + 1536, 184 * D + 1536, 188 * D + 1536)
calls = {}
for r in range(12):
    left = (64 * r + 2) // 3
    C = range(left, left + 10)
    u = 0
    if r == 6:
        C = range(140, 149)
        assert C.stop * D <= d
        u = (b - C.start * D) * 3 + 255 * 32
    if r == 7:
        C = range(153, 163)
        assert y < C.start * D < C.stop * D <= h and 64 * (r + 1) < 3 * (v // D)
        u = 11 * 256
    if r == 8:
        C = range(182, 188)
        assert 0 < h - C.start * D < 3 * D and h < C.stop * D < v
        u = 4 * 256 + C.stop * D - h
    if r == 9:
        C = range(203, 213)
    assert all(0 <= 3 * c - 64 * r <= 61 for c in C)
    if r in [8, 9]:
        assert 3 * C.start - 64 * r >= 32
    if r <= 5:
        assert 64 * (r + 1) <= 128 * 3
    if r >= 10:
        assert 64 * r >= 195 * 3
    g = 4095 if r == 6 else 2048
    prices = []
    for s in (1, 2):
        k = len(C) * 1024 * s - g
        bits = 3 * k - D - 1 - u - 2048 * s
        assert bits >= 510
        prices.append(bits)
    print(r, C.start, C.stop, g, u, prices)
    calls[r] = sum(Q(3 - s, 2**bits) for s, bits in enumerate(prices, 1))
assert (Q(40, 2**645) + 10 * sum(calls.values())) * Q(1000000002, 10**9) < Q(1, 2**500)

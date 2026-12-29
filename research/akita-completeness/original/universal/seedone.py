from fractions import Fraction as F

from suffix import window

assert __debug__
D = 2048
a = 4 * 511 + 255 + 34 * 128
p = 512 * 64
assert a == 6651 and p == 32768
C = window(66) | set(range(16, 32))
assert len(C) == 224
top = max(sum((8 * (256 * 66 - 16768 + c) + i) % 11 == 10 for c in C) for i in range(8))
assert top <= 22
for t in range(65, 110):
    c = set(range(16, 126)) if t == 109 else window(t)
    if t == 66:
        c = C
    x = 8 * (256 * t - 16768)
    assert all(
        x <= (x + 8 * i) // 11 * 11
        and ((x + 8 * i + 7) // 11 + 1) * 11 <= min(x + 2048, 8 * 11264)
        for i in c
    )
    assert c.isdisjoint(range(129, 141)) and min(c) >= 16
    n = len(c) - (65 if t == 65 else 66 if t == 109 else 109)
    if 66 < t < 109:
        n -= 22
    for s in (1, 2):
        assert 2 * s * (n - 16) * 1024 - s * 32768 >= 24000

anchor = F()
for r in range(128, D + 1):
    m = 16 if r < 256 else 8 if r < 512 else 1
    R = 115 * r - p if m == 1 else (115 * D - p) // m
    bits = max(2 * R, (8 * R - 2 * top * r) // 3) - 64 * r
    assert bits > 13000
    anchor += F(2, 2 ** min(bits, 15000))
assert anchor < F(1, 2**12900)


def band(i):
    ks = [k for k in range(1024) if 512 * i <= 3 * k and 3 * k + 2 < 512 * (i + 1)]
    assert len(ks) == 170
    raw = [26 * 1024 + k - 15808 - 82 * 128 for k in ks]
    assert raw[0] >= 16 * 16 and raw[-1] < 16 * 224
    assert len({x // 2 for x in raw}) <= 86
    assert len({x // 16 for x in raw}) <= 12
    price = 0
    for h in range(32):
        f = (i - 16 * h) % 3
        slack = 2 - f
        price += 64 * slack
        for n in range(17):
            assert 3 * len(range(f, n, 3)) <= n + slack
    return price


slack = max(map(band, range(6)))
assert slack == 2112
assert 82 * 128 + 224 * 16 == 110 * 128
b = a + 4095 + 511 + p
small = high = F()
for r in range(1, 257):
    if r < 64:
        R = 8 * (196 - 110) * r - (b * r // 128)
        bits = 4 * R - 64 * r - 6 * 86 * r
        assert bits >= 780 * r
        small += F(2, 2 ** min(bits, 15000))
    else:
        R = 8 * (208 - 110) * r - b
        bits = 4 * R - 64 * r
        assert bits >= 20000
        high += F(2, 2 ** min(bits, 21000))
assert small < F(1, 2**770) and high < F(1, 2**19900)


def final(d, miss):
    pivots = 170 * 64 - ((p - d + slack) // 3) - a - 127 - 511 - miss
    return 6 * pivots


for d, miss, target in (
    (29300, 0, 10370),
    (28640, 0, 9050),
    (26680, 0, 5100),
    (29300 - 2048, 0, 6250),
    (30700 - 2048, 0, 9050),
):
    bits = final(d, miss)
    print(d, bits, target)
    error = 4 * (F(45 * 3, 2**24000) + anchor + high + (1 + small) / 2**bits)
    assert error < F(1, 2**target)

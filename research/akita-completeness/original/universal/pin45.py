from fractions import Fraction as F
from math import comb, log2

from suffix import window

assert __debug__
d = 29300
a = 6651
D = 2048
q = 2**32 - 99
A = window(66) | set(range(16, 32))
assert len(A) == 224
for t in range(65, 110):
    C = (
        set(range(141, 255)) - {218, 219}
        if t == 65
        else set(range(16, 128))
        if t == 109
        else window(t) | set(range(16, 32))
    )
    x = (256 * t - 16768) * 8
    assert all(
        (x + 8 * c) // 11 * 11 >= max(0, x)
        and ((x + 8 * c + 7) // 11 + 1) * 11 <= min(11264 * 8, x + 2048)
        for c in C
    )
    assert C.isdisjoint({218, 219, 2 * t, 2 * t + 1} | set(range(129, 141)))
    assert len(C) - (65 if t == 65 else 66 if t == 109 else 109) >= (
        46 if t in (65, 109) else 113
    )
    assert max(sum((x + 8 * c + j) % 11 == 10 for c in C) for j in range(8)) <= 22
    for c in C:
        assert all(
            min((x + 8 * c + j) % 11, (x + 8 * c + j + 4) % 11) <= 8 for j in range(4)
        )


def ratio(x, y):
    return (x + y - 1) // y


def margin(t, m=0):
    if t < 128:
        R = 115 * t - (16 * a + d) * t // 2048
    else:
        R = 115 * t - d // (16 // ratio(t, 128) if t < 1024 else 1) - a
    R -= m
    return max(2 * R, (8 * R - 44 * t) // 3) - 32 * (2 * t - 1)


def amount(h):
    return F(1, 2 ** min(h, 320))


def calc():
    b = 46 * 1024 - a - d
    single = F(33, 256) ** b * 2 ** (32 * 1024)
    double = amount(2 * (46 * 2048 - a - d) - 32 * 2048)
    assert single < amount(195)
    print("single", b, log2(single))
    loss = 2 * (2 * single + double)
    z = (16 * a + d) // 2048
    n = 115 - z
    assert n == 49
    rank1 = F(0)
    for k in range(17):
        p = (
            min(
                F(1),
                F(
                    11 * sum(comb(38, 31 - i) * comb(90, i) for i in range(k + 1)),
                    2**98,
                ),
            )
            if k < 16
            else F(1)
        )
        if k == 0:
            price = amount(margin(1))
        else:
            j = max(1, k // 2 * 2)
            c = [1]
            for i in range(j):
                c = [sum(c[max(0, i - 7) : i + 1]) for i in range(len(c) + 7)]
            price = (F(33, 32) ** j * F(max(c), 8**j)) ** n * 2**32
        rank1 += 4 * price * p
    print("rank1", log2(rank1))
    loss += rank1
    loss += 4 * amount((8 * (230 - 2 * (16 * a + d) // 2048)) // 3 - 96)
    for t in range(3, 2049):
        h = margin(t)
        assert h >= 160, (t, h)
        loss += 4 * amount(h)
    for t in range(64, 128):
        R = 115 * t - (a - 17 * 128) * t // 128 - d // 16 - 17 * 128
        h = 2 * R - 32 * (2 * t - 65)
        assert h >= 200, (t, h)
        loss += 8 * amount(h)
    J = 4095 + 32 * 256 + 64
    N = 8 * 136 * 256
    logc = comb(N, J).bit_length()
    print("basis", J, N, logc)
    assert 2 * (113 * 1024 - a - d - J) - 32 * 1024 - logc - 32 * 257 > 220
    assert 2 * (113 * 2048 - a - d - J) - 32 * 2048 - logc - 32 * 257 > 220
    for r in range(1, 257):
        m = min(370 * r, 4095 + 32 * r + 64)
        R = (
            8 * 69 * r - (d + 2 * a) * r // 256
            if r < 64
            else (2 * 8 * 69 * r - (2 * a - 34 * 128) * r // 128 - d - 34 * 128) // 2
            if r < 128
            else 8 * 69 * r - d - a
        )
        assert R >= m, (r, R, m)
        if m < 4095 + 32 * r + 64:
            assert m - 270 * r >= 32 * r + 64, (r, m)
            bits = comb(1088 * r, m).bit_length()
            for t in range(135 * r, 2049):
                h = margin(t, m) - 32 * (r + 1) - bits
                assert h >= 190, (r, t, h)
    print("total", log2(loss * F("2.01") + amount(160)))
    assert loss * F("2.01") + amount(160) < amount(141)


calc()

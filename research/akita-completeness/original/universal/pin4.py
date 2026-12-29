from fractions import Fraction as F

from seedprice import q
from suffix import window

assert __debug__

d_bad = {151, 152} | (set(range(184, 195)) - {191})
a16 = 2558 + 3 * 511 + 255 + 34 * 128
a4 = a16 + 255
d_low = 65000
d_high = 129000
m = 15700
e = a4 - 511
u = a4 + 1


def check_window(i, start):
    C = (window(i) | set(range(start, 32))) - d_bad
    x = (256 * i - 16768) * 8
    assert all(
        (x + 8 * c) // 11 * 11 >= x and ((x + 8 * c + 7) // 11 + 1) * 11 <= x + 2048
        for c in C
    )
    assert C.isdisjoint({218, 219, 2 * i, 2 * i + 1} | set(range(129, 141)) | d_bad)
    assert len(C) - 109 >= 113 - (start - 4)
    if i == 66:
        assert len(C) - 67 == 157 - (start - 4)
    assert max(sum((x + 8 * c + j) % 11 == 10 for c in C) for j in range(8)) <= 22
    assert all(
        min((x + 8 * c + j) % 11, (x + 8 * c + j + 4) % 11) <= 8
        for c in C
        for j in range(4)
    )


def bits(R, t):
    return max(2 * R, (8 * R - 44 * t) // 3) - 64 * t


def common():
    assert (a16, a4, e, u) == (8698, 8953, 8442, 8954)
    for i in range(66, 109):
        for start in (4, 16):
            check_window(i, start)
    assert (
        min(
            len(window(i) - d_bad) - 65 - j
            for j, i in enumerate([65, 109, *range(66, 109)])
        )
        == 26
    )
    assert 2 * (26 * 1024 - a16) - 32 * 1024 > 3000
    assert 4 * (8 * 26 * 128 - a16 - 4095) - 32 * 512 > 35000
    assert 2 * ((211 - 109) * 128 - a16) - 64 * 128 > 500
    assert 144 == 211 - 67
    for t in range(1, 2049):
        if t >= 128:
            assert bits(102 * t - a16, t) > 500
        else:
            loss = (a16 - 2558) * t // 128 + 2558
            assert t < 41 or bits(144 * t - loss, t) >= 454
            if t >= 64:
                loss = ((a16 - 2558 - 2176) * t) // 128 + 2176 + 2558
                assert bits(144 * t - loss, t) > 454
            assert 2 * (101 * (1024 - t) - a16) - 32 * (1024 + 2 * t) > 50000
            assert 2 * (101 * (2048 - t) - a16) - 32 * (2048 + 2 * t) > 50000
    for r in range(29, 257):
        loss = (a16 - 2558 + 4095) * r // 128 + 2558 if r < 64 else a16 + 2047
        assert 4 * (208 * r - loss) - 64 * r >= 2304
        if r == 64:
            assert 4 * (208 * r - loss) - 128 * r + 64 * 32 >= 2600
            assert (
                4 * (208 * r - (a16 - 2558 + 4095) * r // 128 - 2558) - 128 * r >= 2600
            )
        elif r >= 35:
            assert 4 * (208 * r - loss) - 128 * r >= 2600
    assert 256 * 16 * 4 < 2**15
    assert 2**50 * 2**300 < 2**400


def pin():
    assert 33**1000 * 2**2955 <= 256**1000

    def single(t, p, d):
        R = p * (1024 + t) - u - d
        return 2 * R + 955 * max(0, R - (p + 109) * t) // 1000 - 32 * (1024 + 2 * t)

    def raw(t, d):
        return 2 * (113 * (2048 - t) - u - d) - 32 * (2048 + 2 * t)

    d = d_low + m
    assert min(single(0, 113, d), raw(0, d)) > 42050
    d += e
    assert d == 89142
    assert min(single(0, 113, d), raw(0, d)) > 15050
    for t in range(1, 2049):
        if t >= 1024:
            assert single(t - 1024, 115, d) > 15050
        k = 8 // ((t + 255) // 256) if t <= 1024 else 1
        score = bits(
            max(
                115 * t - d // k,
                115 * 512 - d // 4 if t >= 512 else 0,
                115 * 1024 - d // 2 if t >= 1024 else 0,
            )
            - u,
            t,
        )
        if score >= 15050:
            continue
        assert t < 1024 and min(single(t, 113, d), raw(t, d)) > 15050
        if t >= 240:
            assert (
                bits(
                    max(157 * t - d // k, 157 * 256 - d // 8 if t >= 256 else 0) - u, t
                )
                > 15050
            )
    assert 2048 * 44 * 16 * 4 < 2**50
    assert 2 * (31 * 1024 - a16) - 32768 > 10000
    assert (31 * 1024 - a16) * 2955 // 1000 - 32768 > 34000
    assert (
        min(
            len((window(t) | set(range(16, 32))) - d_bad) - 65 - j
            for j, t in enumerate([65, 109])
        )
        >= 31
    )


def counts():
    loss = d_low + 2 * (e - 2558)
    assert (128 - 65) * 2048 - loss >= 2 * (m + 2558)
    assert 8 * 63 * 94 - (loss * 94) // 256 - 2558 >= m
    pairs = (
        1
        + sum(4 * q ** (2 * t) for t in range(1, 94))
        + sum(8 * q ** (2 * t - 64) for t in range(94, 128))
    ) ** 2
    assert pairs < 2**12170
    assert sum(4 * q ** (2 * t) for t in range(240)) < 2**15300
    retained = m - 4096 - 511 - 1 - 2047
    assert retained == 9045
    assert q**1022 * (F(1, 2**42000) + F(2, 2 ** (4 * retained))) < F(1, 2**3400)
    assert 12170 + 15300 + 14 + 14000 < 249 * 170
    assert 15000 - 12170 > 2800


if __name__ == "__main__":
    common()
    pin()
    counts()
    print("seed restriction and low ranks", a16, a4, d_low, d_high)

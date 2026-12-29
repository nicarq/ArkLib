from fractions import Fraction as F

from pin4 import a4, d_bad, d_high, d_low, window

assert __debug__
t = a4 + 511 + 2047
b = a4 - 2558 + 511 + 4095


def columns():
    for i in range(66, 109):
        x = (256 * i - 16768) * 8
        for c in range(4, 254):
            assert (x + 8 * c) // 11 * 11 >= x and (
                (x + 8 * c + 7) // 11 + 1
            ) * 11 <= x + 2048
            assert (
                max(
                    min((x + 8 * c + j) % 11, (x + 8 * c + j + 4) % 11)
                    for j in range(4)
                )
                <= 8
            )
        assert len((window(i) | set(range(4, 32))) - d_bad) >= 222
    for cut, M in [(0, 129000), (32, 92000)]:
        assert (143 - cut) * 1024 - M > 0
        assert ((143 - cut) * 1024 - M) * 2955 // 1000 - 32768 > 4000
        assert 2 * ((143 - cut) * 2048 - M) - 65536 > 4000
    assert 2 * 43 * 3 * 4 < 2**100
    K = {k for k in range(64) if k % 16 < 8}
    assert len(K) == 32
    S = {i + 128 for i in K}
    hits = set()
    for slot in S:
        for base in (55, 82):
            for j in range(16):
                y = base * 128 + 16 * slot + j
                assert 66 * 128 <= y < 109 * 128
                i, k = divmod(15808 + y, 1024)
                assert 23 <= i <= 28
                hits.add(k)
    assert len(hits) == 1024
    touched = set()
    for k in range(1024):
        i = 25 if 704 <= k < 768 else 26
        y = 1024 * i + k - 15808
        assert 82 * 128 <= y < 109 * 128
        pos = (y - 82 * 128) // 16
        if pos >= 4:
            touched.add(pos)
    assert len(touched) == 60 and 60 * 8 == 480
    for i in range(6):
        loss = 0
        for j in range(32):
            start = 512 * i + 16 * j
            g = (start + 15) % 3
            loss += g
            for n in range(17):
                assert (
                    3 * sum(k % 3 == 0 for k in range(start + 16 - n, start + 16))
                    >= n - g
                )
        assert loss <= 33


def H(d, cut=0):
    return min(12, (d + 2048 * (65 + 4 + cut)) // 32768)


def sketch():
    m = 13836
    assert (153 * 1024 - d_high) // 2 >= m
    assert (153 * 512 - d_high + 82000) // 2 >= m
    assert 2 * (113 * 1024 - 82000 - m) - 32768 > 6000
    assert 2 * (113 * 2048 - d_high - m) - 65536 > 6000
    assert m - t == 2325


def rank(d, r):
    return 880 * r - ((d + 2 * b) * r) // 256 - 2558


def bounds():
    P = 6 * 512 * 128
    assert (
        min(
            min(92000, d - 65536) - 4096 - 2112 * H(d) - 3 * (t + 511)
            for d in range(d_high, P + 1)
        )
        >= 6406
    )

    def low(d):
        return d - 4096 - 2112 * H(d) - 3 * t

    assert min(low(d) for d in range(d_low, d_high + 1)) >= 13699
    assert (
        min(
            max(4 * rank(d, r), low(d) - 1440 * r) - 64 * r
            for d in range(d_low, d_high + 1)
            for r in range(1, 64)
        )
        >= 4320
    )
    for r in range(64, 257):
        assert 4 * rank(d_high, min(128, r)) - 64 * r >= 6200
        if r < 128:
            assert max(4 * rank(d_high, r - 64), 4 * 2325) - 64 * (r - 32) >= 6200
    assert 6406 - 32 * (40 + 68) > 2800
    assert 4320 - 32 * (40 + 28) == 2144
    assert 32 * (256 * 8 + 2) * F(1, 2**2144) + F(64, 2**2280) < F(1, 2**2100)


if __name__ == "__main__":
    columns()
    sketch()
    bounds()
    print("high seed bounds", d_low, d_high)

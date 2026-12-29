from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
n = 2048


def unit(b, c):
    assert 0 <= b < 1024 and 0 <= c < 2560
    pos = (b * 512 + c // 5) * n
    x = 128 ** (c % 5)
    assert pos < 2**30 and x <= q // 2
    y = x
    digits = []
    for _ in range(5):
        digits.append((y + 64) % 128 - 64)
        y = (y + 64) // 128
    assert digits == [int(i == c % 5) for i in range(5)]
    return pos


def check():
    for columns in ([640], [640] * 1024, range(1024), range(640, 1664)):
        assert len({unit(b, c) for b, c in enumerate(columns)}) == len(columns)
    radius = 1024 * 2
    assert -149796 <= -radius and radius <= 112347
    raw = 2560 * 6 + 1024 * 256 * 11 // n
    end = raw + 1024 * 11
    assert (raw, end) == (16768, 28032)
    assert raw + 11 <= 66 * 256 and 109 * 256 <= end
    assert (11 * 256) // 11 == 256
    assert all(raw < 256 * t and 256 * (t + 1) <= end for t in range(66, 109))
    raw2 = (256 * n * 3 + 110 * 512 * 8) // 128
    assert raw2 == 15808
    assert all(
        raw2 + 128 * 66 <= 1024 * b and 1024 * (b + 1) <= raw2 + 128 * 109
        for b in range(24, 29)
    )
    assert 11 * 128 % 512 == 384 and 3 * 11 * 128 % 512 == 128
    assert 10 * 1024 * 128 // n == 640
    assert (33**2) * 2 < q
    x = 1 - F(15, 10**10) - F(47198061, 10**10)
    assert x > F(995, 1000)
    assert x - 2 * F(1, q**128) > F(99, 100)
    print("Root examples, interior rows, paired shifts and probability floor checked")


if __name__ == "__main__":
    check()

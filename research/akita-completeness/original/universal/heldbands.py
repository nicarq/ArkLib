from fractions import Fraction as Q

assert __debug__
MOD = 2**32 - 99


def geometry():
    assert 1024 * 4 < MOD
    assert 2 * 32**2 < MOD
    assert 2 * 15**2 < MOD
    for i in range(16, 23):
        j = 1024 * i - 15808
        assert j == (8 * (i - 16) + 4) * 128 + 64
        assert (j + 1023) // 128 <= 60
        assert j % 8 == 0
    for i in (12, 13):
        assert (i + 1) * 1024 - 12288 <= 64 * 32


def projections():
    for d in (1024, 1791):
        both = 4 * (d + 4096 + 128) + 4096
        pure = 8 * (d + 2048 - 512 + 128) + 2048
        assert 2 ** (both + 1536) < MOD**1024
        assert 2 ** (pure + 1536) < MOD**1024
    assert 2 ** (8 * 1792 + 4 * 4096 + 8 * 512 + 4096 * 4 + 6000) < MOD**1792
    assert 2**8 < MOD
    assert Q(3, 2**1536) < Q(1, 2**1534)


def margins():
    total_fixed = 1 + 65 + 65**2
    raw = 8**4
    opening = 3**4
    tv = total_fixed * raw * opening * 3**4 * Q(1, 2**1534)
    outer = 6 * 7 * 3 * 2 * Q(1, MOD**960)
    print("prefix", tv.numerator.bit_length() - tv.denominator.bit_length() + 1)
    assert tv + outer < Q(1, 2**1490)


if __name__ == "__main__":
    geometry()
    projections()
    margins()

from fractions import Fraction as F

from diagonal import digit_bound

assert __debug__


def verify():
    digit_bound()
    for t in range(68, 109):
        a = (256 * t - 16768) * 8
        assert (a + 2048) // 11 - (a + 10) // 11 >= 185
        assert (256 * t + 255 - 16768) // 11 - (256 * t - 16768) // 11 + 1 <= 25
    for r in range(24, 29):
        for h in range(1, 30 - r):
            a = 256 * (4 + 8 * (r - 16)) - 16768
            n = ((a + 256 * (8 * h + 1) - 1) // 11) - a // 11 + 1
            assert n <= [0, 211, 397, 583, 769, 955][h]
    assert F(6277 * 185 * 256, 4000) - 65536 > 8783
    assert 41 * 2 ** (-483) < 2 ** (-477)
    for h in range(1, 6):
        for k in range(1, 42):
            if 8300 * k >= 20480 * h + 550:
                d = (8300 * k - 20480 * h - 550) // 32
                assert 8300 * k - 32 * d - 41 - 20480 * h >= 509
            else:
                assert 8300 * k - 41 >= 509
    assert 8300 * 18 - 2 * 32768 - 41 - 20480 * 4 >= 509
    assert 8300 * 17 - 32768 - 41 - 20480 * 4 >= 509
    assert 8300 * 10 - 41 - 20480 * 4 >= 509
    assert 8300 * 8 - 41 - 20480 * 3 >= 509
    assert F(1, 2**477) + F(1, 2**509) + F(5, 2**12000) < F(1, 2**476)
    print("active supports below 2^-476")


if __name__ == "__main__":
    verify()

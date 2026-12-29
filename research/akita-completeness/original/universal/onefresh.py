from fractions import Fraction as F

assert __debug__
q = 2**32 - 99


def verify():
    assert 2 * 30**2 < q
    c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
    assert (q * F(2**32, q) ** 4 * c**8) ** 1000 * 2**4657 < 1
    assert F(4657 * 2048, 4000) - 2048 >= 336
    assert 2 * 99 * 25 * 2048 < 2**32
    assert (16 * (1024 * 7 - 128) - 512 * 7) // 3 - 32768 >= 3500
    assert 64 * (F(1, 2**336) + F(1, 2**343) + F(1, 2**18000)) < F(1, 2**329)
    for r in range(23, 29):
        first = 4 + 8 * (r - 16)
        for t in range(max(66, first + 1), first + 8):
            assert (15808 + 128 * t) // 1024 == (15808 + 128 * t + 127) // 1024 == r
            assert (15808 + 128 * t) % 16 == 0
            assert (256 * (t + 1) - 16769) // 11 - (256 * t - 16768) // 11 + 1 <= 25
    print("one complete donor, joint discard below 2^-329")


if __name__ == "__main__":
    verify()

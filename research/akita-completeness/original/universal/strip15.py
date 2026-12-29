from fractions import Fraction as F

from suffixrows import q, rho

assert __debug__


def price(d, h, e):
    return (
        10
        * (2 * q**64 * 2 ** (4 * d + 8 * e) + q**128 * 2 ** (4 * d + 4 * e))
        * F(1, q**h)
    )


def main():
    assert 15808 - 15 * 1024 == 28 * 16
    assert 32 * 16 - 28 * 16 == 64
    assert (64 - 32) * 16 == 64 + 128 * 3 + 64
    assert 2047 + 9 * 511 == 6646
    for s in range(2, 11):
        d = 1024 * s
        assert price(d, 1024 + d // 2, 6646) < F(1, 2**2000)
        assert price(d, d // 2, 2047 + 511) < F(1, 2**2000)
    assert rho**1280 < F(1001, 1000)
    print("row 15, all ten images, price <2^-2000")


if __name__ == "__main__":
    main()

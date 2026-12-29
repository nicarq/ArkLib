from fractions import Fraction as F

from suffixrows import D, q, rho

assert __debug__


def main():
    assert 29 * 1024 + 64 == 15808 + 109 * 128
    assert 64 // 16 == 4 and 192 // 16 == 12
    assert 16768 + 11 * 1024 == 109 * 256 + 128
    assert 16768 + 11 * 1023 >= 109 * 256 + 32
    assert 16768 + 11 * 1023 + 11 <= 109 * 256 + 128
    cut = 200
    dim = D - cut + 1
    d = 2047 + 9 * 511
    err = F(8**D, q**cut - 1)
    high = 12 * q**64 * F(2 ** (8 * d), q**dim)
    assert err + high + F(1, 2**220) < F(1, 2**219)
    assert err + high < F(1, 2**255)
    assert D == 2048 and rho**D < 2
    assert rho ** (6 * 128) < F(1001, 1000)
    print("T1[109] rank at least", dim, "row 29 on all six high bands <2^-255")


if __name__ == "__main__":
    main()

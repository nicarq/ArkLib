from fractions import Fraction as F

from suffixrows import D, eta, q, rho

assert __debug__


def main():
    assert 190 * D + 256 + 32 * 128 == 192 * D + 256
    assert 192 * D + 256 + 32 * 128 == 194 * D + 256
    assert 194 * D + 256 + 22 * 64 < 195 * D
    assert 3 * 194 - 9 * 64 == 6 and 3 * 195 - 9 * 64 == 9
    assert 4096 // D == 2 and 256 * 32 // D == 4
    assert 192 * D + 256 == 190 * D + 256 + 128 * 32
    assert (q - 1) % 4 == 0
    assert rho**512 < 2
    failure = F(1, q**D) + F(80 * 2 * 2, 2 ** (6 * (128 - 79)))
    for k, d in ((1, 512), (2, 2304)):
        v = 2 * (
            2 * F(q**64, 2 ** (56 * k * 64 - d)) + F(q**128, 2 ** (56 * k * 128 - d))
        )
        m = 4 * F(q**64 * 4**d, 2 ** (23 * 256 * k))
        assert v + m < F(1, 2**1000)
        failure += v + m
    p = rho**128 * sum(F(1, 2 ** (64 * l) * q ** (63 - l)) for l in range(64))
    assert p < F(2, q**63)
    assert 128 - 80 + 9 == 57
    assert (1 + 20 * q**57) * p < F(1, 2**186)
    assert eta * (failure + (1 + 20 * q**57) * p) < F(1, 2**185)
    print("row 9, ten products joint mass <2^-185")


if __name__ == "__main__":
    main()

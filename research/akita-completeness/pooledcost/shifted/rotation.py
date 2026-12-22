from fractions import Fraction as F

from multipliers import Q, cover
from pairs import PENALTY


def dimensions(b, delta, omitted):
    protected, products, a, d = {
        6: (64, 0, 1, 0),
        7: (96, 0, 0, 1),
        15: (96, 10, 1, 1),
        29: (34, 0, 1, 1),
    }[b]
    n = 1408 - protected - 11 * omitted
    s = 2 * n - 2048 + delta - products
    cost = a * (2047 + 255 * n) + d * 256 * 511
    r = 4 * s - cost // 256
    assert 256 * r >= 1024 * s - cost > 256 * (r - 1)
    return s, r, 2047 * a + 511 * d


def loss(b, cap):
    projective = (Q**8 - 1) // (Q - 1)
    largest = F(0)
    minimum = 4096
    for delta in range(cap + 1):
        for k in range(delta // 2 + 1):
            s, r, d = dimensions(b, delta, k)
            minimum = min(minimum, r)
            cutoff = (8 * s - d) // 2
            assert 2 * cutoff <= 8 * s - d and r > 0
            common = (
                2
                * projective
                * PENALTY ** (4 * (delta - 2 * k))
                * (F(1, 4**r) + F(Q + 1, 4**cutoff))
            )
            largest = max(largest, common)
    s, _, d = dimensions(b, cap, cap)
    split = F(4 * Q**16, 4 ** (8 * s - d))
    ratio = F(Q**16, 4 ** (4 * s))
    assert 0 < ratio < 1
    higher = 4 * 4**d * ratio**2 / (1 - ratio)
    return s, minimum, largest + split + higher


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert Q % 8 == 5 and pow(2, 32) - 99 == Q
    print("block, deficit cap, dimension, rank, raw failure exponent")
    for b in (6, 7, 15, 29):
        for cap in (5, 8):
            s, r, value = loss(b, cap)
            e = (value.denominator // value.numerator).bit_length() - 1
            assert value * 2**e < 1 and e >= (160 if cap == 5 else 28)
            print(b, cap, s, r, e)
    print("opening estimates after full substitution")
    for cap in (5, 8):
        k = 2 * (11774 + 764 + 1024 * cap) // 192 + 1
        assert k * 192 > 2 * (11774 + 764 + 1024 * cap)
        target = 108 if cap == 5 else 102
        assert cover([r for r in range(96, 109) if r != 98], k) >= target
        assert 3 * F(1, 2**target) + F(480, Q**16) < F(1, 2 ** (target - 2))


if __name__ == "__main__":
    main()

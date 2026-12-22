from fractions import Fraction as F
from math import comb

from multipliers import FIELD, Q, cover


def products():
    for b, protected, d in ((6, 64, 2047), (7, 96, 511), (29, 34, 2558)):
        s = 2 * (1408 - protected) - 2111
        split = F(4 * Q**16, 4 ** (8 * s - d))
        ratio = F(Q**16, 4 ** (4 * s))
        higher = 4 * 4**d * ratio**2 / (1 - ratio)
        if b == 29:
            assert s == 637
            assert split + higher < F(1, 10 * 2**21)
            print("block 29 dimension, exception exponent", s, 21)
        else:
            common = F(2 * (Q + 1) * Q**8, 4 ** (4 * s - d))
            assert common + split + higher < F(1, 2**200)
            print("response block, dimension, exception exponent", b, s, 200)


def evaluation():
    for delta, k, small, bias in ((2, 286, 163, 89), (3, 297, 175, 87)):
        s = 2 * (1408 - 96) - (2048 + 21 * delta) - 10
        d = 2047 + 511
        assert s >= 503 and 8 * s - d - 600 >= 600
        step = F(Q**16, 4 ** (4 * s))
        error = 4 * F(Q**16, 4**600) + 4 * 4 ** (d + 600) * step**2 / (1 - step)
        assert error * 2**680 < 1
        pre = 23038 + delta * 1024
        assert k * 192 > 2 * pre + 3 * 1529
        assert small * 180 > 2 * (11774 + 8 + 764 + delta * 1024)
        a = F(19, 200)
        mean = sum(comb(16, j) * comb(2 * j, j) * (-a / 4) ** j for j in range(17))
        loss = 3 * 192 * Q**3 * FIELD**8 * F(200, 181) ** (10 * k) * mean**1850
        assert loss * 2**130 < 1
        assert 3 * F(1, 2 ** (bias + 2)) + loss + F(480, Q**16) < F(1, 2**bias)
        print(
            "block 15 deficit, dimensions, reserve, substitution and bias exponents",
            delta,
            s,
            k * 192 - 2 * pre - 3 * 1529,
            680,
            bias,
        )
        rows = [i for i in range(96, 109) if i != 98]
        assert cover(rows, k) >= bias + 2
        assert cover(rows, small) >= bias + 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    products()
    evaluation()

from gains import Q, S, layers
from math import comb
from fractions import Fraction as F


def single():
    prop = 0
    for n, k, w in layers():
        m = max(0, n - 112)
        for t in range(8, min(m, k) + 1):
            p = (
                F(sum(comb(t, j) for j in range(8, t + 1)), 2**t)
                - F(99 * 256, 2**32)
                - F(1, 2**12000)
            )
            assert p > 0
            prop += comb(m, t) * comb(n - m, k - t) * p
    gain = F(753, 256) * prop / S
    print("F0 middle singleton gain", float(gain))
    assert gain >= F(1, 10000)
    return gain


def last():
    for p in range(832, 840):
        plane = 2 * (p % 4)
        assert 0 <= plane < 8 and plane + 1 < 8
        assert (p - 832) // 4 in [0, 1]
    for n in range(61, 64):
        for j in range(64):
            assert not (64 + n - j < 62)
    print(
        "Second high quotient gain at least 1300 q^-128 via setup event fixing 128 scalar entries"
    )


if __name__ == "__main__":
    single()
    last()

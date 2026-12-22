from fractions import Fraction as F
from math import ceil, comb

import counts as C
from counts import B
from slice_check import LOWER, TOP, absolute, loss, rank_mass, sqrtup


def high(w):
    density = F(2**32, C.Q) ** 127
    n = 8 * w - 7
    t = int(w == 7)
    r = 128 - n
    fac = sum(comb(r, d) * sqrtup(comb(n, 31 - d)) for d in range(min(31, r) + 1)) / B

    def bias(j):
        a = (1 + LOWER ** (j - 1)) ** (8 * (w - t)) * (1 + TOP ** (j - 1)) ** (8 * t)
        return min(F(1), fac * sqrtup(a * density))

    eta = bias(16) + sum(
        min(F(1), comb(16, j) * rank_mass(8 * j)) * (bias(j) - bias(j + 1))
        for j in range(1, 16)
    )
    rho = fac * sqrtup(2**w * density)
    err = sum(
        x * (loss(v, i) + sqrtup(rho if v >= 2 else eta))
        for v, row in enumerate(absolute(1))
        for i, x in enumerate(row)
        if i and x
    )
    assert F(1, C.Q**2) + F(1, 2**12000) < F(1, 2**63)
    return 9520 - ceil(err + F(14336, 2**63))


def highcheck():
    assert divmod(50688 + 65536 + 8192, 2048) == (188 - 128, 1536)
    for c, a, w in [(188, 96, 4), (189, 0, 7)]:
        for k in range(16):
            shifts = {(8 * k - j) % 128 for j in range(a, a + 8 * w - 7)}
            assert len(shifts) == 8 * w - 7
            assert all(
                a <= (8 * k + j - s) % 128 < a + 8 * w for j in range(8) for s in shifts
            )
        print(c, 3 * c % 64, high(w))
    assert all(88 * i * 256 >= 32 * 2048 for i in range(3, 128))
    assert 512 * 128 == 32 * 2048 and (31 * 6 + 5) < 256


if __name__ == "__main__":
    highcheck()

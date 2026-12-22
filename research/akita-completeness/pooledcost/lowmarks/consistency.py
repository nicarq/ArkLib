from fractions import Fraction as F
from math import ceil, comb, floor, isqrt

import counts as C
from binary import pivot
from counts import B
from marks import floor_gain, partial


def q1():
    for t in range(81):
        for m in range(min(t, 10) + 1):
            assert 80 * floor_gain(t - m, 0, m) >= 6990 * t
    assert 6990 <= sum(
        224 * partial(n, k, 0, 0, max(0, 11 - 128 + n)) for n, k in C.L
    ) // (B * C.S)
    rho = F(2**32, C.Q) ** 256
    error = F(isqrt(ceil(rho * F(10**24, 4**15))) + 1, 10**12)
    assert error**2 >= rho * F(1, 4**15)
    a = F(0)
    for i in list(range(64)) + list(range(64, 128, 4)):
        n = 127 - i
        assert i + 1 + n == 128
        p = max(F(comb(i + 1, 31 - d), 2**d * B) for d in range(min(31, n) + 1))
        a += min(p + error, 1)
        if i >= 64:
            print(i, "mask probability", float(p))
    e = F(2**28, C.Q) + F(11, C.Q**4)
    val = 6990 * (1 - 2 * e) * (80 - a) / 80
    assert 80 - (1 - 2 * e) * (80 - a) <= F(10844, 1000)
    assert val >= 6042
    print(
        "error",
        float(error),
        "residual count",
        float(a),
        "gain",
        float(val),
        floor(val),
    )
    atom = rho * F(1, 8**15) + pivot(32)
    assert F(2**32, C.Q) ** 16 * F(1, 8**15) + pivot(32) < F(61, 10**6)
    print("singleton loss", float(atom))


if __name__ == "__main__":
    q1()

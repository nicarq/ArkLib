from bisect import bisect_left
from fractions import Fraction as F
from math import comb
from pathlib import Path

import joint40
import orderprice
import threeactive
from productfloor import _histogram

assert __debug__


def _energy():
    t = sum(count for power, count in _histogram(1) if 30304 <= power < 30720)
    assert t * 2**38 > 16**640
    assert 28672 + 8280 + 4815 >= 41760
    assert 28672 * 2 + 14336 == 71680
    assert 72000 == 41696 + 30304
    assert 41760 - 41696 == 64 and 71680 - 41696 == 29984
    cert = F(919, 1000 * 2**52) * F(64, 29984 * 2**38)
    assert cert > F(1, 2**99)
    assert F(25792, 10000 * 2**136) * 2**99 < F(1, 2**35)
    print("single-column mass times 2^99, millionths >", cert * 2**99 * 10**6 // 1)


def _linear():
    i = 1441
    t = 50 * i - 49
    assert t == 72001
    old = orderprice.U
    refined = threeactive.C
    assert old[i] - old[i - 1] == 57242317
    assert refined[i] - refined[i - 1] == 73481072
    assert 57242317 * 2**14 > 512 * 10**9
    for d, s, h, c in orderprice.ROWS:
        q = orderprice.tails(10)[t - h]
        assert orderprice.choice(q, 80 // d, s, c)[-2:] == (1, 0)
    u = 50 * bisect_left(old, refined[i - 1] + 1) - 49
    assert u == 69201
    for h, c, d in ((1024, 154, 1), (448, 141, 4)):
        q = max(orderprice.tails(10)[t - h], orderprice.tails(9)[u - h])
        assert orderprice.choice(q, 80 // d, 3, c)[-2:] == (1, 0)
    print("unit slopes at", t, len(orderprice.ROWS), "ordinary, 2 active")


def _quadratic():
    path = Path(joint40.__file__).resolve().parents[1] / "l3/fourier.txt"
    _, polys, reference = joint40.verify(path)
    p, den = polys[10]
    z = 2 * (65000 - 49184)
    assert len(p) == 21
    assert (
        min(
            sum(p[i] * comb(i, k) * z ** (i - k) for i in range(k, 21))
            for k in range(21)
        )
        > 0
    )
    assert 28672 + 8280 + 6 * 4815 >= 65800
    anchor = 2 * (65800 - 49184)
    a = sum(v * anchor**i for i, v in enumerate(p))
    b = 4 * sum(i * p[i] * anchor ** (i - 1) for i in range(1, 21))
    assert a > 0 and b > 0 and den > 0
    assert a < 800 * b
    assert a * a * 2**69 > den**2
    assert a * (a + (12 * 14336 - 65800) * b) <= den**2
    assert F(925, 1000 * 2**52) * F(199, 200 * 2**69) > F(1, 2**122) > 32 * reference
    print("clipped local polynomial charge > 2^-122")


if __name__ == "__main__":
    _energy()
    _linear()
    _quadratic()

from fractions import Fraction as Q
from functools import cache
from math import log2

import m5 as mm
import shift as sh
from propagate import ONE, exp2up, up
from separate import TABLE, UNIT, masses
from tiles import TABLE as plain
from tiles import quantile, square_cdf

assert __debug__
A = 10
B = Q(90, 100)
F = 10**9


def high(y, x):
    p = int(F * (log2(y) - log2(x)))
    offset = max(1, 2 + p // F)
    while y * exp2up(offset - Q(p, F)) > (x * ONE << offset):
        p += 1
    return p


@cache
def base(n):
    c = masses(n)
    md = c.index(max(c))
    l = [
        0 if i < md else max(0, round(UNIT * (512 * n - log2(h) - 10) / A))
        for i, h in enumerate(c)
    ]
    assert l == sorted(l)
    b = high(sum(h * exp2up(Q(A * t, UNIT)) for h, t in zip(c, l)), ONE << (512 * n))
    out = []
    assert len(TABLE) >= 2000 + len(l)
    for k in range(2000):
        out.append(max(x - y for x, y in zip(TABLE[k : k + len(l)], l)))
    assert out == sorted(out) and min(out) >= 0
    return b, out


def img():
    s = 0
    for n in (4, 5):
        for i in range(3):
            lim = up(quantile(i) + 14336 * 7 + 224, 50)
            assert (
                max(plain[j] - TABLE[j + 60 * (n - i)] for j in range(lim + 1)) <= 50000
            )
        h = base(n)[0]
        print("image", n, h / F)
        s += h * (160 if n == 4 else 352)
    p = square_cdf(1)[2999]
    print("pad", log2(p) - 512)
    assert p * (1 << 17) < 1 << 512
    return (Q(7 * 141, 512) + Q(s, 512 * F)) / A


@cache
def target():
    return 512 * B * (Q(97495, 100000) - img())


def verify():
    mm.certify()
    assert sh.DELTA == 50 and UNIT == 10**9
    bit = lambda b: Q(1, 1 << b)
    h = Q(101, 100)
    g = Q(1001, 1000)
    assert (1 - bit(17)) ** 2400 * g**-1 > Q(100, 103)
    assert (1 + bit(24)) ** 160 * Q(2**32, 2**32 - 99) ** 640 < g
    assert h * h * g < Q(103, 100)
    e = (
        bit(173)
        + 2 * bit(182)
        + Q(103, 100)
        * (bit(141) * 2 + bit(148) + 1025 * bit(160) + 64 * bit(151) + 512 * bit(162))
        + Q(39, 40) ** 4096
    )
    assert e < bit(139)
    print(
        "response boundary",
        target() - 141,
        float(target() - 141),
        "exception /2^-139",
        float(e * 2**139),
    )

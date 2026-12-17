from fractions import Fraction as F
from pathlib import Path
from math import comb
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "frequency"))
from verify import (CUTOFF, FULL, IMAGE, MASS, MIXED, Q, combined, levels,
                    prices, square_cdf, tail)


def check():
    transfer = F(1009, 1000)
    extra = 2*F(44, 2**98)+6*F(44, 2**129)+8*F(1, 2**130)
    old = levels()[-1]+F(9, 2**19450)+F(1, 2**2030)+F(1, 2**4085)
    assert transfer*(old+extra) < F(1, 2**91)
    assert 9*10+8*3+6*2 == 126
    assert 9*427000+8*139000+6*96000 == 5531000
    a = tail(10, 427000, 207, 95)
    b = tail(3, 139000, 378, 98)
    c = tail(2, 96000, 453, 95)
    assert transfer*(old+extra+9*a+8*b+6*c) < F(1, 2**90)
    assert transfer*(old+extra+F(15, 2**95)+F(8, 2**98)) < F(1, 2**90)
    assert transfer*(extra+2*b+6*c) < F(1, 2**90)
    print("126 images, 5531000 energy, joint tail below 2^-90")
    assert IMAGE+CUTOFF == 7616
    one = 1-F(square_cdf(1)[7616], MASS)
    covered = set(range(12, 14)) | set(range(16, 29)) | set(range(6)) | {10, 11}
    assert len(covered) == 23
    assert covered <= set(FULL.plan.blocks)
    assert covered & set(MIXED.plan.blocks) == covered-set(range(6))
    assert FULL.plan.exponent == MIXED.plan.exponent == 34
    fees = F(23+17, 2**34)
    risk = transfer*(old+extra+F(Q, Q-99*1280)*(1008*one+fees))
    assert risk < F(12100, 10**12)
    print("image charges, joint exception below 12100/10^12")
    ((_, low, images, cutoff, r), (_, other, more, same, s)), previous = combined()
    assert previous[-1] == 896324 and cutoff == same
    u = low+images+other+more-cutoff+old+extra
    ratio = 8*comb(2**23, 3)*F(Q, 2**64)**3
    total = transfer*(4*u+ratio)+sum(prices())+max(r, s)
    assert total < F(896324, 10**12)
    print("both plans, additive term below 896324/10^12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the estimates.")
    check()

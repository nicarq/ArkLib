from fractions import Fraction as F
from math import comb

Q = 2**32-99
NEW = F(1, 2**30)
SIZES = ((9, 9), (12, 12), (15, 12), (18, 15), (21, 17), (24, 17))


def binary_bits(e, rows):
    rank = 768
    return min((rank-128)*31999//1000-e-2048*rows-2,
               (rank-64)*31999//1000-2*(e+1024*rows)-3)-1


def entropy_bits(d, h):
    span = 2048*(53+d)
    one = (2048*h-511-768)*31999//1000
    two = (4096*h-511-768)*31999//1000
    return one-8*(span//2+511), one-4*(span+511), two-8*(span+511)


def check():
    assert Q**1000 > 2**31999
    trials = 2*(4*24*comb(26, 2)+6*comb(8, 2))
    early = F(trials*9**64, 2**256)
    assert early < F(1, 2**37)
    assert 2**128 < 9**64 < 2**203
    print("two-mask labels and upper loss exponent", trials, -37)
    late = F(8**10, Q)**256
    assert 2*4*45*late < F(1, 2**503)
    subsets = sum(comb(41, i) for i in range(1, 7))
    mixed = 6*subsets*(2*6*late+F(1, Q**(2048-511)))
    assert mixed < F(1, 2**483)
    print("late and mixed exponents, tuple ceiling", -503, -483, subsets)
    groups = 8*8*10
    assert 2*99*(8*8*2048) < 2**32
    rate = F(Q**48, 8**groups)
    assert 2*rate/(1-rate) < F(1, 2**382)
    assert F(Q**48, 8**(6*8*10)) > 1
    print("compression layer count and upper loss exponent", groups, -382)
    for d, h in SIZES:
        bits = entropy_bits(d, h)
        assert min(bits) > 20000
        print("modified rows, entropy count, B1 exponents", d, h, *(-b for b in bits))
    assert min(entropy_bits(9, 8)) < 0
    e = 511+255+2047+5*511
    assert e == 5368 and binary_bits(e, 5) > 1540
    assert binary_bits(e, 6) < 0
    print("scalar observations, both and single budgets, list exponent",
          e, e+5*2048, e+5*1024, -binary_bits(e, 5))
    loss = F(1, 2**41)+early+sum(F(1, 2**b) for b in (503, 483, 382, 20000, 1540))
    assert F(1009, 1000)*loss < NEW
    print("new failures after selection below 2^-30")
    print("failed controls with six auxiliary residues, eight entropy rows, six unpreserved rows")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()

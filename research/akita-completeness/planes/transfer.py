from fractions import Fraction as F
from pathlib import Path
import sys

from bands import fits
from upper import high_digits

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"coincident"))
from activation import costs, verify_fees, repeated, slope
from addresses import list_risk, tail, Q, TRANSFER


def thresholds():
    assert 1024*64*51 < Q//2 and Q % 8 == 5 and 2*7**2 < Q
    for n, space, direct, two, b in [(728, 102, 18, 836, 22), (781, 116, 22, 956, 26)]:
        cap = verify_fees(n, b, costs(n, b))
        assert sum(costs(n-1, b).values()) >= 41*(n-1)
        assert repeated(space, b) and not repeated(space-2, b)
        assert slope(direct, b) and not slope(direct-1, b)
        assert fits(two, b) and not fits(two-1, b)
        print("bits", b, "polynomials", n, "capacity", cap, "signs", 41*n,
              "dimension 64", space, "monomial", direct, "two digits", two)


def transfer():
    high = list_risk(1, 6, 9*511, 2048, 0)
    low = list_risk(1, 4, 9*511+255, 2048, 8192)
    assert 9*high < F(1, 2**2100)
    assert low+9*high < F(1, 2**78)
    for n in range(5, 9):
        limit = 2*(n-5)
        assert 10*list_risk(1, limit, 4599, 256*n, 0) < F(1, 2**2100)
        assert list_risk(1, limit+1, 4599, 256*n, 0) > 1
    for ordinary, m in ((4599, 6), (6646, 2)):
        assert list_risk(1, m, ordinary, 2048, 0) < high*2
        assert 10*list_risk(1, m, ordinary, 2048, 0) < F(1, 2**2100)
        assert list_risk(1, m-2, ordinary+255, 2048, 8192)+9*high < F(1, 2**78)
        assert list_risk(1, m+1, ordinary, 2048, 0) > 1
        assert list_risk(1, m-1, ordinary+255, 2048, 8192) > 1
    assert fits(1016, 28) and not fits(1015, 28)
    pair = list_risk(1, 0, 511, 256, 0)
    assert pair < F(1, 2**2051)
    moment = tail(10, 427000, 207, 95)
    assert F(1, 2**90) + TRANSFER*(moment+F(1, 2**128)+10*pair) < F(1, 2**89)
    print("matched blocks, ten projections, joint 136-image energy tail below 2^-89")
    for tests, b, bits, ppb in [(2, 22, 20, 482), (20, 26, 21, 301), (20, 28, 23, 76),
                                (20, 41, 36, 1), (20, 128, 77, 1)]:
        extra = TRANSFER*(F(tests, 2**b)+F(1, 2**78))
        assert extra < F(ppb, 10**9)
        assert extra+TRANSFER*moment+F(1, 2**90) < F(1, 2**bits)
        for old, fee, new in ((61, 2417060, 64), (110, 3294148, 114), (110, 2732329, 114)):
            assert F(old, 10**6)+extra+F(fee, 10**12) < F(new, 10**6)
        print("tests", tests, "bits", b, "added ppb below", ppb, "energy tail below 2^-"+str(bits))
    high_cost = F(*high_digits())
    for b, bits, ppb in [(26, 21, 306), (28, 23, 81)]:
        extra = TRANSFER*(F(20, 2**b)+F(1, 2**78)+high_cost)
        assert extra < F(ppb, 10**9) < F(482, 10**9)
        assert extra+TRANSFER*moment+F(1, 2**90) < F(1, 2**bits)
        print("rank five, bits", b, "added ppb below", ppb, "energy tail below 2^-"+str(bits))
    print("block 15 stays within 64 and 114 ppm for the respective partitions")


if __name__ == "__main__":
    thresholds()
    transfer()

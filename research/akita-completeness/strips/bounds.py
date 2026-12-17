from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, tail, head, linear_step, list_risk


def under(value, bits):
    assert 0 < value < F(1, 2**bits), bits


def report():
    assert Q == 2**32-99 and (Q+8**10-1)//8**10 == 4
    coin = F(7, 8)
    density = F(2**32, Q)**2048
    assert 80-263//8 == 48 and 15+2*248 == 511
    rank = comb(17,3)*coin**((256-14)*3)
    zero = coin**(256*3)
    common = 2**262*coin**((256-(262-56+1))*(48-3))
    for name, charge, bits in [("rank below 15", rank, 130), ("three zero forms", zero, 147),
                               ("common divisor or degree deficit", common, 162)]:
        under(charge, bits)
        print(name, "under 2^-"+str(bits), "on the independent low-digit grid")
    analytic = density*(rank+zero+common)
    under(analytic, 130)
    print("sign event under 2^-130 after lifting to centered words")
    dimension = 511+16*55
    assert dimension == 1391
    polynomials = sum(Q**i for i in range(56))
    assert polynomials < Q**56
    per_row = Q**56*list_risk(1, 0, dimension, 512, 0)
    under(per_row, 1400)
    assert Q**56*list_risk(1, 0, 511+8*55, 256, 0) > 1
    print("two addresses per output under 2^-1400, one address inconclusive")
    sign = 7*linear_step(1,8)+analytic+10*per_row
    regular = []
    for n in range(3):
        charge = Q**(128*n)
        price = charge*head(3+n, False)
        under(price, [1571,1400,1230][n])
        if n:
            assert charge*head(2+n, False) > 1
        regular.append(price)
        print(3+n, "chunks pay for",n,"other output rows")
    grid = F(2**32, Q)**2048
    atom = F(5, 2**33)
    both = Q**(128+511+4*128)*atom**(256*5)
    single = 2*Q**(64+255)*(2*Q**64)**4*atom**(128*5)
    grouped = grid*(both+single)
    under(grouped, 1220)
    assert grid*(both*Q**128+single*2*Q**64) > 1
    assert grid*(both/atom**256+single/atom**128) > 1
    print("five chunks, four helpers, maximal component count below 2^-1220")
    translated = 9*max([*regular, grouped])+head(5, True)
    under(translated,720)
    under(sign, 130)
    moment = tail(10,427000,207,95)
    for name, price in [("opposite", sign), ("ordered rows", translated)]:
        cost = F(1,2**128)+price
        under(TRANSFER*cost, 118)
        under(F(1,2**90)+TRANSFER*(moment+cost), 89)
        print(name, "136-image joint tail below 2^-89")


if __name__ == "__main__":
    report()

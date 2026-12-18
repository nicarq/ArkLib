from fractions import Fraction as F
from pathlib import Path
import sys

from layout import Q

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"overlap"),str(ROOT/"frequency")]
from budget_check import (CUTOFF, IMAGE, LINEAR, LOW_CURVE, LOW_FEE, LOW_LIMIT, MASS,
                          SCALE, UNIT, columns, floor_price, low_risk, per_trillion,
                          prices, rank_risk, square_cdf, tilted_fee)
from charges import rank_loss
from marginals import parts
from partitions import groups
sys.path.insert(0,str(ROOT/"frequency"))
from verify import tail

TRANSFER = F(1009,1000)
DENSITY = F(Q,Q-99*1280)
MASK_RISK = F(1,2**123)
BOUNDARY_RISK = F(1,2**9999)
RANK_RISK = F(1,2**126)
JUNCTION_RISK = F(1,2**78)


def universal(base, low, one, opening):
    items = list(parts())
    assert len(items)==44 and sum(1 for _,known,*_ in items if not known)==21
    assert sum(n for _,known,n,*_ in items if known)==126
    denom = sum(F(1,r) for _,_,_,_,r,_ in items)
    known_share = sum(F(1,r) for _,known,_,_,r,_ in items if known)/denom
    assert known_share == F(4088,8411)
    old_energy = F(52840,10**12)
    costs = []
    for power in (13,14,15):
        fees = sum(tilted_fee(n,w,r,power) if known else fee
                   for _,known,n,w,r,fee in items)
        cap = base+LOW_FEE+152*961000000+fees
        images = DENSITY*(1008*one+known_share/2**power)
        cost = TRANSFER*(low+rank_risk()+images)+opening+F(cap,SCALE)**4096+old_energy
        print("universal known exponent",power,"fees",fees,"bill",cap,"joint allowance per trillion",per_trillion(cost))
        costs.append(cost)
    assert F(60,10**6)<costs[0]<F(61,10**6)
    assert costs[1]<F(31,10**6)
    assert costs[2]>F(89,1000)


def general(one):
    items = list(parts())
    weights = sum(F(1,r) for _,_,_,_,r,_ in items)
    priced = [(b,n,w,r) for b,known,n,w,r,_ in items if not known and 6 <= b <= 9]
    assert [p[1:] for p in priced] == [(10,0,16)]*3+[(10,2,10)]
    extra = TRANSFER*(MASK_RISK+DENSITY*(320*one+sum(F(1,r) for _,_,_,r in priced)/weights/2**13))
    print("unchanged general partition, response risk per trillion",per_trillion(extra))
    assert extra < F(12,10**6)
    assert {b for b,known,*_ in items if not known}-set(range(6,10))-{15} == {0,1,2,3,4,5,10,11,14,*range(23,30)}


def energy():
    ten = tail(10,427000,207,95)
    six = tail(6,265000,265,95)
    two = tail(2,96000,453,95)
    known = 29*ten+six+2*two
    cost = MASK_RISK+BOUNDARY_RISK+RANK_RISK+JUNCTION_RISK+6*rank_loss()
    assert TRANSFER*(cost+known+F(9,2**19450)) < F(1,2**77)
    assert F(1,2**90)+TRANSFER*(MASK_RISK+BOUNDARY_RISK+4*ten+six) < F(1,2**89)
    print("with 126 earlier images",5531000+4*427000+265000,"for 172 images, joint risk under 2^-89")
    print("spanning class",29*427000+265000,"for 296 and",29*427000+265000+2*96000,"for 300 on the rank test, joint risk under 2^-77")


def plan(rows, power, low, one, opening, rank, base):
    assert all(n >= w and w == min(n,sum(i<80 for i in columns(b))//8) for b,n,w,r in rows)
    assert all(len(columns(b))==80 for b,_,_,_ in rows)
    fees = sum(tilted_fee(n,w,r,power) for _,n,w,r in rows)
    cap = base+LOW_FEE+152*961000000+fees
    cells = sum(n for _,n,_,_ in rows)*8
    images = DENSITY*(cells*one+F(1,2**power))
    risk = TRANSFER*(low+rank+images)+opening+F(cap,SCALE)**4096
    print("images",cells//8,"exponent",power,"fees",fees,"bill",cap,"joint allowance per trillion",per_trillion(risk))
    return risk


def score(one):
    assert F(2**32,Q)**1280 < DENSITY
    original = list(groups("tail"))
    assert original[-1] == (29,10,10,8,6961823100)
    assert columns(29) == list(range(80))
    base = sum(n*floor_price(t,5,152,500000000)[0] for t,n in enumerate((432,80)))
    assert base == 172644886112
    low = sum(low_risk(LINEAR,LOW_CURVE,LOW_FEE,LOW_LIMIT))
    opening = sum(prices())
    universal(base,low,one,opening)
    rank = rank_risk()+6*rank_loss()+MASK_RISK+BOUNDARY_RISK+JUNCTION_RISK
    assert TRANSFER*rank < F(1,2**77)
    rows = [g[:4] for g in original[:-1]]+[(29,6,6,8)]
    assert sum(t[1] for t in rows) == 296
    fit = plan(rows,20,low,one,opening,rank,base)
    assert fit < F(2,10**6)
    both = rows+[(29,2,2,12)]*2
    at18 = plan(both,18,low,one,opening,rank+RANK_RISK,base)
    at19 = plan(both,19,low,one,opening,rank+RANK_RISK,base)
    assert at18 < F(5,10**6) and at19 > F(1,100)


if __name__ == "__main__":
    cutoff = 1-F(square_cdf(1)[IMAGE+CUTOFF],MASS)
    general(cutoff)
    energy()
    score(cutoff)

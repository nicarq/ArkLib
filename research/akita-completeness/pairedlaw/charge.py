from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil
from positive import ROOT, moment, prices
from mask_cross import root, mixed, complete, placement, M2, M3, M4
from front import CELL, LOW, MIDDLE, HIGH, OPEN, SPECTRAL, EXCESS
from layout import plans, pair

K = F(170374,10**9)
D = F(186,126976)


def high(extra,suffix):
    assert (126976*K)**2>=9*52
    front = 224*(8*(LOW+MIDDLE[11]+HIGH)+(6+int(extra==1))*OPEN)
    in_a = 4-int(extra==1)
    in_b = 4-int(extra==2)
    images = 10*SPECTRAL[2]+in_b*SPECTRAL[1]
    assert SPECTRAL[1]<SPECTRAL[2]
    assert extra in (0,1,2) and suffix<=2*CELL
    a = K*(8*(front+suffix)+in_a*SPECTRAL[1])
    b = K*(images+8*224*OPEN*(extra==2))
    d = D*(8*224*HIGH+28*EXCESS)
    return a,b,d


def joint_bounds(a,b,d,norms):
    z = a+b
    v = root(b*b+2*a*b)
    m1,m2,m3,m4,first,pair_first,e = norms
    u = root(m2)
    m = root(m4,4)
    t = u*a+2*m*v
    c31 = min(m3*a+2*m**3*v,m*m*t)
    c22 = t*t
    c13 = min(4*z*z*t,4*m1*a**3+4*v*(t*z+u*a*(z+a)))
    fourth = (root(m4+4*c31+6*c22+4*c13+16*z**4,4)+d)**4
    second = (root(e+2*(a*pair_first+v*root(e))+z*z)+d)**2
    mu = first+d
    return (ceil(mu+mixed(1)),ceil(M2+second+mixed(2)),
            ceil(M4+6*M2*second+4*M3*mu+fourth+mixed(4)))


ORDERS = ((1,F(8)),(2,F(4)),(3,F(8,3)),(4,F(2)),(1,F(2)),(1,F(8,3)),(2,F(2)))


@cache
def complete_column(left,right,extra,suffix,opening):
    norms = tuple(moment(i,p,left,right) for i,p in ORDERS)
    return complete(joint_bounds(*high(extra,suffix),norms),opening)


def layout(j):
    r = 171*(j-1)%512
    return tuple(pair(b,r) for b in plans(r)[0])


def check_split(j):
    h,r = (171*(j-t)%512 for t in (2,1))
    early,late = plans(r)
    high_early,high_late = plans(h)
    assert late==high_late and len(set(early)&set(high_early))>=6
    right = set(early)|set(late)
    extra,_ = placement(j)
    assert len(right)==12 and 29 not in right
    for side,images,openings in ((right,24-int(extra==2),int(extra==2)),
                                  (set(range(29))-right,4-int(extra==1),6+int(extra==1))):
        slots = [1024*b+h+i for b in side for i in (0,512)]
        assert sum(15808<=v<29696 for v in slots)==images
        assert sum(12288<=v<15808 for v in slots)==openings


def projection(width):
    assert width in (23,64)
    a,b = (16,48) if width==64 else (3,20)
    records = (ROOT/"freerows/pricesliced.log").read_text().splitlines()
    pos = next(i for i,s in enumerate(records) if
               s.startswith(f"Window, mean, baseline, first 32 price norm ceiling {a} {b} "))
    mean,first = map(int,records[pos].split()[-2:])
    inverse,tail,reserve = map(int,records[pos+1].split()[-5:-2])
    costs = tuple(map(int,next(s for s in (ROOT/"shiftprice/prices.log").read_text().splitlines()
                              if s.startswith("column fourth norms")).split()[-5:]))
    gap = 509440000000-mean*F(18,25)
    assert gap>0 and reserve==445612
    multiplier = F(inverse,10**9)*F(200,199)*F(7,2500)/gap
    return costs,first,multiplier,F(tail+reserve,10**12)


@cache
def columns(width,j,activity):
    costs,first,multiplier,_ = parameters[width]
    i = prices["COLUMNS"][j]
    assert i==0 or j>=32
    fee = first if j<32 else costs[i]
    return multiplier*F(fee*complete_column(*activity,*placement(j),i<2),prices["capacity"](i))


def count(j,missing):
    return tuple(sorted(sum(x not in missing for x in side) for side in zip(*layout(j),strict=True)))


def ceiling(width,activity):
    assert len(activity)==512
    total = parameters[width][-1]+sum(columns(width,j,a) for j,a in enumerate(activity))
    return ceil(total*10**6)


parameters = {w:projection(w) for w in (64,23)}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    prices["setup"]()
    for j in range(512):
        check_split(j)
    rows = {x for j in range(512) for pair0 in layout(j) for x in pair0}
    print("Rows in the five layouts, unused rows",len(rows),sorted(set(range(60))-rows))
    for w in parameters:
        for active in [(7,7),(6,7),(6,6),(5,5),(4,4),(3,3),(0,0)]:
            print("Projection width, active rows, joint ceiling ppm",w,*active,ceiling(w,[active]*512))
        cases = Counter()
        for x in sorted(rows):
            trial = [count(j,{x}) for j in range(512)]
            cases[ceiling(w,trial)]+=1
        print("One omitted early row by ceiling and number of choices",sorted(cases.items()))

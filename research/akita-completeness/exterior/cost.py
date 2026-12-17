from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from pathlib import Path
import sys

from rotation import SCALE, ceildiv

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "reference"))
from prices import Q, bits, square_cdf

MEAN = 4816
UNIT = 10**9
GRID = 2**160
DEPTH = 20
MASS = 2**512
TABLE = tuple(tuple(map(int, row.split())) for row in (HERE/"rotation.txt").read_text().splitlines())
STAIRS = tuple((e+1, v) for (e,_),(_,v) in zip(((-1,0),*TABLE),TABLE))

@dataclass(frozen=True)
class Plan:
    name: str
    blocks: tuple
    linear: tuple
    quadratic: tuple
    cutoff: int
    exponent: int
    twice_tilt: tuple
    delta: int
    budget: int

CORE = Plan("unrestricted", (12,13,*range(16,23)), (105000,260000), (60,120),
            6910, 190, (44,28,24,0,21), 220, 740)
WIDE = Plan("tail", (*range(6),*range(10,15),*range(16,29)), (113000,269000), (130,250),
            3320, 42, (19,13,11,10,9), 369, 624)

def columns(block):
    return [(3312+80*block+i)%512 for i in range(80)]

def kind(j):
    return int(j<80)

def bounds_exp(num,den,upper):
    steps = 1<<DEPTH
    scale = steps*den
    assert den>0 and -scale<num<scale
    if upper:
        v = ceildiv(GRID*scale,scale-num)
        for _ in range(DEPTH):
            v = ceildiv(v*v,GRID)
    else:
        v = GRID+GRID*num//scale
        for _ in range(DEPTH):
            v = v*v//GRID
    return v

def penalty(plan,t,n,s):
    a,b = plan.linear[t],plan.quadratic[t]
    assert n>0 and a>0 and b>0
    if 2*b*s < -a*n:
        return -n*a*a,4*b
    return a*n*s+b*s*s,n

@lru_cache(None)
def residual(plan,t,n,c):
    assert n>0 and c>=0
    top = c+n*(MEAN+plan.cutoff)
    price = 0
    for start,v in STAIRS:
        if start>top:
            break
        num,den = penalty(plan,t,n,max(0,start-c)-n*MEAN)
        price = max(price,v-num//den)
    return price

@lru_cache(None)
def mgf(plan,t,twice):
    cdf = square_cdf(1)
    assert cdf[-1]==MASS
    total = 0
    last = 0
    for x in range(MEAN+plan.cutoff+1):
        w = cdf[x]-last
        last = cdf[x]
        if w:
            num,den = penalty(plan,t,1,x-MEAN)
            total += w*bounds_exp(twice*num,2*UNIT*den,True)
    return total

def threshold(plan,w):
    assert w%16==0
    r = plan.twice_tilt[w//16]
    assert r>0
    product = mgf(plan,0,r)**(80-w)*mgf(plan,1,r)**w
    target = ceildiv((product*GRID)<<plan.exponent,(GRID*MASS)**80)
    def enough(j):
        return bounds_exp(r*j,2*UNIT,False)>=target
    lo,hi = 0,UNIT*100
    assert not enough(lo) and enough(hi)
    while hi-lo>1:
        mid = (hi+lo)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    assert enough(hi) and not enough(hi-1)
    return hi

def certify(plan):
    counts = Counter(sum(map(kind,columns(b))) for b in plan.blocks)
    levels = {w:threshold(plan,w) for w in sorted(counts)}
    charge = F(sum(counts[w]*j for w,j in levels.items()),SCALE)
    tail = 1-F(square_cdf(1)[MEAN+plan.cutoff],MASS)
    rank = F(1,2**19450)
    assert 20*Q**64*F(33**2,Q)**1024 < rank
    density = F(Q,Q-99*1280)
    assert F(2**32,Q)**1280 <= density
    uniform = len(plan.blocks)*(rank+density*(80*tail+F(1,2**plan.exponent)))
    tenth = F(1009,1000)**10*64*uniform**9
    e = bits(tenth)//10
    rate = F(plan.delta+plan.budget,1000)
    assert 0<rate<1 and charge<=F(plan.delta,1000), (plan.name,float(charge))
    assert tenth<F(1,2**(10*e))
    loss_bits = e
    while True:
        slack = F(1,2**loss_bits)-rate**4096
        if slack>0 and tenth<slack**10:
            break
        loss_bits -= 1
        assert loss_bits>=0
    print(plan.name,",".join(f"{w}={j}" for w,j in levels.items()),
          ceil(10**6*charge),bits(tail),bits(uniform),e,bits(rate**4096),loss_bits,sep="\t")

if __name__=="__main__":
    print("scope\tweights_and_thresholds\tcharge_ppm\tcell_bits\tuniform_bits\tideal_bits\tretry_bits\tsum_bits")
    for spec in (CORE,WIDE):
        certify(spec)

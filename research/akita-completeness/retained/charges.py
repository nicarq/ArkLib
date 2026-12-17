from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil,isqrt,comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"excess"))
from opening import prices,Q,NOISE
from budget import (BASE,LOW,IMAGE,LOW_CAP,CUTOFF,SCALE,TABLE,Plan,WIDE,
                    cell,bits,EPSILON,RADIUS,total_norm,columns,kind)
from cost import MASS,GRID,mgf,square_cdf,threshold

@dataclass(frozen=True)
class Schedule:
    plan: Plan
    low_curve: tuple
    beta: int
    low_permille: int
    score: int
    multiplier: F

SIX = tuple(range(23,29))
MIXED = Schedule(Plan("mixed",(*range(10,15),*range(16,29)),(54000,119000),(85,160),
                      2800,34,(32,22,19,16,14),0,0),(52,85),105,240,1080000000,F(3,2))
FULL = Schedule(Plan("full",WIDE.blocks,(64000,119000),(120,205),
                     2800,34,(24,17,14,12,11),0,0),(56,105),120,250,150000000,F(4))

def limits(model):
    s = model.score
    v = model.multiplier
    assert (1+v)*F(2,5)>=1
    joint = ceil(s*(1+v)/5+(1+1/v)*NOISE)
    peak = max(isqrt(s//5)+9520,isqrt(s//2))
    return peak,joint

def slopes(model,t,m,d):
    beta = model.beta
    a = model.plan.linear[t]
    k = F(2,model.low_curve[t])+F(m,model.plan.quadratic[t])
    cap = 2*(LOW_CAP-LOW)+m*CUTOFF
    l = max(0,round(beta*(2*d+a*k)/(1+beta*k)),2*beta*(d-cap))
    s = min(l,round(a+2*cap/k))
    assert 0<=s<=l
    return l,s,l*d-(l-s)*cap-k*(s-a)**2/4-F(l*l,4*beta)

def price_floor(model,t,m):
    peak,_ = limits(model)
    last = BASE[t]+peak+2*(LOW_CAP-LOW)+m*CUTOFF
    assert last<=TABLE[-1][0]
    charges = []
    for end,value in TABLE:
        start = max(0,end-49)
        if start>last:
            break
        _,_,dual = slopes(model,t,m,start-BASE[t])
        charges.append((ceil(value-dual),start))
    return max(charges)

def rank_loss():
    k = 31**2
    assert Q>k**3
    positive = 20*Q**64*F(k**3,Q)**1024
    fixed = 9*20*Q**64*F(k**2048,Q**768)+F(9,2**5000)
    gaps = 6*9*(F(1,Q**128)+F(1,2**336)+F(1,2**5000))
    assert positive+fixed+gaps<F(1,2**277)
    return positive+fixed+gaps

def plan_cost(model):
    plan = model.plan
    assert CUTOFF==plan.cutoff and len(SIX)==6
    assert {j for b in plan.blocks for j in columns(b)}==set(range(512))
    counts = Counter(j for b in plan.blocks for j in columns(b))
    types = Counter((kind(j),m) for j,m in counts.items())
    fixed = {k:price_floor(model,*k)[0] for k in sorted(types)}
    base = sum(types[k]*v for k,v in fixed.items())
    widths = Counter(sum(map(kind,columns(b))) for b in plan.blocks)
    for w in widths:
        tilt = plan.twice_tilt[w//16]
        assert all(mgf(plan,t,tilt)>=GRID*MASS for t in (0,1))
    fees = {w:threshold(plan,w) for w in sorted(widths)}
    im_fee = sum(fees[w]*v for w,v in widths.items())
    low_fee = model.low_permille*SCALE//1000
    peak,joint = limits(model)
    single = F(base+model.beta*joint+low_fee+im_fee,SCALE)
    assert single<1
    cutoff = min((cell(k)[k]+EPSILON*RADIUS**k)/(LOW_CAP-LOW)**k for k in range(2,66,2))
    low_curve = tuple(zip(plan.linear,model.low_curve))
    low = 1024*cutoff+F(total_norm(10,low_curve),low_fee)**10
    factor = F(Q,Q-99*1280)
    assert F(2**32,Q)**1280<=factor
    one_bad = 1-F(square_cdf(1)[IMAGE+CUTOFF],MASS)
    image = len(SIX)*rank_loss()+F(9,2**19450)
    image += len(plan.blocks)*factor*(80*one_bad+F(1,2**plan.exponent))
    retry = single**4096
    table = ",".join(f"{t}/{m}={fixed[t,m]}" for t,m in fixed)
    thresholds = ",".join(f"{w}={v}" for w,v in fees.items())
    row = [plan.name,len(plan.blocks),peak,joint,table,thresholds,ceil(single*10**6),
           bits(retry),bits(low),bits(image),bits(rank_loss()),model.score]
    return row,low,image,1024*cutoff,retry

def combined():
    rows = [plan_cost(model) for model in (MIXED,FULL)]
    (_,low,images,atom,r),(_,other,more,same,s) = rows
    assert same==atom
    uniform = low+other-atom+images+more
    n = 2**23
    delta = F(Q,2**64)
    assert Q*delta<1
    extra = 8*comb(n,3)*delta**3
    ideal = F(1009,1000)*(4*uniform+extra)
    opening = sum(prices())
    final = ideal+opening+max(r,s)
    assert final<F(1,2**20)
    return rows,[ceil(10**12*x) for x in (uniform,extra,ideal,opening,final)]

if __name__=="__main__":
    print("plan\tblocks\tpeak\tjoint\tcosts\tfees\tproposal_ppm\tretry_bits\tlow_bits\timage_bits\trank_bits\tcutoff")
    rows,costs = combined()
    for row,*_ in rows:
        print(*row,sep="\t")
    print("uniform_ppt\tclip_ppt\tideal_ppt\topening_ppt\tcombined_ppt")
    print(*costs,sep="\t")

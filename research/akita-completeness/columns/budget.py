from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil,isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"mixed"))
from moments import (CAP as OLD_CAP,EPSILON,MEAN as LOW,Q,RADIUS,SCALE,
                     bits,cell,ideal_bits,kind,total_norm)
from cost import (CORE,WIDE,MEAN as IMAGE,Plan,MASS,columns,square_cdf,threshold)

LOW_CAP = 8800
CUTOFF = 2800
BASE = (44500,49000)
FIXED = (280000000,680000000)
TABLE = [tuple(map(int,line.split())) for line in (HERE/"table.txt").read_text().splitlines()]
assert all(e==50*i for i,(e,v) in enumerate(TABLE)) and TABLE[-1][1]==SCALE
assert all(0<=x<=y<=SCALE for (_,x),(_,y) in zip(TABLE,TABLE[1:]))
assert LOW_CAP<=OLD_CAP and LOW==4928 and IMAGE==4816

@dataclass(frozen=True)
class Rule:
    plan: Plan
    beta: int
    limit: int
    low_budget: int

ANY = Rule(Plan("all",CORE.blocks,(48000,114000),(45,80),CUTOFF,34,
                (44,34,28,0,25),0,0),150,10**9,225)
SPAN = Rule(Plan("tail",WIDE.blocks,(44000,99000),(80,124),CUTOFF,34,
                 (34,28,25,22,19),0,0),300,300000000,300)

def geometry(rule):
    counts = Counter(j for b in rule.plan.blocks for j in columns(b))
    assert set(counts)==set(range(512))
    n = max(counts.values())
    assert n==(2 if rule==ANY else 4)
    return n+2,2*(LOW_CAP-LOW)+n*CUTOFF

def dual(rule,t,d):
    n,cap = geometry(rule)
    beta = rule.beta
    a,b = rule.plan.linear[t],rule.plan.quadratic[t]
    slope = max(0,round(F(beta*(2*b*d+n*a),b+n*beta)),2*beta*(d-cap))
    s = min(slope,round(a+F(2*b*cap,n)))
    assert 0<=s<=slope
    return (slope*d-(slope-s)*cap-F(n*(s-a)**2,4*b)-F(slope*slope,4*beta))

def certify_steps(rule,t):
    n,cap = geometry(rule)
    last = BASE[t]+cap+isqrt(rule.limit)
    assert last<=TABLE[-1][0]
    needed = []
    for end,price in TABLE:
        start = max(0,end-49)
        if start>last:
            break
        required = price-dual(rule,t,start-BASE[t])
        needed.append((ceil(required),start))
    value,at = max(needed)
    assert value<=FIXED[t],(rule,t,value,at)
    return value,at,last

def losses(rule):
    plan = rule.plan
    widths = Counter(sum(map(kind,columns(b))) for b in plan.blocks)
    pool = {w:threshold(plan,w) for w in widths}
    img_cost = sum(widths[w]*k for w,k in pool.items())
    low_cost = rule.low_budget*SCALE//1000
    base = 432*FIXED[0]+80*FIXED[1]
    one = F(base+img_cost+low_cost+rule.beta*rule.limit,SCALE)
    assert 0<one<1
    atom = min((cell(i)[i]+EPSILON*RADIUS**i)/(LOW_CAP-LOW)**i for i in range(2,66,2))
    prices = tuple(zip(plan.linear,plan.quadratic))
    low_bad = 1024*atom+F(total_norm(10,prices),low_cost)**10
    rank = F(1,2**19450)
    rho = F(Q,Q-99*1280)
    assert 20*Q**64*F(33**2,Q)**1024 < rank and F(2**32,Q)**1280<=rho
    image_bad = len(plan.blocks)*(rank+rho*(80*(1-F(square_cdf(1)[IMAGE+CUTOFF],MASS))
                                          +F(1,2**plan.exponent)))
    return pool,img_cost,one,atom,low_bad,image_bad

def certify(rule):
    plan = rule.plan
    pool,img_cost,one,atom,low_bad,image_bad = losses(rule)
    loss = low_bad+image_bad
    result = ideal_bits(loss,one**4096)
    assert result>=20
    return [plan.name,*[x for t in (0,1) for x in certify_steps(rule,t)],
            ",".join(f"{w}={pool[w]}" for w in sorted(pool)),ceil(img_cost*10**6/SCALE),
            bits(low_bad),bits(image_bad),bits(loss),ceil(one*10**6),bits(one**4096),result]

def adaptive():
    _,_,r,c,l,i = losses(ANY)
    _,_,s,d,m,j = losses(SPAN)
    assert c==d and r<s
    union = l+m-1024*c+i+j
    b = ideal_bits(union,s**4096)
    assert b>=20
    return b

if __name__=="__main__":
    adaptive()
    print("scope\tbase0\tat0\tlast0\tbase1\tat1\tlast1\tthresholds\timage_charge_ppm\tlow_bits\timage_bits\tuniform_bits\tproposal_ppm\tretry_bits\tjoint_bits")
    for r in ANY,SPAN:
        print(*certify(r),sep="\t",flush=True)

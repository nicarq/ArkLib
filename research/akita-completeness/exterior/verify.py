from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import re

from cost import (CORE, WIDE, GRID, HERE, MEAN, MASS, SCALE, TABLE, UNIT,
                  bounds_exp, columns, kind, penalty, residual, square_cdf)
from rotation import N, old, mix
from profiles import price
from model import schedule

def activation():
    assert len(mix())>0
    for n,k,f in old.cylinders(128,31,2**98):
        assert 0<k<=n<=128 and len(set(f))==31-k
        weights = [k if i<n else n*int(i in f) for i in range(128)]
        assert sum(weights)==31*n
        x = [(17*i+3)**2%257 for i in range(128)]
        vals = [sum(w*x[(r-i)%128] for i,w in enumerate(weights)) for r in range(128)]
        assert sum(vals)==31*n*sum(x)
        assert min(126*v-n*31*sum(x) for v in vals)>=-256*n*(31*(128-n)+max(0,31*n-126*k))
        assert max(126*v-n*31*sum(x) for v in vals)<=256*n*(95*(31-k)+max(0,126*k-31*n))
    for t,h in ((496,430),(529,466)):
        v = [F(a,2**i*(t-h)**3) for i,a in enumerate(old.hinge(t,h))]
        assert len(v)==N+1
        for _ in range(2):
            v = [y-x for x,y in zip(v,v[1:])]
            assert min(v)>=0 and max(v)>0
    assert TABLE[0][0]==0 and TABLE[-1]==(100000,SCALE)
    assert all(e+125==j and 0<=x<=y<=SCALE for (e,x),(j,y) in zip(TABLE,TABLE[1:]))
    for e in (44000,46000,50000):
        v = price(e)
        assert v<ceil(old.raw(e)*UNIT)
        print(e,ceil(old.raw(e)*UNIT),v)
    assert price(46000)==760181234 and price(46001)==price(46125)

def distribution():
    width = 528
    p = 1
    for n,weight in ((32,1),(96,2)):
        p *= sum(1<<(width*weight*x*x) for x in range(-8,8))**n
    data = p.to_bytes(width//8*14337,"little")
    observed = 0
    for i,m in enumerate(square_cdf(1)):
        pos = width//8*i
        observed += int.from_bytes(data[pos:pos+width//8],"little")
        assert observed==m
    assert observed==MASS

def exp_check():
    assert (2**10-11)*2**23<4*2**31 and bounds_exp(4,1,True)<64*GRID
    with localcontext() as ctx:
        ctx.prec = 96
        for n in (-1_000_000,-100,-5,-1,0,1,5,100,1000,1000000):
            for d in (1,17,10**11):
                exact = (Decimal(n)/d).exp()*GRID
                assert bounds_exp(n,d,False)<=exact<=bounds_exp(n,d,True)

def envelope():
    for plan,hist in ((CORE,{1:304,2:208}),(WIDE,{3:128,4:384})):
        counts = Counter(j for b in plan.blocks for j in columns(b))
        assert Counter(counts.values())==hist and len(counts)==512
        for b in plan.blocks:
            assert len(set(columns(b)))==80
        for t,n in sorted(set((kind(j),counts[j]) for j in counts)):
            a,b = plan.linear[t],plan.quadratic[t]
            z = F(a,2*b)
            for s in (-MEAN*n,-a*n//(2*b),-a*n//(2*b)+1,0,1,plan.cutoff*n):
                value = n*b*(max(0,F(s,n)+z)**2-z**2)
                assert value==F(*penalty(plan,t,n,s))
            for c in (0,43000-MEAN*n,44001-MEAN*n,99999,100001):
                upper = residual(plan,t,n,c)
                worst = 0
                for y in range(n*(MEAN+plan.cutoff)+1):
                    num,den = penalty(plan,t,n,y-MEAN*n)
                    worst = max(worst,price(c+y)-num//den)
                assert worst==upper
            assert residual(plan,t,n,44000-MEAN*n)<=residual(plan,t,n,44001-MEAN*n)
        flat = sum(residual(plan,kind(j),n,44000-MEAN*n) for j,n in counts.items())
        assert flat*1000<=plan.budget*SCALE
        print(plan.name,"44000 mean profile",ceil(F(10**6*flat,SCALE)))

def audit():
    names = set()
    for file in ("Rotation","Residual","Tail","AlignedTail"):
        src = (HERE/(file+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",src)
        names.update(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==17
    for line in Path("AuditExterior.out").read_text().splitlines():
        clean = re.fullmatch(r"'AkitaExterior\.(\w+)' does not depend on any axioms",line)
        if clean:
            names.remove(clean.group(1))
            continue
        name,axioms = re.fullmatch(r"'AkitaExterior\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

if __name__=="__main__":
    assert __debug__
    schedule()
    activation()
    distribution()
    exp_check()
    envelope()
    audit()
    print("Checked the rotations, hinge differences, cell law, rounding, residual envelope and Lean axioms.")

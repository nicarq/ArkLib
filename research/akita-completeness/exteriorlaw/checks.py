"""Cross-check placement, price inequalities, discrete envelopes and the pair identity."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from pathlib import Path
import json
from aggregate import coefficient, envelope, SUPPORT
from exterior import REQUIRED, OPTIONAL, K, MU, R, S, c, shape, slots, verify
from prefix import STEP, RATIOS, costs, common, single, evaluate, options


@cache
def fee(m,energy):
    i,t = divmod(6*energy-m*R+50*(6-m),50*(6-m))
    b = c.cover()
    if i<0:
        return 0
    if i>=len(b)-1:
        t += (i-len(b)+2)*50*(6-m)
        i = len(b)-2
    return ((50*(6-m)-t)*b[i]+t*b[i+1]+49)//50


def prices():
    tests = 0
    all_shapes = {shape(j,a) for a in (True,False) for j in range(512)}
    for s in sorted(all_shapes):
        u,t,lo,hi = s
        base,d = envelope(s)
        costs_at = [coefficient(s)*S*g**4//10**16 for g in range(0,76001,50)]
        for x,v in zip(SUPPORT,d,strict=True):
            for m in range(lo,hi+1):
                n = t-m
                e = u+n*(x-MU)+50
                fees = [512*S*(1+fee(m,e+50*i)) for i in range(len(costs_at))]
                assert max(a-K*b for a,b in zip(fees,costs_at,strict=True))<=K*(base+n*v)
                tests += len(fees)
    print("independent cell envelope comparisons",len(all_shapes),tests)


def check_upper(curve,points):
    index = 0
    for x,y in points:
        while index+1<len(curve) and curve[index+1][0]<=x:
            index += 1
        a,b = curve[index]
        if index==len(curve)-1:
            assert b>=y
        else:
            u,v = curve[index+1]
            assert (u-a)*(y-b)<=(v-b)*(x-a)
    for (x,a),(y,b),(z,d) in zip(curve,curve[1:],curve[2:]):
        assert (b-a)*(z-y)>(d-b)*(y-x)>=0
    for i,(x,y) in enumerate(curve):
        assert evaluate(curve,x,1)==y
        if i:
            a,b = curve[i-1]
            assert evaluate(curve,a+x,2)==(b+y+1)//2


def placement_and_hulls():
    checked = set()
    inputs = json.loads(Path("inputs.json").read_text())
    assert len(inputs)==6
    for cells,rows in inputs.values():
        for j,u,v,w in rows:
            col = [(i//8,x) for i,x in enumerate(cells) if (i+3312)%512==j]
            assert [a for a,x in col]==list(slots(j))
            sel = {a for a,x in col} & REQUIRED
            opt = {a for a,x in col} & OPTIONAL
            out = options(j,u,cells)
            for r,(m,e) in enumerate(out):
                assert m==len(sel)+r
                worst = max(u+m*MU+sum(x for a,x in col if a not in sel and a not in rem)
                            for rem in combinations(opt,r))
                assert worst<=e<worst+STEP
            checked.add(out)
    rows = set(pair for row in checked for pair in row)
    for k in RATIOS:
        for m,e in rows:
            curve = single(m,e,k)
            points = ((x,min(K+1,fee(m,e+(i+1)*STEP))) for i,x in enumerate(costs(k))
                      if x<=curve[-1][0])
            check_upper(curve,points)
        for row in checked:
            curve = common(row,k)
            points = sorted(p for m,e in row for p in single(m,e,k))
            check_upper(curve,points)
    print("prefix columns, options, component and merged hulls",len(inputs)*512,len(rows),
          len(rows)*len(RATIOS),len(checked)*len(RATIOS))


def cross():
    p = [F(1,7),F(4,7),F(2,7)]
    rows = [[2,6,5],[9,3,4],[5,0,0]]
    def mean(f):
        return sum(q*x for q,x in zip(p,f,strict=True))
    def cov(f,g):
        return mean([x*y for x,y in zip(f,g,strict=True)])-mean(f)*mean(g)
    def pair(f,g):
        return sum(p[i]*p[j]*(f[i]-f[j])*(g[i]-g[j]) for i in range(3) for j in range(3))/2
    total = [sum(z) for z in zip(*rows,strict=True)]
    assert cov(rows[0],rows[1])<0<cov(rows[1],rows[2])
    assert all(pair(f,g)==cov(f,g) for f in rows for g in rows)
    assert sum(pair(f,g) for f in rows for g in rows)==cov(total,total)
    assert F(4,10000)+F(200,199)*(F(51,100000)+F(9,10000))/F(63,100)**2<F(4,1000)
    print("three-column variance by ordered pairs",cov(total,total))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    prices()
    placement_and_hulls()
    cross()

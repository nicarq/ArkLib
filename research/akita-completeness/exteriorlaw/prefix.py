"""A conditional bound before L2, for any admitted prefix with the stated moments."""
from bisect import bisect_left
from functools import cache
import json
from pathlib import Path
from exterior import REQUIRED, OPTIONAL, K, MU, ceildiv, price, verify

DEN = 10**9
PPM = 10**6
STEP = 100
RATIOS = (1,2,4,8,16,32,64,128)


def lower(g,k):
    a,b = 0,min(g,7520)
    def derivative(z):
        return DEN*z-2*k*(g-z)**3
    if derivative(b)<=0:
        a = b
    else:
        while b-a>1:
            m = (a+b)//2
            if derivative(m)<=0:
                a = m
            else:
                b = m
    assert derivative(a)<=0 and (a==b or derivative(b)>=0)
    return DEN*a*a+k*(g-b)**4


@cache
def costs(k):
    out = [lower(g,k) for g in range(0,180000,STEP)]
    assert out[0]==0 and all(a<b for a,b in zip(out,out[1:]))
    return out


def hull(points,limit=K+1):
    out = []
    for x,y in points:
        if out and x==out[-1][0]:
            if y<=out[-1][1]:
                continue
            out.pop()
        if out and y<=out[-1][1]:
            continue
        while len(out)>=2:
            u,v = out[-2]
            s,t = out[-1]
            if (y-t)*(s-u)<(t-v)*(x-s):
                break
            out.pop()
        out.append((x,y))
        if y==limit:
            break
    assert out[0][0]==0 and out[-1][1]==limit
    return tuple(out)


@cache
def single(m,e,k):
    return hull((x,min(K+1,price(m,e+g+STEP))) for g,x in zip(range(0,180000,STEP),costs(k)))


@cache
def common(options,k):
    points = sorted(p for m,e in options for p in single(m,e,k))
    return hull(points)


def evaluate(curve,num,den):
    i = bisect_left(curve,(ceildiv(num,den),))
    if not i:
        return curve[0][1]
    if i==len(curve):
        return curve[-1][1]
    a,b = curve[i-1]
    c,d = curve[i]
    return b+ceildiv((d-b)*(num-a*den),den*(c-a))


def options(j,u,cells):
    present = [(i//8,cells[i]) for i in range((j-3312)%512,2400,512)]
    count = sum(a in REQUIRED for a,x in present)
    opt = sorted(x for a,x in present if a in OPTIONAL)
    e = u+count*MU+sum(x for a,x in present if a not in REQUIRED)
    return tuple((count+r,STEP*ceildiv(e+r*MU-sum(opt[:r]),STEP)) for r in range(len(opt)+1))


def measures(rows,cells):
    assert len(cells)==2400 and 0<=min(cells)<=max(cells)<=14336
    assert [j for j,u,v,w in rows]==list(range(512))
    for j,u,v,w in rows:
        assert min(u,v,w)>=0
        opts = options(j,u,cells)
        yield [(common(opts,k),200*PPM*(DEN*v+k*w**4)) for k in RATIOS]


def fee(data,ppm):
    return sum(min(evaluate(curve,num,199*ppm) for curve,num in terms) for terms in data)


def solve(rows,cells):
    data = list(measures(rows,cells))
    lo,hi = 0,PPM
    while hi-lo>1:
        mid = (lo+hi)//2
        if fee(data,mid)<=K:
            hi = mid
        else:
            lo = mid
    return hi,fee(data,hi)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    print("prefix upper ppm conditional price ceiling threshold")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        ppm,ceiling = solve(rows,cells)
        print(name,ppm,ceiling,K,flush=True)
        assert ceiling<=K

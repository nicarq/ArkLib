from functools import cache
from math import ceil
from fractions import Fraction as F
from pathlib import Path
import json
from charges import N, K, R, c, signed_bound, slope, rms, root, verify
from prefix import STEP, PPM, DEN, RATIOS, evaluate, hull, costs, options, ceildiv

MULT = 50
NEGATIVE = 60000
CLIP = MULT*(K+1)


def value(m,e):
    if 6*e<=m*R-50*(6-m):
        return 0
    return min(K+1,c.ceiling_at(6*e-m*R,6-m))


@cache
def points(m,e,s):
    result = []
    for g in range(0,180000,STEP):
        upper = value(m,e+g+STEP)
        f = MULT*upper-s*g
        if g<NEGATIVE:
            f = max(f,MULT*value(m,e-g)+s*(g+STEP))
        result.append(f)
        if g>=NEGATIVE and upper==K+1:
            return result
    raise ValueError("positive cutoff missing")


@cache
def single(m,e,s,k):
    row = points(m,e,s)
    return hull(zip(costs(k),row),max(row))


@cache
def common(ch,s,k):
    rows = [single(m,e,s,k) for m,e in ch]
    return hull(sorted(p for a in rows for p in a),max(a[-1][1] for a in rows))


def certificate(cells,rows):
    ch = [options(j,u,cells) for j,u,v,w in rows]
    a = [slope(x) for x in ch]
    assert len(ch)==N and rms(a)<=F(98**2,10**12)
    terms = []
    for choices,s,(j,u,v,w) in zip(ch,a,rows,strict=True):
        terms.append([(common(choices,s,k),PPM*(DEN*v+k*w**4)) for k in RATIOS])
    return a,terms


def evaluate_event(cert,ppm):
    a,terms = cert
    second = signed_bound(30)*N*sum(s*s for s in a)
    linear = root(ceil(second*PPM/ppm))
    nonlinear = sum(min(evaluate(line,num,ppm) for line,num in row) for row in terms)
    return linear,nonlinear


def solve(cert):
    lo,hi = 0,PPM
    while hi-lo>1:
        mid = (lo+hi)//2
        if sum(evaluate_event(cert,mid))<CLIP:
            hi = mid
        else:
            lo = mid
    x,y = evaluate_event(cert,hi)
    assert x+y<CLIP
    return hi,ceildiv(200*hi,199),ceildiv(PPM*x,CLIP),ceildiv(PPM*y,CLIP)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    print("conditional ppm raw, reached, linear share and residual share ppm")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        print(name,*solve(certificate(cells,rows)),flush=True)

"""How much joint variation can the actual pre-search histories tolerate?"""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor
import json
from pathlib import Path
from exterior import K, price, verify
from prefix import DEN, PPM, RATIOS, STEP, common, costs, evaluate, hull, options


def baseline(choices):
    return max(price(m,e) for m,e in choices)


@cache
def squared(m,e,b,cap,k):
    def points():
        for i,x in enumerate(costs(k)):
            inc = min(cap,max(0,price(m,e+STEP*(i+1))-b))
            yield x,inc**2
            if inc==cap:
                break
    return hull(points(),cap**2)


def variable(choices,v,w,b,cap):
    def second(k):
        points = sorted(p for m,e in choices for p in squared(m,e,b,cap,k))
        return evaluate(hull(points,cap**2),DEN*v+k*w**4,1)
    return min(second(k) for k in RATIOS)


def evaluate_prefix(cells,rows):
    forms = [(options(j,u,cells),v,w) for j,u,v,w in rows]
    assert len(forms)==512
    base = sum(baseline(ch) for ch,v,w in forms)
    cap = K+1-base
    if cap<=0:
        return None
    mean = sum(min(evaluate(common(ch,k),DEN*v+k*w**4,1) for k in RATIOS) for ch,v,w in forms)
    if mean>=K+1:
        return None
    diag = sum(variable(ch,v,w,baseline(ch),cap) for ch,v,w in forms)
    return base,mean,diag


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    print("prefix base/limit mean/limit diagonal/limit^2 ceilings ppm, tolerated cross/limit^2 floor ppm")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        squared.cache_clear()
        base,mean,diag = evaluate_prefix(cells,rows)
        gap = K+1-mean
        target = F(4,1000)*F(199,200)
        allowance = (target*gap**2-diag)/K**2
        print(name,ceil(F(PPM*base,K)),ceil(F(PPM*mean,K)),
              ceil(F(PPM*diag,K**2)),floor(PPM*allowance),flush=True)
        assert allowance>0

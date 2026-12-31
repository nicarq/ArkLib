import sys
from math import ceil
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import Q, P, SCALE, cos_range, exp_up, _read_prices, _middle, _high_tails
from low_ceiling import _convex

assert __debug__


def _tails(V):
    bounds = _high_tails()
    for k in range(1,9):
        t = 256*k-136
        bounds[k-1] = min(bounds[k-1], Q(256*V+3*V*V,t**4))
        for i in range(1,81):
            a = Q(i,1000)
            excess = Q(exp_up(16*a)+exp_up(-16*a),2*P)-1
            bounds[k-1] = min(bounds[k-1], Q(2*exp_up(V*excess/256-a*t),P))
    return bounds


def _lower(y, b, modes):
    endpoints = [cos_range(a*y,256) for a in range(1,49)]
    chain = endpoints[:4] + [(0,0)]
    small = sum(v*(chain[i+1][0]-chain[i][1]) for i,v in enumerate(b))
    rest = sum(min(v*l,v*r) for v,(l,r) in zip(modes,endpoints[4:],strict=True))
    return (small+rest)//P


def _bound(price, d, V, coeffs):
    a, z = coeffs[:2]
    b, c, modes = coeffs[2:6], coeffs[6:14], coeffs[14:]
    assert len(coeffs) == 58 and min(a,*b,*c) >= 0
    assert max(map(abs,coeffs)) <= 2*10**11 and price.max() <= 10**13
    assert 0 <= d <= 86016 and V > 0
    g = np.arange(-88,169,dtype=np.int64)
    h = np.arange(9,dtype=np.int64)[:,None]
    base = d + 448*(22+h*h) + 112*g
    charge = a*g*g + 4*z*g + 16*np.cumsum([0,*c],dtype=np.int64)[:,None]
    residual = 0
    for y in range(129):
        pair = price[base+448*_middle(y)**2] + price[base+448*_middle(-y)**2]
        lo = _lower(y,b,modes)
        assert abs(lo) < 10**14
        residual = max(residual, int((8*pair - charge).max()) - 16*lo)
    loss = Q(residual,16) + Q(a,64) + Q(37*a,10) + Q(84*abs(z),10000)
    loss += sum(t*v for t,v in zip(_tails(V),c,strict=True))
    loss += Q(45*abs(modes[0]) + 18*sum(map(abs,modes[1:])),1000)
    return ceil(loss)


def _check():
    table = _convex(_read_prices())[1]
    rows = Path(__file__).with_name("weights.txt").read_text().splitlines()
    assert len(rows) == 4
    for line in rows:
        d,V,*coeffs = map(int,line.split())
        charge = _bound(table,d,V,coeffs)
        selected = Q(charge,SCALE) / (1-Q(47198061,10**10))
        print("offset, high norm proxy, fresh billionths, selected billionths",
              d,V,charge,ceil(selected*SCALE))
        assert selected < 1


if __name__ == "__main__":
    _check()

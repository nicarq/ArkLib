from pathlib import Path
from functools import lru_cache
from hashlib import sha256
from fractions import Fraction as F
import json
import sys

from spectrum import digits
from bounds import Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"reference"))
from report import CASES,energy

ONE = (1,0,0,0)
I = pow(2,(Q-1)//4,Q)
assert I*I%Q==Q-1

def multiply(a,b,root):
    v = [0]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[(i+j)%4] += x*y*(root if i+j>=4 else 1)
    return tuple(k%Q for k in v)

def power(a,n,root):
    x = ONE
    while n:
        if n%2:
            x = multiply(x,a,root)
        a = multiply(a,a,root)
        n //= 2
    return x

@lru_cache(None)
def roots(root):
    for j in range(1,64):
        z = power((j,1,0,0),(Q**4-1)//15,root)
        r = [power(z,k,root) for k in range(15)]
        if len(set(r))==15 and power(z,15,root)==ONE:
            return r
    raise ArithmeticError

def rank15(name):
    data = Path(name+".cycle").read_bytes()
    a = memoryview(data).cast("b")
    assert len(a)==30*2048 and min(a)>=-4 and max(a)<=3
    for e in (I,Q-I):
        def residue(j,r):
            i = 2048*j+r
            return tuple((a[i+256*h]+e*a[i+256*h+1024])%Q for h in range(4))
        for z in roots(e):
            weights = [power(z,k,e) for k in range(15)]
            def nonzero_parity(p,r):
                terms = [multiply(w,residue(2*k+p,r),e) for k,w in enumerate(weights)]
                return any(sum(values)%Q for values in zip(*terms))
            assert any(nonzero_parity(p,r) for r in range(256) for p in range(2))
    return sha256(data).hexdigest()

def unpack(y):
    v = [0]*128
    for k in range(16):
        v[4*k],v[4*k+64] = y[k],y[k+64]
        for j in range(1,4):
            s,t = y[k+16*j],y[k+64+16*(4-j)]
            assert (s+t)%2==0
            v[4*k+j],v[4*k+64+4-j] = (s-t)//2,(s+t)//2
    assert -8<=min(v) and max(v)<=7
    assert sum((1 if i%4==0 else 2)*x*x for i,x in enumerate(v))==sum(t*t for t in y)
    return v

def observe(name):
    v = memoryview(Path(name+".bin").read_bytes()).cast("b")
    lo = mid = both = 0
    for j in range(1024):
        planes = [unpack(v[k:k+128]) for k in range(j*384,j*384+384,128)]
        for i,(x,y,h) in enumerate(zip(*planes)):
            z = x+16*y+256*h
            assert -2184<=z<=1911 and digits(z)==(x,y)
            w = 1 if i%4==0 else 2
            lo += w*x*x
            mid += w*y*y
            both += w*x*x*y*y
    a,b,c = [F(s,224*1024) for s in (lo,mid,both)]
    counts = list(map(int,Path(name+".counts").read_text().split()))
    assert len(counts)==8
    rank = rank15(name) if name in {"constant","alternating","field"} else "-"
    print(name,min(counts),*(round(1000*x) for x in (a,b,a+b,c,c-a*b)),rank,sep="\t")

if __name__=="__main__":
    hashes = json.loads((HERE.parent/"reference/profiles.json").read_text())
    print("case\tmin_rows\tlow_milli\tmiddle_milli\tsum_milli\toverlap_milli\tcov_milli\tperiod15_rank_certificate")
    for name in CASES:
        assert energy(name)[0]==hashes[name]["sha256"]
        observe(name)

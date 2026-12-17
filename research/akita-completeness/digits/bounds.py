from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

from masks import pairs,dependent
from spectrum import UNIT,up,prices

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"mixed"))
from moments import ideal_bits,Q,bits

def dyadic(x):
    return F(up(x*UNIT,1),UNIT)

def power(x,n):
    assert n>0 and (n&(n-1))==0
    while n>1:
        x = up(x*x,UNIT)
        n //= 2
    return x

@lru_cache(None)
def price(mode,d,label,n,tilt):
    assert 0<tilt<1000 and d in (2,4,6)
    strong = mode in ("joint","parity")
    assert (mode in ("joint","window") and n==1024) or (mode=="rows" and n in (64,128)) or (mode=="parity" and n==512)
    counts = pairs(d) if strong else dependent(d)
    c,b,vals,a,low_modes = prices(label,4 if strong else 2*d,2*(len(counts)-1))
    def test(x):
        return power(UNIT+up(tilt*x*c.denominator,1000*c.numerator),n)
    value = F(sum(p*test(v) for p,v in zip(counts,vals)),sum(counts)*UNIT)
    if low_modes:
        value += F(test(a),UNIT*2**(98*(d//2 if strong else 1)))
    words = 16*n*(d if strong else 1)
    assert (2**32-Q)*words<Q
    rho = F(Q,Q-(2**32-Q)*words)
    return dyadic(value*rho)

def comparison(mode,d,label,target,tilt):
    s = F(tilt,1000)
    c,b,_,_,_ = prices(label,4,0)
    assert c<target<=b
    h = 1024*target//b
    lower = (1-s)**(1024-h)*(1-s+s*b/c)**h
    if mode=="parity":
        a = price(mode,d,label,512,tilt)
        return a*a/lower,2
    if mode=="rows":
        a = price(mode,d,label,128,tilt)
        b64 = price(mode,d,label,64,tilt)
        ratio = (a**7*b64**2)/lower
        return ratio,9
    return price(mode,d,label,1024,tilt)/lower,1

def certificate(mode,d,label,target,tilt):
    ratio,k = comparison(mode,d,label,target,tilt)
    if ratio>=1:
        return 0,0
    block = bits(ratio)//k
    if k==1:
        u = dyadic(ratio)
    elif mode=="rows":
        u = F(1,2**block)+F(8*d,2**128)
    else:
        u = F(1,2**block)
    if mode in ("joint","parity","window"):
        u += F(49,2**128)
    if u>=F(1,2):
        return block,0
    return block,ideal_bits(u)

if __name__=="__main__":
    print("geometry\tdraws\tstatistic\tthreshold\ttilt_milli\tproduct_bits\tideal_bits")
    for line in (Path(__file__).parent/"tests.tsv").read_text().splitlines()[1:]:
        mode,d,label,target,s = line.split()
        data = (mode,int(d),label,int(target),int(s))
        b,i = certificate(*data)
        assert i>0
        print(*data,b,i,sep="\t")

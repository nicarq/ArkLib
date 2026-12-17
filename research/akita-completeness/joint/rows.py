"""Joint T2 energy from three full observations or seven locally exposed blocks."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import sys
from tails import Q,bits,tail

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'carry'))
import blocks


def digit_bound(n,v,limit):
    def B(w):
        return sum(v**(w*j*j) for j in range(-8,8))/16
    assert n%4==0 and v>1
    power=tail.up(F(2**32,Q)**4*B(1)**8*B(2)**24/v**(limit//(n//4)))
    return power**(n//4)


def report():
    _,_,t=blocks.maps()
    assert all(t[b]==[4+(b-16)*8,13+(b-16)*8] for b in range(16,23))
    z=16384
    triple=F(20*Q**192*33**(2*3*z),Q**z)
    assert triple*comb(7,3)<F(1,2**22000)
    exposed=set()
    occupied=set()
    for r in range(4,60):
        k=43*r
        pos,d=divmod(k,5)
        assert 0<pos<512 and 128**d<Q//2 and pos not in occupied
        occupied.add(pos)
        row,j=divmod(6*k,256)
        assert row==r and j==2*r
        exposed.add(j)
    assert len(exposed)==56 and 256*60==6*2560
    first,last=16*1024-15808,23*1024-15808
    assert first==4*128+64 and last==60*128+64
    count=(last-first-64)*16
    assert count==55*2048+1024
    assert F(2**32,Q)**count < 2
    free=[sum(64*i+j//16 not in exposed for j in range(960)) for i in range(10)]
    assert min(free)>=400
    rank=F(20*7*2,16**64)
    assert rank<F(1,2**247)
    data={}
    for g,prob,limit,v in [(3,triple,1296000,29),(7,rank,2870000,20)]:
        p=digit_bound(g*1280,F(10000+v,10000),limit)
        u=F(1009,1000)*(prob+p)
        data[g]=dict(outputs=g*10,limit=limit,rank_bits=bits(prob),tail_bits=bits(p),
                     uniform_bits=bits(u),ideal_bits=(7*bits(u)-2)//8)
    return dict(rows=data,unexposed=free,prefix_scalars=count)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=2))

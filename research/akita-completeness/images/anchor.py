"""Marginal and joint tails for the row proved by setup rank."""
from fractions import Fraction as F
import json
from mixing import bits, lane
from scan import p

def estimate(n,u,i,partial):
    theta=F(i,100000)
    a=theta*(u-896*n)/512
    decay=p.exp_down(a)
    mgf=p.t.tail.uniform_T_factor(theta)
    tail=mgf**(32*n)/decay**512
    exceptions=F(1,2**7677)
    if partial:exceptions+=F(1,2**242)
    if n>int(partial):exceptions+=F(1,2**294)
    uniform=5*tail+exceptions
    rate=F(1009,1000)*p.rate(bits(uniform))
    return dict(images=n-int(partial),partial=partial,threshold=u,theta_1e5=i,
        uniform_raw_bits=bits(tail),uniform_bits=bits(uniform),ideal_bits=bits(rate))

def report():
    assert 32*lane(16,9)*2<F(1,2**242)
    assert 8*3*2<64
    assert F(2**32,p.Q)**8192<2
    entries=[estimate(*x) for x in [(1,187000,433,True),(4,600000,215,False),
        (5,750000,215,True),(8,1120000,155,False),(9,1250000,148,True)]]
    assert min(x['ideal_bits'] for x in entries)>185
    return dict(tails=entries,residual=24950000-11000000-1300000-49152-1250000)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(report(),indent=1))

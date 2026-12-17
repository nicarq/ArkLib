"""Separate marginal comparisons for small numbers of nonzero rows."""
import json
from fractions import Fraction as F
from mixing import bits
from scan import p

CAP=224*(6*16**2+4)
C=49152

def margin(k,c,limit,i):
    budget=limit-11000000-1300000-C
    t=F(i,10**6)
    n=8*k
    gap=budget-CAP*k-896*n
    decay=p.exp_down(t*gap/512)
    powered=2**c*p.t.tail.uniform_T_factor(c*t)**(32*n)*p.up(1/decay)**(512*c)
    b=bits(powered)//c
    risk=F(1009,1000)*p.rate(b)
    joint=risk+F(971,1000)**4096+sum(F(1,2**j) for j in [204,200,237,6906])
    assert bits(joint)>=170
    return dict(active=k,groups=c,limit=limit,i=i,uniform_bits=b,
                ideal_bits=bits(risk),joint_bits=bits(joint))

def report():
    assert CAP==344960
    hard=[]
    for k in range(1,8):
        m=(24200000-C-9*k*CAP)//(2*224*256)
        assert 2*224*256*m+9*k*CAP+C<=24200000
        assert 2*224*256*(m+1)+9*k*CAP+C>24200000
        hard.append(dict(active=k,positions=m))
    assert 4*9*CAP+C+11000000+1300000<=24950000
    return dict(deterministic=hard,partial_cap=CAP,
        groups=[margin(k,c,lim,i) for k,c,lim,i in [(6,48,24200000,112),(7,32,24200000,101),
         (8,10,24200000,167),(7,56,24950000,75),(8,20,24950000,118),(9,4,24950000,262)]])

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(report(),indent=1))

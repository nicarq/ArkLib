"""Moment bounds over the nonzero extension-field frequencies."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

q=2**32-99
Q=q**4
EPS=F(1,512)
ONE=F(1)

def bits(x):
    if x>=1:return 0
    assert x>0
    b=x.denominator.bit_length()-x.numerator.bit_length()
    return b-int(x*2**b>=1)

@lru_cache(None)
def moment(a,d,k):
    if d==0:return F(1,2**(a*k))
    if k==1:return moment(a,d-1,2)
    return moment(a,d-1,2*k)+F(comb(k,2),2**127)*moment(a,d-1,k-1)

def l1(a,d):
    return (Q-1)*F(Q-1,Q-2)**(d-1)*moment(a,d-1,1)

def lane(a,d,kill=True):
    main=l1(a,d)/EPS
    one=F(2*d,Q)*min(ONE,l1(a,d-1)/EPS)
    two=comb(d,2)*F(2,Q)**2
    lost=F(9-d,Q) if kill else F()
    return min(ONE,main+one+two+lost)

def repeated():
    low=11*7*28*6*11**2
    m=10**24
    assert 15*sum(32**i for i in range(6))<q//2
    prob=F(Q-1,Q)**8*F(m,Q)
    assert low==1565256
    assert prob>F(1,2**49)
    return dict(P_lower=low,choices=m,probability_lower_bits=49)

def arbitrary():
    one=F(2**32,q)*6*F(171,2)+4
    assert one>16**2+1
    mean=12*224*(one+F(8*1540,Q))
    return dict(expected_P_ceiling=-(-mean//1),maximum_P=12*224*1540)

def report():
    assert Q*2**127<(Q-1)**2
    assert (1+EPS)**384 < F(9,4)
    rows=[]
    for d,a in [(9,16),(9,8),(9,6),(9,5),(8,16),(8,12),(7,16),(6,16),(5,16)]:
        rows.append(dict(axes=d,collision_bits=a,nondegenerate_l1_bits=bits(l1(a,d)),
            one_row_bad=bits(32*lane(a,d)),one_row_active_bad=bits(32*lane(a,d,False)),
            full_bad=bits(384*lane(a,d)),full_active_bad=bits(384*lane(a,d,False))))
    return dict(field_size=Q,rows=rows,obstruction=repeated(),arbitrary=arbitrary())

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(report(),indent=1))

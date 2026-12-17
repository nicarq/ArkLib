"""Conditional improvement of the single partial's harmonic bound."""
from pricing import t,one,F,up,expu
from harmonic import envelope
from decimal import Decimal as D,getcontext
from math import ceil
import json
getcontext().prec=60

def report():
    q=t.q
    eps=F(2,q**6)+F(117,q**8)
    def milli(value):
        v=D(value.numerator)/D(value.denominator)
        return ceil(1000*v.ln())
    out=[]
    for i in (450,500,550,600,650,700,780,880,1100,1550):
        x=F(i,10**6)
        a,c=envelope(x)
        b,d=envelope(2*x)
        new=up(a**32*b**96+eps*c**32*d**96)
        old,_=one(x)
        if i==600:assert new<expu(F(28)) and old>expu(F(55)) and new*expu(F(27))<old
        out.append(dict(tilt_ppm=i,earlier_milli_nats=milli(old),conditional_milli_nats=milli(new)))
    return out
if __name__=='__main__':print(json.dumps(report(),indent=1))

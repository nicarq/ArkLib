"""A lower bound in the independent uniform reference law only."""
import json
from fractions import Fraction as F
from math import factorial,ceil
import four
from certificate import expu,q,pow2,up
T=F(74,10**6)
N=72
LOW=8340848
HIGH=8420000
def down(x):
    return F((x*2**100)//1,2**100)
def lower_exp(x):
    assert 0<=x<=1
    return down(sum(x**j/factorial(j) for j in range(22)))
def group(y):
    lo=[lower_exp(T*v) for v in y]
    hi=[expu(T*v) for v in y]
    den=sum(lo)
    mid=down(sum(a*v for a,v in zip(lo,y))/sum(hi))
    wide=up(sum(a*v for a,v in zip(hi,y))/den)
    var=up(sum(a*(v-mid)**2 for a,v in zip(hi,y))/den)
    return down(den/len(y)),mid,wide,var
def report():
    m_lo=m_hi=variance=F(0)
    Z=F(1)
    for w,n in [(1,32*N),(2,96*N)]:
        for nums,repeat in [(range(-16,16),6),([0,1,1,2],1)]:
            count=n*repeat
            z,m,M,v=group([w*i*i for i in nums])
            m_lo+=m*count
            m_hi+=M*count
            variance+=v*count
            per=down(z**64)
            assert count%32==0
            Z*=per**(count//64)*z**(count%64)
    assert LOW<m_lo<=m_hi<HIGH
    rejected=F(N*128*(2**32-q),2**32)*expu(3080*T)
    mass=down(1-variance/(variance+(m_lo-LOW)**2)-variance/(variance+(HIGH-m_hi)**2)-rejected)
    lower=down(down(Z)*mass/expu(T*HIGH))
    assert lower>pow2(-12)
    return dict(model='independent uniform field coordinates',rings=N,threshold=LOW,upper=HIGH,
        mean_floor=int(m_lo),mean_ceiling=ceil(m_hi),variance_ceiling=ceil(variance),
        excluded_upper_per_million=ceil(rejected*10**6),tilted_mass_lower_per_million=int(mass*10**6),
        lower_per_billion=int(lower*10**9),lower_exponent=12)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

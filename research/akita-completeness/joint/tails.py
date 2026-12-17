"""Directed joint tail certificates for the fp32 dense L3 challenge experiment."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import exp, factorial, log2
import json
import sys
from support import E, bounds, pair

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selection'))
import tail

P=F(1,112)
A=F(1,341)
R=F(319,500)
MEAN=9805824
TAIL=86016
M=38192
Q=2**32-99
ZERO=F(0)

def bits(p):
    if p>=1: return 0
    b=p.denominator.bit_length()-p.numerator.bit_length()
    return b-int(p*2**b>=1)

def even_bounds():
    return (ZERO,A**2,3*P*(4*A)*A,
            A**4+6*P*A**2+3*P**2*(4*A)**2+4*P**2*(12*A)*A)


@lru_cache(None)
def errors(n,e,b,pure):
    v=bounds(n,e,b)
    assert n>e and 0<=pure<=n-e and len(v)<=64
    one=R**max(v[0],31*pure+n-e-pure)
    odd=max(one,R**v[0])
    pair_sum=ZERO
    four_sum=ZERO
    for m,w in v.items():
        if m==0: continue
        pair_sum+=R**w*2*E[m].get(2,0)*P**2
        four_sum+=R**w*24*E[m].get(4,0)*P**4
    parities=(one,max(one,pair_sum),max(odd,pair_sum),
              max(odd,pair_sum,four_sum+6*P*pair_sum))
    return tuple(tail.up(a+d) for a,d in zip(parities,even_bounds()))


@lru_cache(None)
def mgf_factors(u,combined,colors):
    t=F(u,10**6)
    x=t*M
    three=[x**j/factorial(j) for j in range(4)]
    coeff=[*three,tail.exp_upper(x)-sum(three)]
    assert colors in [1,2,3,6]
    late=tail.uniform_T_factor(t*colors)**(6//colors) if combined else F(1)
    return coeff,late


@lru_cache(None)
def approximate(u,combined,colors):
    t=u/10**6
    x=t*M
    coeff=[1,x,x*x/2,x**3/6]
    coeff.append(exp(x)-sum(coeff))
    avg=lambda w:sum(exp(t*colors*w*i*i) for i in range(-16,16))/32
    late=(avg(1)**6*avg(2)**18)**(6//colors) if combined else 1
    return coeff,log2(late)


@lru_cache(None)
def decay(u,limit,combined):
    base=MEAN+(TAIL if combined else 0)
    a=F(u*(limit-base),10**6*512)
    assert 0<a<6
    return sum(a**j/factorial(j) for j in range(40))


@lru_cache(None)
def candidate(err,limit,combined,colors):
    moms=tail.moments(err)
    vals=[float(z/M**i) for i,z in enumerate(moms)]
    def cost(u):
        cf,x=approximate(u,combined,colors)
        return u/10**6*(limit-MEAN-(TAIL if combined else 0))*log2(exp(1))-512*(log2(sum(
            a*b for a,b in zip(cf,vals)))+x)
    return max(range(1,286,3),key=cost)


def fixed(err,limit,combined,colors):
    u=candidate(err,limit,combined,colors)
    cf,late=mgf_factors(u,combined,colors)
    raw=tail.moments(err)
    assert all(x>=0 for x in raw)
    group=tail.up(sum(x*y/M**j for j,(x,y) in enumerate(zip(cf,raw))))
    assert group==tail.mgf(F(u,10**6),err)
    scale=tail.up(F(2**32,Q)**64)
    factor=tail.up(scale*group*late/decay(u,limit,combined))
    return u,bits(factor**512)


def bands(n,e,limit,combined,sites=512,step=4,stop=248,pure=1,colors=1):
    assert stop%step==0 and n<=4
    total=ZERO
    record=[]
    for b in range(step,stop+1,step):
        mass=min(F(1),F(sites,2**(b-step)))
        err=tuple(map(max,zip(*(errors(n,i,b,pure) for i in range(e+1)))))
        theta,exponent=fixed(err,limit,combined,colors)
        total+=mass*F(1,2**exponent)
        record.append([b,theta,exponent,bits(mass*F(1,2**exponent))])
    cutoff=F(sites,2**stop)
    upper=F(1009,1000)*26*(total+cutoff)
    return dict(rows=n,max_even=e,pure=pure,colors=colors,site_types=sites,threshold=limit,includes_T=combined,
                uniform_bits=bits(upper),ideal_bits=(bits(upper)*7-2)//8,
                low_band=min(record,key=lambda r:r[-1]),bands=record)


def l4():
    E4=24200000
    assert 11000000+1100000000+2*110000000<=1300000*1024
    assert 11000000*1100000000==110000000**2
    assert 22200000+1300000+650000+49152<=E4
    assert 22250000+1300000+600000+49152<=E4
    assert F(26*1009,1000)*2**211<sum(F(150)**j/factorial(j) for j in range(501))
    uniform=F(1,2**202)+F(1,2**204)+F(1,2**211)+F(1,2**245)
    assert uniform<F(1,2**201)
    assert F(1,2**175)+F(971,1000)**4096+F(1,2**237)<F(1,2**170)
    assert uniform * F(4096,26) < F(1,2**193)
    assert (2**10-11)*2**23 < 4*2**31
    assert F(11,4)**4 < 64 and (9*193-6)//10==173
    assert F(1,2**173)+F(971,1000)**4096<F(1,2**172)
    return dict(U=11000000,U_plus_T=22200000,three_groups_U_plus_T=22250000,three_groups_P=600000,
                weighted_z=1100000000,H=1300000,P=650000,C=49152,
                uniform_bits=201,ideal_bits=175,combined_exhaustion_bits=170,l4_alone_bits=172)


def report():
    assert sum(bool(sum(x.get(k,0) for k in range(1,5))) for x in E.values())==29
    assert sum(sum(x.get(k,0) for k in range(1,5)) for x in E.values())==11017632
    assert pair==244263468539790
    assert tail.geometry()['T2_scalar_count']==32768
    out={}
    for n,pure,limit,colors in [(3,0,11000000,1),(3,0,22200000,1),(3,0,22200000,2),
                              (3,0,22250000,3),
                              (3,3,22000000,1),(4,1,22000000,1),(2,2,22200000,2)]:
        key=f'{n}-{pure}-{limit}-{colors}'
        out[key]=bands(n,n-max(pure,1),limit,limit>15000000,pure=pure,colors=colors)
    assert out['3-0-11000000-1']['uniform_bits']>=204
    assert out['3-0-22200000-2']['uniform_bits']>=202
    assert out['3-0-22250000-3']['uniform_bits']>=202
    return dict(moments=out,combined=l4())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

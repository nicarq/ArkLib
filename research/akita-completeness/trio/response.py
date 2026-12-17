"""Joint response plus three rows with fixed fractional weights."""
import json,sys
from math import ceil
from functools import lru_cache
from certificate import (q,Q,F,DENS,mix,mgf,partial,expu,up,bits,pow2,cap,
     clipped,root,transfer,ROOT,window)
sys.path.insert(0,str(ROOT/'images'))
from scan import p,grid

LIMIT=14200000
TILTS={
    2:[212,211,202,187,181,170,163,157,157,151,115,121,133,145,151,157,157,163,163],
    1:[203,202,193,181,169,163,157,151,145,145,103,109,121,133,139,145,145,145,151],
    0:[200,199,183,171,159,153,147,141,137,131,91,95,107,119,125,131,131,131,137]}

def ranges():
    out=[]
    missing=set()
    for a in range(4):
        rows=set(range(162,226))
        blocked={i for i in rows if i%10==a}
        spare={164,165,166} if a==2 else {167,168,169} if a==3 else set()
        assert not (blocked&spare or missing&(blocked|spare))
        missing.update(blocked|spare)
        reads=set(range(a*1024,(a+1)*1024))
        for i in (rows-blocked)|{226,227,228,229}|({161} if a==0 else {160}):
            b,r=divmod(i,10)
            assert reads.isdisjoint(1024*r+j for j in window(r,b))
        out.append(dict(pair=[2*a,2*a+1],blocked=sorted(blocked),reserve=sorted(spare)))
    assert len(missing)==32
    assert len(set(range(162,226))-missing)==32
    return out

@lru_cache(None)
def pair(t):
    z=mgf(2,t)+pow2(-1500)*expu(2*224*1023*t)
    return up(z),clipped(2,t)

@lru_cache(None)
def anchor(b,i):
    if b>0:return p.t.tail.mgf(F(i,10**6),p.envelope(b,1))
    return p.variance_bound(i,-b)

def classes():
    def fail(d):return 8*(Q-1)*F(Q-1,Q-2)**d*mix.moment(16,d,1)
    bad=F(18,Q)+4*mix.lane(16,7)+fail(5)
    return {2:0,1:bits(fail(4)),0:bits(bad)}

@lru_cache(None)
def nonresponse(h,i):
    d=98 if h else 92
    a=d-16
    t=F(a*i,100*10**6)
    assert t>0
    group,img8=pair(t*100/16)
    assert t*100/16< F(12,10000)
    images=up((group**6*img8**4)**16*mgf(4,t)**100)
    parts=up(partial([1],t*100/8)**8*partial([2]*h,t*100/28)**28)
    gap=LIMIT-9805824-(25+h)*115808-(2-h)*344960
    return up(images*parts*expu(-t*gap)**100)

def bound(b,h,i):
    d=98 if h else 92
    a=d-16
    j=ceil(F(i*a,d))
    v=up(anchor(b,i)**a*anchor(b,j)**d)
    assert anchor(b,j)>=1
    z=up(DENS**4*root(nonresponse(h,i)*v**256,100))
    return bits(z)

def scalar_mean(modulus):
    def prefix(z,s):
        n,r=divmod(z+16*((s-1)//31),32*s)
        a,b=divmod(r,s)
        values=[((j+16)%32-16)**2 for j in range(32)]
        return n*s*sum(values)+s*sum(values[:a])+b*values[a]
    hi=modulus//2
    return F(sum(prefix(hi+1,32**j)-prefix(-hi,32**j) for j in range(7)),modulus)

def report():
    assert F(2**32,q)**(70*128)<DENS
    assert (12288-8192)//2-1500>=548
    assert 6*pow2(-548)+pow2(-243)+pow2(-294)+pow2(-7677)+12*70*pow2(-15872)<pow2(-220)
    rates=classes()
    rows=[]
    pre=pow2(-220)+4*DENS*cap(2)
    joint=transfer(pre)
    for h in (2,1,0):
        total=F()
        prev=0
        terms=[]
        for b,i in zip(grid,TILTS[h],strict=True):
            mass=pow2(-prev)
            if b>0:prev=b
            else:mass=min(mass,p.challenge_mass(-b))
            k=bound(b,h,i)
            assert k>6
            pay=p.rate(k)*mass*pow2(-rates[h])
            total+=pay
            terms.append(dict(band=b,tilt=i,uniform_bits=k,charged_bits=bits(pay)))
        rate=total*F(1009,1000)*4096
        joint+=rate
        rows.append(dict(strong=h,endpoint_bits=rates[h],ideal_bits=bits(rate),bands=terms))
    assert bits(joint)>=170
    remaining=24950000-1300000-49152-LIMIT
    mean=scalar_mean(q)
    assert mean<517
    return dict(uniform_reference_mean_9_rows=ceil(81*224*mean),uniform_reference_mean_11_rows=ceil(99*224*mean),threshold=LIMIT,classes=rows,groups=ranges(),extra_bits=bits(transfer(pre)),joint_bits=bits(joint),
        fractions_of_170_millionths=ceil(joint*2**170*10**6),
        leftover=remaining,reference_upper=9*9*115808,over_reference=remaining-9*9*115808)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

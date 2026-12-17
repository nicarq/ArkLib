from functools import lru_cache
from fractions import Fraction as F
import json
import strata
import tails as t
import copylaw
from spectrum import peak

@lru_cache(None)
def envelope(b,count,sg=True):
    if count==1:return strata.err(b,1,0,1,sg)
    if count==2:
        return tuple(map(max,zip(*(strata.err(b,2,i,0,sg) for i in (0,1,2)))))
    return tuple(map(max,zip(*(copylaw.err(b,count,i) for i in (False,True)))))

def rate(x):
    k=max(0,(9*x-6)//10)
    return F(1,2**k)

def certificate(count,limit,colors,short=False,sg=True,detail=True):
    combined=limit>=20000000
    grid=([*range(8,161,8),*range(161,215),224,232] if short
          else list(range(4,233,4)))
    unif=ideal=F(1,2**grid[-1])
    record=[]
    last=0
    for b in grid:
        errors=envelope(b,count,sg)
        theta,k=t.fixed(errors,limit,combined,colors)
        u=F(1,2**(last+k))
        r=rate(k)/2**last
        unif+=u
        ideal+=r
        record.append([b,theta,k,last+max(0,(9*k-6)//10)])
        last=b
    early=F(1009,1000)
    result=dict(count=count,limit=limit,groups=colors,sign_test=sg,
        uniform_bits_26=t.bits(unif*early*26),
        ideal_bits_26=t.bits(ideal*early*26),ideal_bits_4096=t.bits(ideal*early*4096),
        minimum=min(record,key=lambda q:q[-1]))
    if detail:result['bands']=record
    return result


def report():
    from small import examples,charge
    assert charge(11000000,1100000000)<=1300000
    assert 22250000+1300000+600000+49152<=24200000
    assert t.tail.geometry()['T2_scalar_count']==32768
    assert F(11,4)**4<64
    data={}
    for count in (2,7,8):
        for limit,c in ((11000000,1),(22200000,2),(22250000,3)):
            item=certificate(count,limit,c,count!=2)
            data[f'{count}-{limit}']=item
            key='ideal_bits_26' if count==7 else 'ideal_bits_4096'
            assert item[key]>=(171 if limit==11000000 else 172)
            if count==2:assert item[key]>=176
    for n,u,cut in ((1,16000000,182),(1,15700000,174),(6,12500000,173),(7,12500000,175)):
        item=certificate(n,u,1,True)
        data[f'{n}-{u}']=item
        assert item['ideal_bits_26' if n==6 else 'ideal_bits_4096']>=cut
    diagnostic=[certificate(1,22200000,2,True,detail=False),certificate(2,22200000,2,sg=False,detail=False),
        certificate(6,22200000,2,True,detail=False)]
    assert diagnostic[0]['ideal_bits_26']<170 and diagnostic[2]['ideal_bits_26']<170
    assert F(1,2**171)+F(1,2**172)+F(1,2**192)+F(1,2**200)+F(971,1000)**4096+F(1,2**237)<F(1,2**170)
    assert t.bits(F(1009*4096,1000)/2**216)>=200
    return dict(bands=data,diagnostics=diagnostic,
        atom_bits={k:t.bits(peak(k)) for k in (4,5,6,7,8)},few=examples())

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

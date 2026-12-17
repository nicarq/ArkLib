"""Substitute the two-plane exponential estimate into the existing ten-row integration."""
from planes import old as t, F, expu, up, pow2, bits, root, ceil, envelope, C0, C1, T1, D, cross
from functools import lru_cache
import json
@lru_cache(None)
def tag(b,u):
    v=envelope(b,1,u*F(1025*10**6,1024))
    s=u/512
    return v['initial'],up(v['a']*s*s*cross.B/u),up(v['second']/u)
@lru_cache(None)
def row(h,mode,e,extra,p11,idx,b):
    i=t.tilt(b,h,idx,mode,e,extra,4)
    if h==4 and mode==1 and idx<10:i=[171,171,171,171,168,166,164,162,161,161][idx]
    x,y,w=t.WEIGHTS[h]
    d=100-y//4
    a=d-x
    tilt,base,old=t.moment(b,h,mode,i,e,extra,p11,4)
    assert tilt==F(i*a,10**8)
    oldv=t.anchor(b,i)**a*t.anchor(b,ceil(F(i*a,d)))**d
    g,p,q=tag(b,tilt*100/a)
    j,r,s=tag(b,tilt*100/d)
    newv=g**a*j**d
    ratio=up(root(up(newv/oldv)**256,100))
    mgf=up(old*ratio)
    alpha=max(p,r)
    beta=max(q,s)
    slope=up(F(1,1024)+alpha+beta*C1+F(D,2048*T1))
    fixed=up(base+9576+beta*C0+F(T1,2048))
    return i,tilt,mgf,slope,fixed

def cases():
    for h,mode,e,extra,p11 in t.cases():
        prev=0
        for idx,b in enumerate(t.r.grid):
            m=pow2(-prev)
            if b>0:prev=b
            else:m=min(m,t.r.p.challenge_mass(-b))
            yield h,mode,e,extra,p11,idx,b,m
def evaluate(limit,price,groups=0,attempts=4096,detail=False):
    total=t.PRE+t.END+pow2(-184)
    terms=[]
    peak=0
    for h,mode,e,extra,p11,idx,b,m in cases():
        i,tilt,mgf,slope,fixed=row(h,mode,e,extra,p11,idx,b)
        peak=max(slope,peak)
        if price<slope:raise ValueError('slope')
        if groups:
            mgf=up(mgf*root(t.mgf(18,groups*tilt),groups))
            fixed+=t.MEAN
        bound=up(mgf*expu(tilt*(fixed-limit)))
        charge=t.transfer(bound)*m*pow2(-e)*attempts
        total+=charge
        terms.append([h,mode,e,idx,b,i,ceil(slope*10**12),ceil(fixed),bits(bound),bits(charge)])
    result=dict(limit=limit,price_ppm=ceil(price*10**6),peak_ppm=ceil(peak*10**6),
                extra_group=groups,attempts=attempts,bits=bits(total),millionths=ceil(total*2**170*10**6),
                worst=min(terms,key=lambda r:r[-1]))
    if groups:
        union=total+F(971,1000)**4096
        result.update(max_raw=(24950000-49152-limit)//price,with_exhaustion=bits(union))
    if detail:result['terms']=terms
    return result
def report():
    p=F(989,10**6)
    assert cross.REC*4096*root(pow2(24)*(cross.DEN*pow2(-218))**11,12)<pow2(-184)
    primary=evaluate(21960000,p,detail=True)
    extra=evaluate(24050000,p,groups=1,detail=True)
    assert primary["bits"]>=173 and extra["with_exhaustion"]>=170
    old=json.loads(((cross.ROOT/'row4'/'bounds.json')).read_text())
    assert old['selected']['limit']==21940000
    return dict(ten=primary,conditional=extra,remaining=[
        dict(raw=w,available=24950000-49152-primary['limit']-ceil(p*w),
             above_mean=24950000-49152-primary['limit']-ceil(p*w)-t.MEAN)
        for w in [752500000,850000000,extra['max_raw'],964638599,996000000,1100000000]])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))

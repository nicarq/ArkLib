"""Outward arithmetic for the partials and image ranks across all twelve rows."""
from partial import prev,t,F,up,root,pow2,expu,bits,one,MAX,SPANS
from functools import lru_cache
from math import ceil
import json

from ten_joint import tag, C0, C1, T1, D
@lru_cache(None)
def tilted(h,mode,e,extra,p11,b,i):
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

@lru_cache(None)
def extra(h,e,u,old_images=False):
    x=t.WEIGHTS[h][0]
    def grid(s):
        return t.mgf(8,s*100/x)
    four=t.partial(u,h,e,4)
    if e!=0:return expu(2*MAX*u),0,0
    choices=[(expu(2*MAX*u),0,0)]
    for w in ([10,15,20] if old_images else [30,35,40]):
        high=u*100/(100-w)
        old=t.partial(high,h,e,4)
        new,k=one(200*u/w)
        factor=up(root(up(old**(100-w)*new**w),100)/four)
        if old_images:
            change=up(grid(high)**(100-w)/grid(u)**100)
            factor=up(factor*root(up(root(change,100)**(4*x)),100))
        choices.append((factor,w,k))
    return min(choices)

@lru_cache(None)
def detail(h,mode,e,side,p11,idx,band,images):
    i=t.tilt(band,h,idx,mode,e,side,4)
    if e==0 and idx<10:i=(138 if images else 161)-idx
    i,u,v,d,f=tilted(h,mode,e,side,p11,band,i)
    x=t.WEIGHTS[h][0]
    a,w,k=extra(h,e,u,not images)
    delta=root(t.mgf(4,u*100/x)**(4*x),100) if images else F(1)
    return i,u,up(v*a*delta),d,f,w,k

def evaluate():
    mass=pow2(-184)+t.END+t.PRE+t.transfer(SPANS)
    def calculation(limit,images,show=False):
        total=mass
        records=[]
        for h,mode,e,side,p11,idx,b,m in prev.cases():
            i,u,v,d,f,w,k=detail(h,mode,e,side,p11,idx,b,images)
            assert d<=F(989,10**6)
            fixed=f+(18 if images else 2)*t.BASE
            z=up(v*expu(u*(fixed-limit)))
            risk=t.transfer(z)*4096*m*pow2(-e)
            total+=risk
            records.append([h,mode,e,idx,b,i,w,k,ceil(d*10**12),ceil(fixed),bits(z),bits(risk)])
        out=dict(limit=limit,bits=bits(total),millionths=ceil(total*2**170*10**6),
                 worst=min(records,key=lambda r:r[-1]))
        if images:
            out.update(max_raw=(24950000-49152-limit)*10**6//989,including_retry=bits(total+F(971,1000)**4096))
        if show:out['records']=records
        return out
    return calculation

def report():
    calc=evaluate()
    def fixed_w(w):
        limit=24950000-49152-ceil(F(989*w,10**6))
        result=calc(limit,True)
        return [w,limit,result['including_retry'],24520000-limit]
    return dict(at_full_rank=[fixed_w(w) for w in [385083923,500000000,752500000,860311425,996000000,1100000000]],
                ten_images=calc(22630000,False,True),all_images=calc(24520000,True,True),
                sensitivity=[calc(n*10000,n>=2400) for n in [2261,2262,2264,2450,2451,2453,2454]])

if __name__=='__main__':print(json.dumps(report(),indent=1))

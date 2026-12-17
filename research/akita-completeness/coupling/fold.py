"""A shared setup prefix with nonzero rejection probability."""
from pathlib import Path
from collections import Counter
from math import comb
from fractions import Fraction as F
import sys,json,hashlib
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'rawjoint'))
import realized as r
p=r.p
def coins(a=16,b=47):
    coins=p.coins()
    x=sum(d*16**i for i,d in enumerate(p.FLAT))
    for i in range(10):
        for k in range(a,b):
            key=str(128*(1024*i+235)+4*(k%16)+k//16)
            assert key not in coins['setup']
            coins['setup'][key]=x%p.Q
    return coins

def source(c):
    logs,main,raw,_=p.audit.replay(c)
    rows=[tuple(x if x<128 else x-256 for x in raw[i:i+128]) for i in range(0,len(raw),128)]
    groups=Counter(rows[9*512+384:9*512+464])
    assert sorted(groups.values())==[10,70]
    return rows,groups,hashlib.sha256(raw).hexdigest(),hashlib.sha256(main).hexdigest()
def energy(y,cs):
    return tuple(sum(y[(i-k)%128]*(1 if k<=i else -1)*v for k,v in cs) for i in range(128))
def totals(g,s):
    w=u=h=0
    for y,n in g.items():
        z=energy(y,s)
        for i,v in enumerate(z):
            c=n*(1+(i%4!=0))
            a,b=r.split(v)
            w+=v*v*c
            u+=a*a*c
            h+=b*b*c
    return w,u,h
SIZE=2**129
TARGETS=[752500000,860311425,964638599,996000000,1100000000,1350000000,1397000000]

def rejects(g):
    x,= [u for u,n in g.items() if n==70]
    y,= [u for u,n in g.items() if n==10]
    assert all(7*a==8*b for a,b in zip(x,y))
    sites=[i for i,u in enumerate(x) if abs(u)==16]
    assert sites==list(range(16,47)) and set(x)=={0,-8,-16}
    out={}
    for i in range(128):
        cs=tuple(sorted(((i-j)%128,(-1 if i>=j else 1)) for j in sites))
        rank=sum(comb(j,k+1) for k,(j,_) in enumerate(cs))
        if rank>=2**98:continue
        assert cs not in out and energy(x,cs)[i]==496
        out[cs]=totals(g,cs)
    assert len(out)==96
    assert not any(tuple((k,-e) for k,e in cs) in out for cs in out)
    return out

def project(g,bad):
    x,=[u for u,n in g.items() if n==70]
    y=[-v//8 for v in x]
    a=energy(y,tuple((i,1) for i in range(31)))
    a=[(z+6)//12 for z in a]
    w=[1,2,2,2]*32
    den=sum(i*i*j for i,j in zip(a,w))
    c=[sum(i*j*v for i,j,v in zip(a,w,energy(y,((k,1),)))) for k in range(128)]
    law=r.signed(tuple(map(abs,c)))
    exc=[4970*sum(c[k]*e for k,e in key)**2 for key in bad]
    rows=[]
    for t in TARGETS:
        above=sum(n for i,n in law.items() if 4970*i*i>den*t)
        loss=sum(z>den*t for z in exc)
        reverse=sum(z<=den*t for z in exc)
        a=above-loss+reverse
        assert a>0
        lower=130-a.bit_length()
        assert (a<<lower)>SIZE
        rows.append(dict(raw=t,projection_count=above,rejected=loss,reverse_added=reverse,pass_count=a,lower_power=lower))
    return rows

def statistics(mu,var,n,count,s,s2):
    mean=(n*mu-s)/(n-count)
    second=(n*(var+mu*mu)-s2)/(n-count)
    return mean,second-mean*mean

def report():
    c=coins()
    rows,g,sha,main=source(c)
    cols=Counter(tuple((i,y) for i,y in enumerate(rows[j::512]) if any(y)) for j in range(512))
    hot=range(384,464)
    assert all(not any(rows[9*512+j]) for j in range(512) if j not in hot)
    assert all(sum(any(x) for x in rows[j::512])==1 for j in hot)
    cap=max(sum(p.exposure_envelope(rows[j::512]+[(0,)*128]*(12-len(rows[j::512])))) for j in range(512) if j not in hot)
    assert cap==279
    b=rejects(g)
    hist=Counter(b.values())
    mu,v1,v2=r.moments(cols)
    m,s,t=r.moments(Counter({((9,u),):n for u,n in g.items()}))
    base=mu-m
    noise=v1+v2-s-t
    rsum=sum(a for a,_,_ in b.values())
    rsq=sum(a*a for a,_,_ in b.values())
    keep,spread=statistics(m,s+t,SIZE,len(b),rsum,rsq)
    joint=keep+base
    assert m>keep and noise>=0
    assert F(rsum,len(b))>1397000000
    pieces=[]
    for u in TARGETS:
        assert all(w>u for w,x,y in b.values())
        bound=F(noise+spread,noise+spread+(u-joint)**2)
        pieces.append(dict(raw=u,prob_upper_ppm=1+int(10**6*bound)))
    histo=[[w,x,y,c] for (w,x,y),c in sorted(hist.items())]
    return dict(source=sha,main=main,other_cap=cap,trial_size=SIZE,
                rejects=len(b),marginal_union=70*len(b),rejected_scores=histo,
                one_raw_mean=str(mu),one_variance=str(v1+v2),
                rejected_mean=str(base+F(rsum,len(b))),
                selected_mean=str(joint),selected_variance=str(noise+spread),
                raw_decrease=str(mu-joint),first_success_lower=project(g,b),given_success_upper=pieces)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))

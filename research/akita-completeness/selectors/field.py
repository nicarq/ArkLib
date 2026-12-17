from struct import iter_unpack
from point import q
zero=(0,0,0,0)
unit=(1,0,0,0)

def add(x,y):
    return tuple((a+b)%q for a,b in zip(x,y))
def scale(x,v):
    return tuple((a*v)%q for a in x)
def other(x):
    return add(unit,scale(x,-1))
def poly(x):
    a,b,c,d=x
    return (a-2*c,b-3*d,c,d)
def mul(x,y):
    t=[0]*7
    for i,a in enumerate(poly(x)):
        for k,b in enumerate(poly(y)):
            t[k+i]+=a*b
    for k in (6,5,4):
        t[k-2]+=4*t[k]
        t[k-4]-=2*t[k]
    a,b,c,d=t[:4]
    return ((a+2*c)%q,(b+3*d)%q,c%q,d%q)
def eq(point):
    weights=[unit]
    for r in reversed(point):
        weights=[mul(u,v) for u in weights for v in (other(r),r)]
    return weights

def coords(blob):
    x=list(iter_unpack('<4I',blob))
    assert len(x)==100 and all(max(e)<q for e in x)
    return x[:30],x[30:56],x[56:78],x[78:80],x[80:]

def tensor(tail,eta,rho):
    assert len(tail)==len(rho)
    v=[unit,zero,zero,zero]
    basis=[tuple(int(i==k) for k in range(4)) for i in range(4)]
    for r,b in zip(tail,rho):
        w=[zero]*4
        for x,y in ((r,b),(other(r),other(b))):
            for i,u in enumerate(basis):
                elt=mul(v[i],y)
                for j,c in enumerate(mul(u,x)):
                    w[j]=add(w[j],scale(elt,c))
        v=w
    out=zero
    for z,a in zip(v,eq(eta)):
        out=add(out,mul(z,a))
    return out

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"powers"))
from combine import CELLS,WS,W2,ceildiv,low_fourth,up_sqrt,raw_line

ONE=10**9
SCALE=10**15

def attenuation(x,y):
    gap=max(0,isqrt(x)-up_sqrt(y))
    m=gap**2//4096
    if not m:
        return SCALE
    den=1000*256
    v=ceildiv(SCALE*den,den+m)
    for _ in range(8):
        v=ceildiv(v*v,SCALE)
    return v

def errors(row,s):
    _,_,_,_,_,m,c,lo,pair=row
    def second(x):
        return (WS**2-W2)*attenuation(x,2*m+2*c)+W2*attenuation(x,4*m)
    three=WS**3*attenuation(lo,3*m+6*c)+3*W2*WS*attenuation(lo,9*m)
    cross=s*attenuation(lo,0)+27*WS*attenuation(lo,m)
    mixed=s*s*attenuation(pair,0)+2*s*27*WS*attenuation(pair,m)+683*second(pair)
    third=(s**3*attenuation(lo,0)+3*s*s*27*WS*attenuation(lo,m)
           +3*s*683*second(lo)+27**3*three)
    return (ceildiv(42*WS*cross,SCALE),ceildiv(42**2*WS**2*mixed,SCALE),
            ceildiv(42*WS*third,SCALE))

def harmonic(row):
    _,linear,matching,minimum,*_=row
    s=ceildiv(683*(W2*ONE+2*linear),2*ONE)
    cap=683**2*WS**4
    if minimum<0:
        return s,cap
    fourth=ceildiv(683**2*(3*W2**2*ONE**2+12*W2*linear*ONE+4*matching**2),4*ONE**2)
    return s,min(cap,fourth)

def mixed(low,par,row,saving,s):
    vx=low[3]
    qx=low_fourth(par)
    vh,qh=harmonic(row)
    qh+=s**4-4*s**3*saving+6*s*s*vh-4*s*844000*saving
    vh+=s*s-2*s*saving
    assert min(vh,qh)>=0
    cross,err,third=errors(row,s)
    v=min((up_sqrt(vx)+up_sqrt(vh))**2,vx+vh+2*cross)
    b=min(420*W2*vh+err,up_sqrt(qx*qh))
    q=qx+qh+6*b+4*up_sqrt(qx*b)+4*min(third,up_sqrt(qh*b))
    return v,q

def fourth(v,u,m,n):
    if not n:
        return u**4
    return u**4+ceildiv(4*u**3,1000)+6*v*n+8*m*n*up_sqrt(n)+4*n*n

def root4(x):
    return up_sqrt(up_sqrt(x))

def rawRoot(row,var):
    _,t,u=row
    assert 0<=u<=t*t
    if not var:
        return 0
    assert t>0
    q=ceildiv((18*t*t+232*u)*var**2,4*t*t)
    return root4(min(16*var**2,q))

def charges(base,noise,low,mid,high,tm,th,par,row,saving):
    h=min(CELLS,ceildiv(3*high[1]+37531648,126976))
    vh=0 if h==CELLS else ceildiv(9*high[2],126976**2)
    mh=rawRoot(th,vh)
    m,vm=raw_line(mid[1],mid[2])
    middle=rawRoot(tm,vm)
    v=up_sqrt(vh)+up_sqrt(vm)
    w=fourth(v*v,mh+middle,0,noise)
    u=base+h+9856+m
    yield "raw",u,CELLS-9856,low[3],w
    yield "cap",u+CELLS-9856,0,0,w
    if par:
        fl=low_fourth(par)
        w=fourth((v+up_sqrt(low[3]))**2,mh+middle+root4(fl),low[4],noise)
        yield "joint",u,0,0,w
    if row:
        for s in sorted({0,min(800,saving//2)}):
            vz,qz=mixed(low,par,row,saving,s)
            w=fourth((up_sqrt(vz)+up_sqrt(vh))**2,root4(qz)+mh,up_sqrt(vz),noise)
            yield "shift" if s else "split",base+h+9856+9632-s,7520,row[4],w

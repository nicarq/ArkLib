"""Two-sided affine bounds for simultaneous high and low response energy."""
from fractions import Fraction as F
from math import ceil,floor
from functools import lru_cache
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'row4'))
import ten as old
sys.path.insert(0,str(ROOT/'high'))
import rounding as cross
from certificate import expu,root,pow2,up,bits

M=38192
D=114688
TILT_P=(215,210,195,185,180,175,170,165,160,155,110,115,125,130,135,140,140,145,145)
TILT_N=(240,230,215,200,195,185,180,175,170,165,120,130,135,140,145,150,155,160,160)
ETA=F(3,20)
C0=cross.TRACE+304*cross.OP*(1+1/ETA)
C1=1+ETA
W0=1100000000
E0=C0+C1*W0
T0=40000
T1=11250000
CENTER=F(1025*9805824,1024)
rho=F(319,500)
def count(k):
    if k==16:return 254
    j=30//k
    return 2*(930//(2*j*31-k*j*(j+1)))
def correction(d):
    values=[]
    for b in range(2*d//3+1):
        n=2*(d-b)
        m=n-b
        mean=1 if not m else rho**m+(1-rho**m)*F(n,4*m)
        values.append(F(54,100)**b*min(1,F(512,416)*mean))
    return max(values)
@lru_cache(None)
def price(g):
    v=F(416,M**2)*sum((i*i-F(171,2))**2 for i in range(-16,16))/32
    v+=rho**31+rho**62+F(1,341**2)
    cost=F(1,4)+F(1733,1000)*37**2*cross.projection(31,2)
    k=86+127*cost+64
    a=0
    for j in range(g,17):
        n=count(j)-a
        a=count(j)
        assert n>=0
        k+=n*(86 if j<=4 else min(86,F(1733,1000)*83*cross.projection(2*j,2)))
        v+=F(416,224**2)*F(2048,10571)*n*correction(j)*rho**(2*j)
    return ceil(2*k),up(v)

@lru_cache(None)
def proxy(h,L,d):
    def term(w,p):
        f=max if d==1 else min
        return sum(expu(F(d*L*w*f(i,16-i)**2,M)) for i in range(p,16,2))/8
    return up(expu(-L*(h+F(d*19152,M)))*max(term(1,p) for p in [0,1])**32*
              max(term(2,p) for p in [0,1])**96)
def log_upper(x):
    assert 1<=x<2
    return up(sum((-1)**(j-1)*(x-1)**j/j for j in range(1,10)))

def envelope(b,d,i):
    t=F(i,10**6)
    x=t*M
    s=2*t/1025
    if d<0:h,L=F(42,100),234
    elif b<0:h,L=F(49,100),110
    elif b<=40:h,L=F(51,100),130
    else:h,L=F(1,2),120
    a=F(1,5) if b<=-7 and d>0 else F(1,6)
    c=2*a
    assert x<L
    k,v2=price(max(1,-b))
    u=x*h
    exp=expu(u)
    if b<0:
        m=1+x*rho**31+v2*(exp-1-u)/h**2
        j=v2*((exp-1)/h)**2
    else:
        v=old.raw(b)
        third=F(800,32)*sum((i*i-F(171,2))**3 for i in range(-16,16))
        m3=v[3]-(1-d)*third
        m=1+x*rho**31+v[2]*t**2/2+m3*t**3/6+v[4]*(exp-1-u-u*u/2-u**3/6)/(M*h)**4
        j=v[2]*t**2+m3*t**3+v[4]*((exp-1)**2-u**2-u**3)/(M*h)**4
    assert j>0 and m>=1
    m+=F(3,8)*x/(L-x)*exp*proxy(h,L,d)*expu(1/(4*a))
    lam=root(k*E0/(512*j),2)
    drift0=F(D,4)+37*cross.projection(31,1)*F(T0,2)
    drift1=37*cross.projection(31,1)*F(D,2*T0)
    c0=m+s*lam*j/2+s*drift0/512
    c1=F(1,512)*(s*drift1+s*k/(2*lam)+c*exp*s*s*k)
    p0=up(c0+c1*E0)
    slope=c1*C1/p0
    log0=log_upper(p0)-slope*W0
    return dict(k=k,t=t,h=h,L=L,a=a,log0=log0,slope=slope,p0=p0,initial=up(c0),second=up(c1))

def line(index,b,d,last):
    i=(TILT_P if d>0 else TILT_N)[index]
    v=envelope(b,d,i)
    t=v['t']
    s=2*t/1025
    m=pow2(-last) if b>0 else min(pow2(-last),old.r.p.challenge_mass(-b))
    r=last if b>0 else max(last,bits(m))
    budget=208 if d>0 and b in [-8,-9] else (212 if d>0 and b in [-7,-6] else 216)
    tail=F(694,1000)*(budget-r)
    fixed=(512*v['log0']+tail)/t+F(T1,2*1025)
    price=(512*v['slope']+v['a']*s*s*cross.B)/t+F(D,2*T1*1025)
    return dict(band=b,sign=d,tilt=i,mass_bits=r,uniform_bits=budget,K=v['k'],
        pivot_ppb=ceil(v['p0']*10**9),constant=ceil(F(1025,1024)*fixed),
        slope_ppt=ceil(10**12*F(1025,1024)*price))
def range_at(lines,w):
    out=dict(raw=w)
    for sign,lab in [(1,'upper'),(-1,'lower')]:
        margin,b=max((row['constant']+F(row['slope_ppt']*w,10**12),row['band'])
                        for row in lines if row['sign']==sign)
        z=CENTER+F(w,1024)+sign*margin
        out[lab]=ceil(z) if sign>0 else floor(z)
        out[lab+'_band']=b
    return out

def report():
    assert F(1,16)/cross.sine_bound(3)<F(54,100)*rho**2
    assert all(correction(k)*rho**(2*k)>=correction(k+1)*rho**(2*k+2) for k in range(1,31))
    assert CENTER==9815400
    lines=[]
    for d in (1,-1):
        last=0
        for idx,b in enumerate(old.r.grid):
            lines.append(line(idx,b,d,last))
            if b>0:last=b
    assert all(0<r['slope_ppt']<10**12//1024 for r in lines)
    z=cross.DEN*(sum(pow2(-r['uniform_bits']) for r in lines)+pow2(-218))
    risk=cross.REC*4096*root(pow2(24)*z**11,12)+pow2(-6906)
    largest=min((11850000-CENTER-r['constant'])//(F(1,1024)+F(r['slope_ppt'],10**12))
                for r in lines if r['sign']>0)
    w=[0,752500000,900000000,950000000,largest,996000000,1100000000,1200000000,1500000000,2000000000,528**2*D]
    return dict(joint_bits=bits(risk),max_raw_1185=largest,center=int(CENTER),
                values=[range_at(lines,v) for v in sorted(w)],lines=lines,
                counts=[count(k) for k in range(1,17)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))

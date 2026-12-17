"""Joint image moment and the two-triple partition on regular endpoints."""
from pathlib import Path
from math import ceil
from functools import lru_cache
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'coupling'))
from partial import fail,t,prev,one,MAX,SPANS,F,up,root,pow2,bits,expu
from ten_joint import tag,C0,C1,T1,D

BAD22=F(64*64*6,t.Q)/((pow2(-22)-2*pow2(-24))*(pow2(-22)-pow2(-24)))
assert BAD22<pow2(-67) and t.BAD<pow2(-89)
LEVELS={22:0,11:67,7:89,5:126,3:142}
PRE=t.PRE+t.END+pow2(-184)+t.transfer(SPANS)
CLASSES=list(t.cases())+[(2,1,123,0,0),(2,0,123,0,0)]
FACE_TESTS=F(8,t.Q)*t.m.fail(4)+F(9,t.Q)*BAD22
FACE_TESTS+=F(18,t.Q)*(F(1001,1000)*(fail(37)+fail(38))+pow2(-61)+16*t.S11)
PRE+=pow2(-206)+F(1009,1000)*FACE_TESTS
RATE=F(989,10**6)
R=F(971,1000)

def classes():
    for n,(h,mode,e,side,p11) in enumerate(CLASSES):
        if h==2:yield n,22 if n==6 else 0,e
        else:
            for a,v in LEVELS.items():
                if n!=8 or a!=3:yield n,a,max(e,v)

@lru_cache(None)
def four_partials(tau,a,e):
    if a==22 and e==123:return up(t.D6*t.compare(tau,4,5,22,F(1),F(1)))
    if not a:return t.partial(tau,2,e,4)
    m=pow2(-e)
    cost=t.compare(tau,4,6,a,pow2(-LEVELS[a]),m)
    return min(expu(4*tau*MAX),up(t.D6*cost/m))

@lru_cache(None)
def six_partials(tau,a,e,w,single=False):
    if not w:return up(four_partials(tau,a,e)*expu(2*tau*MAX)),0
    assert 0<w<100
    o=four_partials(tau*100/(100-w),a,e)
    n,k=one((100 if single else 200)*tau/w)
    if not a or e==123:e=0
    if single:n*=expu(tau*100*MAX/w)
    return root(up(o**(100-w)*up(n*pow2(e))**w),100),k

@lru_cache(None)
def attached(n,i,y):
    h,mode,e,extra,p11=CLASSES[n]
    tau=F(i,10**6)
    r=100-y
    s=tau*100/r
    p9=up(t.DENS*F(513,512)**32*t.mgf(1,tau*100/y))
    strong,weak=t.m.SHAPES[h]
    if n==11:strong+=1
    side=up(t.DENS*(F(9,8)**16*root(t.mgf(1,2*s),2))**strong*
                      (F(3,2)**16*root(t.mgf(1,8*s),8))**weak)
    if extra:side*=up(F(9,8)**8*root(t.mgf(1,16*s),16))
    if n==10:side*=up(F(17,16)**8*root(t.mgf(1,4*s),4)+pow2(-500)*expu(2*s*114912))
    elif mode:side*=t.m.half(s,mode)
    if p11:side*=up(F(9,8)**4*root(t.mgf(1,32*s),32)+pow2(-500)*expu(2*s*114912))
    paid=103+strong+weak+extra+int(mode>0)+p11
    assert paid<=108
    base=9815400+paid*t.BASE+(108-paid)*t.MAX
    return up(t.DENS**7*root(up(p9**y*side**r),100)),base

@lru_cache(None)
def images(tau):
    return t.mgf(96,tau)

@lru_cache(None)
def response(b,i,y):
    remaining=400-y
    u=F(400*i,remaining*10**6)
    g,alpha,beta=tag(b,u)
    slope=up(F(1,1024)+alpha+beta*C1+F(D,2048*T1))
    base=up(beta*C0+F(T1,2048))
    for _ in range(9):g=up(g*g)
    return root(up(g**remaining),400),base,slope

@lru_cache(None)
def components(n,a,e,b,i,y,w):
    tau=F(i,10**6)
    z,baseline=attached(n,i,y)
    v,delta,rate=response(b,i,y)
    c,k=six_partials(tau,a,e,w,n==10)
    return up(z*v*c*images(tau)),up(baseline+delta),rate,k

def bands():
    yield from [(idx,b,m) for h,mode,e,side,p11,idx,b,m in prev.cases() if e==0]

def choice(n,a,e,idx):
    if a==3:return (50 if n==9 else 66),8,0
    if n==6:return 89,8,39
    if n==11:return 73,8,31
    if n==10:return 80,8,20
    if a==22 and n==0:return (170,8,17) if idx<10 else ((105,8,45) if idx==10 else (125,8,40))
    if n==0:return {11:121,7:102,5:84,3:66}[a],8,0
    return {1:131,2:93,3:132,4:129,5:99,6:91,7:95,8:75,9:85}[n],8,0

def prepare(choose=choice):
    for n,a,e in classes():
        for idx,b,m in bands():
            i,y,w=choose(n,a,e,idx)
            tau=F(i,10**6)
            cost,base,rate,k=components(n,a,e,b,i,y,w)
            assert rate<=RATE,(n,a,idx,float(rate))
            yield (n,a,e,idx,b,i,y,w,k,ceil(rate*10**12),ceil(base)),m,tau,cost,base

def weight(line):
    return {6:F(9,t.Q),10:F(1,t.Q),11:F(8,t.Q)}.get(line[0],pow2(-line[2]))

def energy(table,limit,details=False):
    risk=PRE
    rows=[]
    for line,m,tau,cost,base in table:
        v=up(cost*expu(tau*(base-limit)))
        pay=up(F(1009,1000)*min(1,v)*m*weight(line)*4096)
        risk+=pay
        rows.append(list(line)+[bits(v),bits(pay)])
    out=dict(limit=limit,bits=bits(risk),ppm=ceil(risk*10**6*2**170),worst=min(rows,key=lambda v:v[-1]))
    if details:out['rows']=rows
    return up(risk),out

def finish(table,budget,details=False):
    low,p=energy(table,24950000-49152-budget,details)
    high,q=energy(table,24980000-49152-budget,details)
    tail=up(low*F(994,1000)**4096+high+R**4096+pow2(-200))
    return dict(budget=budget,bits=bits(tail),ppm=ceil(tail*10**6*2**170),max_raw=budget//RATE,
                d1100=(budget-1087900)*2//2051 if budget>=1087900 else None,d996=(budget-985044)*2//2051,low=p,high=q)

def report():
    table=list(prepare())
    checks=[finish(table,b,b==1087900) for b in [985044,1087900,1100000,1105000,1110000]]
    assert checks[0]["bits"]>=173 and checks[1]["bits"]>=173 and checks[2]["bits"]>=172
    return dict(before=bits(PRE),terms=len(table),rate12=max(x[0][9] for x in table),cases=checks)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))

"""Outward-rounded comparison for the two F spans in S3 row 11."""
from math import factorial,ceil
from pathlib import Path
from functools import lru_cache
import sys,json
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'trio'))
import certificate as c
import response as r
from certificate import up,root,expu,pow2,bits,Q,q,DENS

@lru_cache(None)
def mgf(n,s):
    def top(w):
        return sum(expu(w*s*(i*i-F(3,2))) for i in [0,1,1,2])/4
    per_ring=up(c.mgf(1,s)*top(1)**32*top(2)**96)
    return up(per_ring**n)
def shifted(n,s):
    return mgf(n,s)+mgf(n,-s)
K=156
G=108000
R=2*224*1026
MISSING=16
DELTA=pow2(-560)
V=F(2200,10**6)
TV=pow2(-500)
def tail(k,g,u,delta):
    return up(shifted(2,u)*factorial(k)/(g*u)**k+delta*F(R,g)**k)
CAP=tail(K,G,V,DELTA)
SIDE=tail(102,142000,F(18,10000),pow2(-414))
PAIR_EXCEPTION=K*pow2(16*K-4096+48*MISSING)/DELTA
HALF_EXCEPTION=pow2(-1024+16*MISSING)/TV
EPS=F(1,256)
SCORE=4*(Q-1)*F(Q-1,Q-2)**9*c.mix.moment(3,4,4)
BAD=SCORE/EPS
WEAK=4*64**2*(q-1)**2*SCORE/(Q-1)
ONE_AXIS=F(18,Q)
def fail(d):
    return 8*(Q-1)*F(Q-1,Q-2)**d*c.mix.moment(16,d,1)
NO_SIDE=fail(5)
FACE_FAIL=4*c.mix.l1(16,7)/c.mix.EPS
SCALAR_FAIL=16*(q-1)**2*F(Q-1,Q-2)**5*c.mix.moment(16,5,1)
DEGENERATE=ONE_AXIS*fail(4)+36*F(2,Q)**2+FACE_FAIL+SCALAR_FAIL
EXCEPT=pow2(-220)+4*PAIR_EXCEPTION+2*HALF_EXCEPTION+4*DENS*(CAP+SIDE)
BASE=115248
MAX=344960
@lru_cache(None)
def clipped(s,side=False):
    k,g,delta,cap=(102,142000,pow2(-414),SIDE) if side else (K,G,DELTA,CAP)
    y=R*s
    error=expu(y) if y<=k else up((k+1)*y**k/factorial(k))
    return up(shifted(2,s)+delta*error+cap*expu(g*s))
@lru_cache(None)
def half(s,mode):
    assert mode in (1,8)
    main=(1+EPS)**8*root(mgf(1,4*s),4) if mode==1 else F(65,64)**8*root(mgf(1,16*s),16)
    return up(main+TV*expu(2*s*114912))
def transfer(z):
    return F(1009,1000)*min(F(1),root(pow2(24)*z**11,12),root(64*z**9,10))
@lru_cache(None)
def moment(b,h,mode,i):
    good=mode>0
    d=98 if h else 92
    a=d-16
    t=F(a*i,10**8)
    j=ceil(F(i*a,d))
    v=up(r.anchor(b,i)**a*r.anchor(b,j)**d)
    assert r.anchor(b,j)>=1
    u=t*100/16
    assert u<F(12,10000)
    pair=up(mgf(2,u)+pow2(-1500)*expu(R*u))
    images=up((pair**6*clipped(u,True)**4*clipped(u)**4)**16*mgf(4,t)**100)
    p9=up(DENS*F(513,512)**32*mgf(1,t*100/8))
    s=t*100/28
    sides=h+int(mode==-1)
    side=up(DENS*(F(9,8)**16*root(mgf(1,2*s),2))**sides)
    weak_side=h==0 and mode==0
    if weak_side:side=up(side*F(3,2)**16*root(mgf(1,8*s),8))
    parts=up(p9**8*side**28*(half(s,mode)**28 if good else 1))
    strong=33+sides+int(good)+int(weak_side)
    nominal=9805824+strong*BASE+(36-strong)*MAX
    val=up(DENS**5*root(images*parts*v**256,100))
    return t,nominal,val

def scenarios():
    for h,hbits in [(2,0),(1,bits(fail(4))),(0,bits(NO_SIDE))]:
        for mode,cost in ((1,0),(8,bits(BAD)),(0,bits(WEAK))):
            yield h,mode,max(hbits,cost)
    yield 0,-1,bits(ONE_AXIS)
    yield 0,-2,bits(DEGENERATE)

@lru_cache(None)
def reference(s):
    return mgf(72,s)
MEAN=72*224*F(1029,2)
def evaluate(limit,attempts=4096,groups=0,loss=0):
    total=transfer(EXCEPT)
    rows=[]
    for h,mode,e in scenarios():
        prev=0
        charges=F()
        bands=[]
        for b,i in zip(r.grid,r.TILTS[h],strict=True):
            if b==16 and h==0:i=150
            if b==16 and h==1:i=181
            if b==16 and h==2:i=206
            if b in (-8,-9):i={0:113,1:130,2:151}[h]
            mass=pow2(-prev)
            if b>0:prev=b
            else:mass=min(mass,r.p.challenge_mass(-b))
            t,baseline,v=moment(b,h,mode,i)
            gap=limit-baseline
            if groups:
                v*=pow2(loss)*root(reference(groups*t),groups)
                gap-=MEAN
            z=up(v*expu(-t*gap))
            charge=transfer(z)*mass*pow2(-e)*attempts
            bands.append([b,i,bits(z),bits(charge)])
            charges+=charge
        total+=charges
        rows.append(dict(h=h,mode=mode,endpoint_bits=e,bits=bits(charges),bands=bands))
    result=dict(limit=limit,attempts=attempts,bits=bits(total),millionths=ceil(total*2**170*10**6),rows=rows)
    if groups:
        union=total+F(971,1000)**4096+pow2(-237)+pow2(-200)+pow2(-204)
        result.update(groups=groups,loss=loss,with_exhaustion=bits(union),
                      total_millionths=ceil(union*2**170*10**6))
    return result

def geometry():
    sys.path.insert(0,str(ROOT/'compression'))
    from geometry import geometry as check_geometry
    check_geometry()
    assert divmod(3312+8*290,512)==(11,0)
    assert divmod(3312+8*300,512)==(11,80)
    source=set(range(64))
    for j in range(8):
        taps=set(range(512*j+80,512*j+144))
        later={512*k+x for k in range(8) for x in range(208,240)}
        assert taps.isdisjoint(source|later)
    assert 128*64==8192 and 64*32==2048 and 128*32==4096
    assert F(2**32,q)**256<DENS
    assert 2*32**2<q and (983270775**2+1)%q==0
    assert 224*F(1029,2)==BASE and 224*1540==MAX
    assert R==2*224*1026 and R//4==114912
    assert set(range(80,144))=={i+16*j for i in range(16) for j in (5,6,7,8)}
    assert expu(F(2**12-13,256))<2**24
    assert expu(F(2**10-11,256))<2**6
    assert F(960637,10**6)**4096<pow2(-237) and F(10**6,39363)<26
    assert K%2==0 and bits(PAIR_EXCEPTION)>=260 and bits(EXCEPT)>=202
    assert 8*9*BASE==MEAN
    assert (256-MISSING)*32==7680
    assert (7680-2048-4096)//2-500==268
    assert (7680-32*K)//2-560-32*MISSING==272
    return dict(minimum_fresh=256-MISSING,columns=[[0,80],[80,144],[144,208],[208,240],[240,272],[272,512]],
        seed_bits=bits(PAIR_EXCEPTION),half_seed_bits=268,cap_bits=[bits(SIDE),bits(CAP)],
        weak_bits=bits(WEAK),lane_bits=bits(BAD),pre_bits=bits(transfer(EXCEPT)))

def report():
    inputs=geometry()
    joint=evaluate(15260000)
    hist=evaluate(15220000,26)
    assert joint['bits']>=172 and hist['bits']>=172
    cond=[]
    for high,k,loss,n in [(1300000,1,0,26),(1300000,1,4,26),(1300000,1,5,26),
                          (1200000,2,0,26),(1200000,2,6,26),(1300000,1,0,4096),(1200000,2,0,4096)]:
        row=evaluate(24950000-high-49152,n,k,loss)
        row.pop('rows')
        row['high']=high
        cond.append(row)
    assert [row['with_exhaustion']>=170 for row in cond]==[True,True,False,True,True,False,True]
    available=24950000-1300000-49152-joint['limit']
    assert available==8340848
    return dict(inputs=inputs,joint=joint,histogram=hist,remaining=available,
                mean_ceiling=ceil(72*224*r.scalar_mean(q)),conditional=cond)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

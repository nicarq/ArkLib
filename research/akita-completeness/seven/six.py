from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'nine'))
from four import *
EXCEPTION=EXCEPT+pow2(-268)+16*pow2(-258)+8*pow2(-2596)
ENDPOINT=FACE_FAIL+3*SCALAR_FAIL+36*F(2,Q)**2+ONE_AXIS*(2*fail(4)+4*c.mix.l1(16,6)/c.mix.EPS)
ENDCHARGE=F(1009,1000)*ENDPOINT
SHAPES={4:(4,0),3:(3,0),2:(2,0),1:(0,3)}
WEIGHTS={4:(18,8,20),3:(18,4,24),2:(20,8,12),1:(18,4,24)}
@lru_cache(None)
def moment(b,h,mode,i):
    good=mode>0
    x,y,w=WEIGHTS[h]
    assert 4*x+y+w==100 and y%4==0
    d=100-y//4
    a=d-x
    t=F(a*i,10**8)
    j=ceil(F(i*a,d))
    v=up(r.anchor(b,i)**a*r.anchor(b,j)**d)
    assert r.anchor(b,j)>=1
    u=t*100/x
    assert u<F(12,10000)
    pair=up(mgf(2,u)+pow2(-1500)*expu(R*u))
    images=up((pair**14*clipped(u,True)**4*clipped(u)**4)**x*mgf(4,t)**100)
    p9=up(DENS*F(513,512)**32*mgf(1,t*100/y))
    s=t*100/w
    strong,weak=SHAPES[h]
    side=up(DENS*(F(9,8)**16*root(mgf(1,2*s),2))**strong*
        (F(3,2)**16*root(mgf(1,8*s),8))**weak)
    parts=up(p9**y*side**w*(half(s,mode)**w if good else 1))
    paid=49+strong+weak+int(good)
    nominal=9805824+paid*BASE+(54-paid)*MAX
    val=up(DENS**7*root(images*parts*v**256,100))
    return t,nominal,val

def scenarios():
    for h,hbits in [(4,0),(3,bits(fail(4)))]:
        for mode,cost in ((1,0),(8,bits(BAD)),(0,bits(WEAK))):
            yield h,mode,max(hbits,cost)
    yield 2,0,bits(ONE_AXIS)
    yield 1,0,bits(3*fail(5))

@lru_cache(None)
def reference(s):
    return mgf(54,s)
MEAN=54*224*F(1029,2)
def evaluate(limit,attempts=4096,groups=0,loss=0):
    total=transfer(EXCEPTION)+ENDCHARGE
    rows=[]
    for h,mode,e in scenarios():
        prev=0
        charges=F()
        bands=[]
        for b,i in zip(r.grid,r.TILTS[2 if h==4 else 1],strict=True):
            if b==16:i=[0,152,154,182,208][h]
            if b in (-7,-8,-9):i=[0,116,110,130,152][h]
            i=min(i,[0,157,156,184,208][h])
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

def report():
    assert 54*115248==MEAN and (4096*4-8192)//2-1500==2596
    assert bits(ENDCHARGE)>=178 and bits(transfer(EXCEPTION))>=183
    main=evaluate(17480000)
    hist=evaluate(17430000,26)
    assert main['bits']>=174 and hist['bits']>=173
    cases=[]
    for high,k,l,n in [(1300000,1,0,26),(1200000,1,0,26),(1200000,1,1,26),
                       (1100000,2,0,26),(1100000,2,6,26),(1100000,2,0,4096)]:
        case=evaluate(24950000-high-49152,n,k,l)
        case.pop('rows')
        case['high']=high
        cases.append(case)
    assert cases[0]['with_exhaustion']<170 and cases[1]['with_exhaustion']>=170
    assert cases[-1]['with_exhaustion']>=170
    return dict(weights=WEIGHTS,endpoint_bits=bits(ENDCHARGE),pre_bits=bits(transfer(EXCEPTION)),
                selected=main,histogram=hist,remaining=24950000-main['limit']-1300000-49152,
                mean_ceiling=ceil(r.scalar_mean(q)*54*224),conditional=cases)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

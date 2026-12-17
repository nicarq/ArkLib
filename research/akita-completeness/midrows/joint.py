"""Outward calculation for nine rows using the reduced B1 images."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'zrows'))
import eight as z
from eight import (BASE,MAX,WEIGHTS,r,c,m,mgf,root,up,bits,expu,transfer,
                   pow2,DENS,Q,q,json,lru_cache,ceil,F)
from locations import report as geometry
PRE=transfer(m.EXCEPTION+z.SEED+4*DENS*z.SIDE+pow2(-3500))
MEAN=27*BASE
D4=F(1002,1000)
BAD=F(3,2)*z.BOTTOM
LOST=F(3,2)*z.LOST_BOTTOM
def score(k,d,a):
    return (q**k-1)*F(Q-1,Q-2)**(d+1)*c.mix.moment(a,d,1)
FOUR=score(4,5,11)
CARRY=score(4,5,7)
TWO=score(2,5,11)
@lru_cache(None)
def partial(t,h,e,n):
    worst=expu(n*t*(MAX-BASE))
    w4=root(mgf(1,n*32*t),32)
    if h==2:
        return min(worst,up(DENS*(w4*(1+z.PROJECTED)+LOST*worst)))
    mass=pow2(-e)
    w8=root(mgf(1,n*16*t),16)
    w2=root(mgf(1,n*64*t),64)
    main=min(w8*(mass+z.PAIR),w4*(mass+FOUR),w2*(mass+TWO))
    fallback=min(BAD*worst,w4*(min(mass,BAD)+BAD*CARRY)+min(mass,pow2(-30)*BAD)*worst)
    return min(worst,up(D4*(main+fallback)/mass))

LIMIT=32
def cases():
    for h,mode,e,extra in z.scenarios():
        if e==154:continue
        yield h,mode,e,extra,int(h!=2 and mode==0)
    yield 1,0,152,1,1
    yield 3,0,152,1,1
    yield 4,0,152,0,1
    yield 1,0,160,0,0
    yield 3,0,160,0,0
    yield 4,0,160,0,0

@lru_cache(None)
def moment(b,h,mode,i,e,extra,p11,n):
    t,base,v=z.moment(b,h,mode,i,e,extra)
    x,_,w=WEIGHTS[h]
    s=t*100/w
    gamma=LIMIT if e==152 else F(1,8)
    if extra:
        v*=root((F(1+gamma)*8/9)**(8*w),100)
    if p11:
        term=(1+F(gamma))**4*root(mgf(1,32*s),32)+pow2(-500)*expu(2*s*114912)
        v*=root(term**w,100)
        base-=MAX-BASE
    im=root(mgf(2*(n-2),t*100/x)**(4*x),100)
    return t,base+9*(n-2)*BASE,up(v*im*partial(t,h,e,n)/z.edge(t,h,e))

def tilt(b,h,j,mode,e,extra):
    if e==152 and h==4:return z.tilt(b,h,j,mode,154,extra)
    return z.tilt(b,h,j,mode,e,extra)

def evaluate(limit,attempts=4096,groups=0,loss=0,n=3):
    assert n in (2,3) and (not groups or n==3)
    total=PRE+m.ENDCHARGE
    rows=[]
    for h,mode,e,extra,p11 in cases():
        prev=0
        charges=F()
        bands=[]
        for j,b in enumerate(r.grid):
            i=tilt(b,h,j,mode,e,extra)
            mass=pow2(-prev)
            if b>0:prev=b
            else:mass=min(mass,r.p.challenge_mass(-b))
            t,baseline,v=moment(b,h,mode,i,e,extra,p11,n)
            gap=limit-baseline
            if groups:
                v*=pow2(loss)*root(mgf(27,groups*t),groups)
                gap-=MEAN
            bound=up(v*expu(-t*gap))
            charge=transfer(bound)*mass*pow2(-e)*attempts
            bands.append([b,i,bits(bound),bits(charge)])
            charges+=charge
        total+=charges
        rows.append(dict(h=h,mode=mode,endpoint_bits=e,scalar8=extra,scalar11=p11,bits=bits(charges),bands=bands))
    result=dict(row_count=6+n,limit=limit,attempts=attempts,bits=bits(total),millionths=ceil(total*2**170*10**6),rows=rows)
    if groups:
        union=total+F(971,1000)**4096+pow2(-237)+pow2(-200)+pow2(-204)
        result.update(groups=groups,loss=loss,with_exhaustion=bits(union),
                      total_millionths=ceil(union*2**170*10**6))
    return result


def report():
    assert bits((z.SCALAR8/8+m.SCORE*4*F(q-1,Q-1))/LIMIT)>=160
    assert bits(z.SCALAR8+32*m.SCORE*F(q-1,Q-1))>=152
    assert bits(PRE)>=182 and bits(m.ENDCHARGE)>=178
    assert bits(BAD)>=89 and bits(CARRY)>=54 and bits(FOUR)>=87 and bits(TWO)>=151
    assert geometry()['active_choices']==102
    selected=evaluate(21010000)
    histogram=evaluate(20960000,26)
    earlier=evaluate(19750000,n=2)
    assert min(selected['bits'],histogram['bits'],earlier['bits'])>=173
    results=[]
    for a,h,k,l in [(26,1300000,1,0),(26,950000,1,0),(26,850000,1,0),
                    (26,800000,1,0),(26,750000,2,2),(4096,750000,1,0),(4096,700000,2,0)]:
        row=evaluate(24950000-h-49152,a,k,l)
        row.pop('rows')
        row['high']=h
        results.append(row)
    return dict(pre_bits=bits(PRE),endpoint_bits=bits(m.ENDCHARGE),weights=WEIGHTS,
                selected=selected,histogram=histogram,earlier=earlier,
                remaining=24950000-selected['limit']-1300000-49152,mean=MEAN,
                earlier_remaining=24950000-earlier['limit']-1300000-49152,conditional=results)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

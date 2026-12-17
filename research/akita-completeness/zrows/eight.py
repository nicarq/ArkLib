"""Rational bounds for the two new response rows and the inherited six."""
from pathlib import Path
from math import factorial
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'seven'))
import six as m
from six import (F,BASE,MAX,WEIGHTS,r,c,mgf,root,up,bits,expu,transfer,
                 pow2,DENS,Q,q,json,lru_cache,ceil)
from rank_grid import report as grid
ORDER=92
G=156000
DELTA=pow2(-362)
SEED=4*ORDER*pow2(16*ORDER-2048)/DELTA
SIDE=m.tail(ORDER,G,F(18,10000),DELTA)
PRE=transfer(m.EXCEPTION+SEED+4*DENS*SIDE+pow2(-grid()['rank_failure_bits']))

@lru_cache(None)
def capped(t):
    y=m.R*t
    error=expu(y) if y<=ORDER else up((ORDER+1)*y**ORDER/factorial(ORDER))
    return up(m.shifted(2,t)+DELTA*error+SIDE*expu(G*t))
BOTTOM=F(32*64*6*2**24,Q)
PAIR=(Q**2-1)*F(Q-1,Q-2)**6*c.mix.moment(11,6,1)
MEAN=36*BASE
LOST_BOTTOM=F(32*32*6*2**24,Q)
PROJECTED=(q**4-1)*F(Q-1,Q-2)**5*c.mix.moment(11,4,1)
SCALAR8=4*m.fail(4)*F(q-1,Q-1)

def scenarios():
    for h,mode,e in m.scenarios():
        extra=int(h in (1,3))
        yield h,mode,e,extra
    for h in (3,1):
        yield h,0,bits(SCALAR8),0


@lru_cache(None)
def edge(t,h,e):
    worst=expu(2*t*(MAX-BASE))
    if h==2:
        assert m.ONE_AXIS<=pow2(-e)
        return min(worst,up(DENS*(root(mgf(1,64*t),32)*(1+PROJECTED)+LOST_BOTTOM*worst)))
    a=root(mgf(1,32*t),16)
    mass=pow2(-e)
    return min(worst,up(DENS*(a*(mass+PAIR)+BOTTOM*worst)/mass))

@lru_cache(None)
def moment(b,h,mode,i,e,extra):
    t,baseline,v=m.moment(b,h,mode,i)
    x,_,w=WEIGHTS[h]
    if extra:
        assert h in (1,3)
        baseline-=MAX-BASE
        v=up(v*root((F(9,8)**8*root(mgf(1,16*t*100/w),16))**w,100))
    u=t*100/x
    im=root((mgf(4,u)*capped(u)/m.clipped(u,True))**(4*x),100)
    return t,baseline+18*BASE,up(v*im*edge(t,h,e))

def tilt(b,h,j,mode,e,extra):
    first={(4,1):202,(4,8):172,(4,0):163,(3,1):169,(3,8):160,(3,0):145,
           (1,0):130,(2,0):145}
    i=first[h,mode]-(15 if e>=154 else 0)
    return max(50,i-[0,3,9,15,21,24,27,31,33,36,73,66,60,54,48,45,42,42,42][j])

def evaluate(limit,attempts=4096,groups=0,loss=0):
    total=PRE+m.ENDCHARGE
    rows=[]
    for h,mode,e,extra in scenarios():
        prev=0
        charges=F()
        bands=[]
        for j,b in enumerate(r.grid):
            i=tilt(b,h,j,mode,e,extra)
            mass=pow2(-prev)
            if b>0:prev=b
            else:mass=min(mass,r.p.challenge_mass(-b))
            t,baseline,v=moment(b,h,mode,i,e,extra)
            gap=limit-baseline
            if groups:
                v*=pow2(loss)*root(mgf(36,groups*t),groups)
                gap-=MEAN
            z=up(v*expu(-t*gap))
            charge=transfer(z)*mass*pow2(-e)*attempts
            bands.append([b,i,bits(z),bits(charge)])
            charges+=charge
        total+=charges
        rows.append(dict(h=h,mode=mode,endpoint_bits=e,scalar8=extra,bits=bits(charges),bands=bands))
    result=dict(limit=limit,attempts=attempts,bits=bits(total),millionths=ceil(total*2**170*10**6),rows=rows)
    if groups:
        union=total+F(971,1000)**4096+pow2(-237)+pow2(-200)+pow2(-204)
        result.update(groups=groups,loss=loss,with_exhaustion=bits(union),
                      total_millionths=ceil(union*2**170*10**6))
    return result

def report():
    assert bits(4*DENS*SIDE)>=201 and bits(SEED)>=205
    assert bits(PRE)>=179 and bits(m.ENDCHARGE)>=178
    assert m.ONE_AXIS<pow2(-123)
    assert bits(SCALAR8)>=154 and bits(PROJECTED)>=42
    assert bits(PAIR)>=41 and bits(BOTTOM)>=90 and bits(LOST_BOTTOM)>=91
    selected=evaluate(19830000)
    hist=evaluate(19780000,26)
    assert selected['bits']>=174 and hist['bits']>=173
    conditions=[]
    for n,h,k,l in [(26,1100000,1,0),(26,1000000,1,0),(26,950000,1,0),
                    (26,950000,2,0),(26,900000,2,3),(4096,950000,1,0),
                    (4096,900000,1,0),(4096,850000,2,0)]:
        entry=evaluate(24950000-h-49152,n,k,l)
        entry.pop('rows')
        entry['high']=h
        conditions.append(entry)
    assert conditions[1]['with_exhaustion']<170 and conditions[2]['with_exhaustion']>=170
    return dict(weights=WEIGHTS,rank_bits=grid()['rank_failure_bits'],
                pre_bits=bits(PRE),cap_bits=bits(4*DENS*SIDE),seed_bits=bits(SEED),endpoint_bits=bits(m.ENDCHARGE),
                chi_bits=[bits(PAIR),bits(PROJECTED)],bottom_bits=[bits(BOTTOM),bits(LOST_BOTTOM)],
                scalar8_bits=bits(SCALAR8),selected=selected,histogram=hist,
                remaining=24950000-1300000-49152-selected['limit'],
                residual_grid_mean=MEAN,conditional=conditions)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

"""Joint estimate for rows 0, 3, 4, 5 and 6 through 11."""
import address
from joint import (BASE,MAX,WEIGHTS,r,c,m,mgf,root,up,bits,expu,transfer,
                   pow2,DENS,Q,q,json,lru_cache,ceil,F,z,score,tilt,cases,LIMIT)
MEAN=18*BASE
D6=F(1003,1000)
BAD=2*z.BOTTOM
LOST=2*z.LOST_BOTTOM
PRE=transfer(m.EXCEPTION+z.SEED+4*DENS*z.SIDE+pow2(-246))
END=m.ENDCHARGE+F(1009,1000)*(BAD+m.ONE_AXIS*LOST)*pow2(-99)
@lru_cache(None)
def grids(t,n,k):
    g=128//k
    A=root(mgf(1,g*t),g)
    C=root(mgf(1,2*g*t),2*g if k>=4 else g)
    W=root(mgf(1,n*g*t),g)
    return up(A**n),C,W

@lru_cache(None)
def compare(t,n,axes,a,scale,mass):
    options=[]
    for k in (8,4,2,1):
        S=up(scale*score(k,axes-int(k<8),a))
        U,C,W=grids(t,n,k)
        options.append((S,U,C,W))
    @lru_cache(None)
    def cost(i,b):
        if i==4:return up(b*expu(n*t*(MAX-BASE)))
        S,U,C,W=options[i]
        other=min(cost(i+1,b),up(W*(b+S)))
        if S>=b:return other
        main=U*(b+n*C*root(b*S,2)+((1+C)**n-1-n*C)*S)
        tail=min(2*W*S,cost(i+1,S))
        return min(other,up(main+tail))
    return cost(0,mass)

@lru_cache(None)
def partial(t,h,e,n):
    lost=h==2
    p=LOST if lost else BAD
    m0=F(1) if lost else pow2(-e)
    d=5 if lost else 6
    total=compare(t,n,d,11,F(1),m0)
    for a,b in [(7,0),(5,37),(3,53)]:
        scale=p*pow2(-b)
        total+=compare(t,n,d,a,scale,min(m0,scale))
    return min(expu(n*t*(MAX-BASE)),up(D6*total/m0))

@lru_cache(None)
def moment(b,h,mode,i,e,extra,p11,n):
    t,base,v=z.moment(b,h,mode,i,e,extra)
    x,_,w=WEIGHTS[h]
    s=t*100/w
    gamma=LIMIT if e==152 else F(1,8)
    if extra:v*=root((F(1+gamma)*8/9)**(8*w),100)
    if p11:
        term=(1+F(gamma))**4*root(mgf(1,32*s),32)+pow2(-500)*expu(2*s*114912)
        v*=root(term**w,100)
        base-=MAX-BASE
    im=root(mgf(2*(n-2),t*100/x)**(4*x),100)
    return t,base+9*(n-2)*BASE,up(v*im*partial(t,h,e,n)/z.edge(t,h,e))

def evaluate(limit,attempts=4096,groups=0,loss=0,n=4):
    assert n in (2,3,4) and (not groups or n==4)
    total=PRE+END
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
                v*=pow2(loss)*root(mgf(18,groups*t),groups)
                gap-=MEAN
            bound=up(v*expu(-t*gap))
            charge=transfer(bound)*mass*pow2(-e)*attempts
            bands.append([b,i,bits(bound),bits(charge)])
            charges+=charge
        total+=charges
        rows.append(dict(h=h,mode=mode,endpoint_bits=e,scalar8=extra,scalar11=p11,bits=bits(charges),bands=bands))
    result=dict(row_count=6+n,limit=limit,attempts=attempts,bits=bits(total),
                millionths=ceil(total*2**170*10**6),rows=rows)
    if groups:
        union=total+F(971,1000)**4096+pow2(-237)+pow2(-200)+pow2(-204)
        result.update(groups=groups,loss=loss,with_exhaustion=bits(union),
                      total_millionths=ceil(union*2**170*10**6))
    return result

"""Joint estimate for rows 0, 3, 4, 5 and 6 through 11."""
import address
from joint import (BASE,MAX,WEIGHTS,r,c,m,mgf,root,up,bits,expu,transfer,
                   pow2,DENS,Q,q,json,lru_cache,ceil,F,z,score,tilt as old_tilt)
MEAN=18*BASE
D6=F(1003,1000)
BAD=2*z.BOTTOM
LOST=2*z.LOST_BOTTOM
PRE=transfer(m.EXCEPTION+z.SEED+4*DENS*z.SIDE+pow2(-246))
S11=(Q-1)*F(Q-1,Q-2)**9*c.mix.moment(4,4,4)
FAIL11=32*(q-1)*S11/(Q-1)
END=m.ENDCHARGE+F(1009,1000)*((BAD+m.ONE_AXIS*LOST)*pow2(-99)+FAIL11)
@lru_cache(None)
def grids(t,n,k):
    g=128//k
    A=root(mgf(1,g*t),g)
    C=root(mgf(1,2*g*t)**2,3*g)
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

def cases():
    for h,e in [(4,0),(3,60)]:
        for mode,b in [(1,0),(8,84),(0,142)]:
            yield h,mode,max(e,b),int(h==3),int(mode==0)
    yield 2,0,123,0,0
    yield 1,0,122,1,1
    yield 1,0,154,0,1
    yield 3,0,154,0,1

def tilt(b,h,j,mode,e,extra,n):
    i=old_tilt(b,h,j,mode,e,extra)
    if b<0:return i
    top={(4,1):{4:186,3:202,2:218}[n],(2,0):{4:129,3:137,2:145}[n],
         (3,1):145,(3,8):136,(4,8):140,(4,0):131,(3,0):121,(1,0):95}
    return top[h,mode]-[0,3,9,15,21,24,27,31,33,36][j]

M=38192
H=F(55,100)
L=164

@lru_cache(None)
def mod16():
    def parity(w,p):
        return sum(expu(F(L*w*max(j,16-j)**2,M)) for j in range(p,16,2))/8
    return up(expu(-L*(H+F(19152,M)))*max(parity(1,p) for p in [0,1])**32*
              max(parity(2,p) for p in [0,1])**96)

@lru_cache(None)
def raw(b):
    return r.p.t.tail.moments(r.p.envelope(b,1))

@lru_cache(None)
def anchor(b,i):
    x=F(i*M,10**6)
    assert 0<x<L
    h=H
    tail=F(3,8)*x/(L-x)*expu(h*x)*mod16()
    if b<0:
        return min(r.anchor(b,i),up(1+x*r.p.rho**31+r.p.second(-b)*(expu(x*h)-1-x*h)/h**2+tail))
    v=raw(b)
    cubic=lambda a:1+a+a*a/2+a**3/6
    major=1+v[1]*x/M+v[2]*(x/M)**2/2+v[3]*(x/M)**3/6
    major+=v[4]*(expu(x*h)-cubic(x*h))/(M*h)**4+tail
    return min(r.anchor(b,i),up(major))

@lru_cache(None)
def moment(b,h,mode,i,e,extra,p11,n):
    x,y,w=WEIGHTS[h]
    d=100-y//4
    a=d-x
    t=F(i*a,10**8)
    u=t*100/x
    s=t*100/w
    assert u<F(12,10000)
    v=up(anchor(b,i)**a*anchor(b,ceil(F(i*a,d)))**d)
    pair=up(mgf(2,u)+pow2(-1500)*expu(m.R*u))
    images=up((pair**14*z.capped(u)**4*m.clipped(u)**4*mgf(2*n,u)**4)**x*mgf(4,t)**100)
    p9=up(DENS*F(513,512)**32*mgf(1,t*100/y))
    strong,weak=m.SHAPES[h]
    side=up(DENS*(F(9,8)**16*root(mgf(1,2*s),2))**strong*
                      (F(3,2)**16*root(mgf(1,8*s),8))**weak)
    if extra:side*=up(F(9,8)**8*root(mgf(1,16*s),16))
    if mode:side*=m.half(s,mode)
    if p11:
        assert mode==0
        side*=up(F(9,8)**4*root(mgf(1,32*s),32)+pow2(-500)*expu(2*s*114912))
    parts=up(p9**y*side**w)
    paid=49+9*n+strong+weak+extra+int(mode>0)+p11
    base=9805824+paid*BASE+((6+n)*9-paid)*MAX
    return t,base,up(DENS**7*partial(t,h,e,n)*root(images*parts*v**256,100))

def evaluate(limit,attempts=4096,groups=0,loss=0,n=4):
    assert n in (2,3,4) and (not groups or n==4)
    total=PRE+END
    rows=[]
    for h,mode,e,extra,p11 in cases():
        prev=0
        charges=F()
        bands=[]
        for j,b in enumerate(r.grid):
            i=tilt(b,h,j,mode,e,extra,n)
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


def report():
    assert bits(PRE)>=182 and bits(END)>=178
    assert bits(S11)>=92 and bits(256*S11)>=84
    assert bits(4*64**2*(q-1)**2*S11/(Q-1))>=142 and bits(FAIL11)>=183
    assert bits(z.SCALAR8)>=154 and bits(m.ONE_AXIS)>=123
    assert bits(m.fail(4))>=60 and bits(3*m.fail(5))>=122
    assert bits(BAD)>=89 and bits(LOST)>=90 and mod16()<F(564,10**9)
    selected=evaluate(21940000)
    hist=evaluate(21910000,26)
    nine=evaluate(20780000,n=3)
    eight=evaluate(19690000,n=2)
    assert min(c['bits'] for c in (selected,hist,nine,eight))>=174
    results=[]
    for a,h,k,l in [(26,1300000,1,0),(26,950000,1,0),(26,900000,1,0),
                    (26,850000,1,0),(26,800000,2,2),(4096,900000,1,0),
                    (4096,850000,1,0),(4096,800000,2,0)]:
        row=evaluate(24950000-h-49152,a,k,l)
        row.pop('rows')
        row['high']=h
        results.append(row)
    return dict(pre_bits=bits(PRE),endpoint_bits=bits(END),weights=WEIGHTS,score11=bits(S11),
                selected=selected,histogram=hist,nine=nine,eight=eight,
                remaining=24950000-selected['limit']-1300000-49152,mean=MEAN,conditional=results)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

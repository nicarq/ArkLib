"""Rational upper bounds for three T2-fed rows under shared setup."""
import json,sys
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,ceil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
for path in ['selection','images','placement']:
    sys.path.insert(0,str(ROOT/path))
import mixing as mix
from layout import slots,plane,window,costs
import tail
from mixing import q,Q,bits
assert q==tail.Q and Q==q**4
F1=F(1)
def pow2(b):return F(2)**b
def up(z):
    assert z>=0
    if z==0:return F()
    scale=pow2(130+z.denominator.bit_length()-z.numerator.bit_length())
    return F(ceil(z*scale))/scale
def root(z,k):
    assert z>0 and k>=1
    b=(z.numerator.bit_length()-z.denominator.bit_length()+1+k-1)//k
    scale=pow2(100-b)
    target=ceil(z*scale**k)
    lo,hi=0,2**101
    assert hi**k>=target
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k>=target:hi=mid
        else:lo=mid
    return F(hi)/scale
@lru_cache(None)
def expu(t):
    assert isinstance(t,F)
    n=max(1,ceil(abs(t)/8))
    a=abs(t)/n
    if t>=0:return up(tail.exp_upper(a)**n)
    return up(up(1/sum(a**i/factorial(i) for i in range(50)))**n)
@lru_cache(None)
def digit(t):
    return up(sum(expu(t*(x*x-F(171,2))) for x in range(-16,16))/32)
@lru_cache(None)
def mgf(n,t):
    return up((F(2**32,q)**128*digit(t)**192*digit(2*t)**576)**n)
def shifted(n,t):return mgf(n,t)+mgf(n,-t)
def geometry():
    assert sum(map(len,slots().values()))==306
    ids={j:[i for i in range(160,230) if plane(i,0)[0]==j] for j in [8,9,10]}
    assert list(map(len,ids.values()))==[2,64,4]
    positions={r:[plane(i,d)[1] for i in ids[r] for d in range(8)] for r in ids}
    assert positions=={8:list(range(496,512)),9:list(range(512)),10:list(range(32))}
    chosen=[i for i in ids[9] if i%10>=4][:12]
    x=[([0,1],[161]),([2,3],[160]),([4,5,6,7],[160,161]),(list(range(8)),chosen+ids[10])]
    rows=[]
    for targets,src in x:
        reads={r*512+j for r in targets for j in range(512)}
        margins=[]
        for i in src:
            b,a=divmod(i,10)
            directions={1024*a+j for j in window(a,b)}
            assert not reads&directions
            margins.extend(costs(a,b,27,dual)['slack'] for dual in [False,True])
        rows.append(dict(A3=targets,T2=src,min_margin=min(margins)))
    assert min(v['min_margin'] for v in rows)>=15872
    assert F(2**32,q)**(70*128)<F(1001,1000)
    assert (983270775**2+1)%q==0 and 2*32**2<q
    return rows

def endpoint():
    regular=[]
    for d in (4,5):
        l2=(Q-1)*F(Q-1,Q-2)**d*mix.moment(16,d,1)
        full=l2*8
        physical=l2*F(q-1,Q-1)*(q-1)*16
        regular.append((full,physical))
    (a,b),(c,d)=regular
    single=F(18,Q)
    test=[F1,a+c,c,b+d,single,d+single*a]
    assert 36*F(2,Q)**2+32*mix.lane(16,9)<pow2(-242)
    return [bits(z) for z in test]

# (number of R outputs, number of independent raw T2 polynomials, degree,
#  error exponent, absolute moment tilt per million, cap on centered energy)
PARAM={2:(1,102,414,1800,142000),4:(2,202,862,1790,140000),8:(4,300,2800,1550,190000)}
@lru_cache(None)
def cap(n):
    m,k,b,i,g=PARAM[n]
    assert k%2==0
    diff=2048*m-16*k
    if n==8:assert (k+1)*pow2(b-diff)<pow2(-580)
    else:assert diff>=b
    u=F(i,10**6)
    uniform=up(shifted(n,u)*factorial(k)/(g*u)**k)
    error=up(pow2(-b)*F(n*224*1023,g)**k)
    return up(uniform+error)
@lru_cache(None)
def clipped(n,t):
    m,k,b,i,g=PARAM[n]
    y=t*(n*224*1023)
    err=expu(y) if y<=k else up((k+1)*y**k/factorial(k))
    return up(shifted(n,t)+pow2(-b)*err+expu(t*g)*cap(n))
DENS=F(1001,1000)
@lru_cache(None)
def images(t,l):
    assert 0<2*l<100
    size2=clipped(2,t*100/l)
    size4=clipped(4,t*100/(100-2*l))
    row8=up(DENS*root(size2**(2*l)*size4**(100-2*l),100))
    row9=mgf(8,t)+pow2(-4000)*expu(8*224*1023*t)
    assert (49152-32768)//2-4000>4000
    return up(DENS*row8*row9*clipped(8,t))
def partial(shape,s):
    z=DENS
    for mode in shape:
        if mode==1:z*=F(513,512)**32*mgf(1,s)
        if mode==2:z*=F(9,8)**16*root(mgf(1,2*s),2)
        if mode==8:z*=F(3,2)**16*root(mgf(1,8*s),8)
        assert mode in (1,2,8)
    return up(z)
def combine(u,shape,loss,i,l,j):
    t=F(i,10**6)
    h=images(t,l)
    if j:
        gap=u-(24+len(shape))*115808-(3-len(shape))*344960
        m=partial(shape,t*(100-j)/j)
        z=up(root(h**(100-j)*m**j,100)*expu(-t*F(100-j,100)*gap))
    else:
        gap=u-24*115808
        z=up(h*expu(-t*gap))
    assert gap>0
    return pow2(-loss)*z,dict(partials=list(shape),class_bits=loss,tilt=i,inner_weight=l,partial_weight=j,
                           excess=gap,charged_bits=bits(pow2(-loss)*z))
def transfer(z):
    k=(9*bits(z)-6)//10
    return F(1009,1000)*pow2(-k)
def certificate(u,include_partial=True):
    branches=[((2,2,1),428,37,19),((8,2,1),416,36,25),((8,8,1),412,36,31),
              ((8,1),372,33,29),((2,1),396,35,19),((1,),232,29,15)]
    loss=endpoint()
    if not include_partial:
        branches=[((),427,37,0)]
        loss=[0]
    total=pow2(-220)+DENS*(2*cap(2)+cap(4)+cap(8))
    terms=[]
    for (shape,i,l,j),b in zip(branches,loss,strict=True):
        z,row=combine(u,shape,b,i,l,j)
        total+=z
        terms.append(row)
    return dict(limit=u,uniform_bits=bits(total),ideal_bits=bits(transfer(total)),branches=terms)
def report():
    assert 224*(6*256+4)==344960 and 224*(513+4)==115808
    assert 12*70*pow2(-15872)+pow2(-580)+pow2(-4000)+pow2(-242)<pow2(-220)
    both=certificate(3740000)
    simple=certificate(3250000,False)
    assert both['ideal_bits']>=170 and simple['ideal_bits']>=170
    mean=11*9*224*513
    return dict(map=geometry(),endpoint=endpoint(),caps={n:dict(param=x,tail_bits=bits(cap(n))) for n,x in PARAM.items()},
                image=simple,joint=both,reference_mean_low=mean,reference_gap=mean-11350848,
                remaining=24950000-11000000-1300000-49152-both['limit'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

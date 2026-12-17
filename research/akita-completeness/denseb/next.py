import json
from fractions import Fraction as F
from math import factorial,ceil
from bounds import HERE,score,envelope,ppm
q=2**32-99
Q=q**4
M=38192
rho=F(319,500)
W=1300000000
P=1730000
E=24900000
alpha=F(2**32,q)
V=6*(sum(F(i**4,32) for i in range(-16,16))-F(171,2)**2)+F(9,4)
assert V==F(141183,4)

def down(x):
    assert 0<=x<=40
    return sum(F(x)**k/factorial(k) for k in range(100))
def up(x):
    assert 0<=x<=4
    return down(x)+2*x**100/factorial(100)
def partial():
    mass=F(8*q*q,Q)
    weights=12*224
    error=(weights*1026)**2*mass
    moment=12*416*alpha*V+error
    mu=weights*alpha*F(1029,2)
    return moment/(P-mu)**2

def response_images():
    v=F(json.loads((HERE.parent/'single'/'bounds.json').read_text())['variance_upper'][0])
    assert v<F(4862,10**6)
    t=F(7,5)
    def factor(x):
        return 1+x*rho**31+v*(up(x)-1-x)
    coeff=1+F(12,1024)
    theta=t/(M*coeff)
    h0=F(12*W,11*1024)
    mu=96*115248*alpha
    variance=96*416*alpha*V
    correction=variance*theta**2/(2*(1-2052*theta/3))
    margin=E-P-49152-h0-coeff*(9805824+8*M)-mu
    assert 2052*theta<3 and margin>0
    single=F(ceil(factor(t)*10**14),10**14)
    paired=F(ceil(factor(2*t)*10**14),10**14)
    return single**424*paired**40/down(theta*margin-correction)
def calculation(i,record=None):
    j=record if record is not None else json.loads((HERE/f'refined{i}.json').read_text())
    cols=j['columns']
    counts=[sum(c[k][0] and (512*k+z-3312)//80 not in (1,4) for z,c in enumerate(cols)) for k in range(6,12)]
    assert min(counts)>=40
    missing=[z for z,row in enumerate(cols) if not any(r[0] for r in row)]
    assert missing==list(range(224,232))
    used={}
    for z,row in enumerate(cols):
        for k,r in enumerate(row):
            if r[0]:
                t,plane=divmod(k*512+z-3312,8)
                key=(t-30 if i==0 and t//10==4 else t,plane)
                used.setdefault(key,[]).append(z)
    pairs=[p for p in used.values() if len(p)>1]
    assert all(len(p)==2 and p[0]!=p[1] for p in pairs)
    assert len(set(v for x in pairs for v in x))==2*len(pairs)<=80
    result=score(j,i==0)
    reject,_,_,_=envelope(cols)
    density=F(result['density_ppm'],10**6)
    bad=F(10**6-next(x['joint_success_lower_ppm'] for x in result['estimates'] if x['cap']==W),10**6)
    affine=density*1536**2*q**2*F(1,16**40)
    assert affine<F(1,2**74)
    pmass=partial()
    linked=density*response_images()/(1-reject)
    assert E<24980000
    l4mass=1/down(F(163,10**6)*(24980000-E))
    error=bad+affine+pmass+linked+l4mass
    if record is None:assert error<F(5,1000)
    return dict(anchor_counts=counts,missing=missing,correlated_pairs=len(pairs),
                rank_bits=505,affine_bits=74,raw_exception_ppm=ppm(bad),
                planes_and_images_ppm=ppm(linked),
                partial_ppm=ppm(pmass),l4_energy=E,conditional_retry_ppm=ppm(l4mass),
                between_l3_l4_lower_ppm=10**6-ppm(error))
if __name__=='__main__':
    print(json.dumps({n:calculation(i) for i,n in enumerate(['repeated','distinct','sampled'])},indent=2))

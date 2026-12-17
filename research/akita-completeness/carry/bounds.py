"""Rational arithmetic for local exposures in the fp32 dense 30-variable profile."""
import json
from fractions import Fraction as F
from math import ceil, comb, isqrt
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selection'))
from law import cylinders
from tail import exp_upper,up,transfer

Q=2**32-99
D=2048
K=128
C=F(2**32,Q)
ONE=F(1)


def bits(p):
    assert 0<p<1
    b=p.denominator.bit_length()-p.numerator.bit_length()
    return b-int(p*2**b>=1)


def expneg(x):
    assert 0<=x<=64
    small=x/8
    h=ONE
    for j in range(80,0,-1):
        h=1+h*small/j
    return F(ceil(2**144/h**8),2**144)


def geometry():
    schedule,=[o['schedule'] for o in json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())['rows']
               if o['schedule']['root']['input_witness_len']==2**30]
    levels=[schedule['root'],*schedule['recursive_folds'][:3]]
    widths=[2560,256,1024,512]
    dims=[2048,2048,128,128]
    blocks=[1024,110,30,12]
    lengths=[2**30,57546368,3908608,755712]
    offsets=[]
    for j,l in enumerate(levels):
        p=l['params']
        g,=p['groups']['entries']
        a=g['profile']
        d=g['opening']
        assert p['witness_chunk']['num_chunks']==1
        assert l['input_witness_len']==lengths[j]
        assert a['blocks']['live_blocks']==blocks[j]
        assert a['inner']['digits']==dict(log_basis=[7,3,4,4][j],num_digits=[5,1,1,1][j])
        m=a['inner']['matrix']
        assert m['input_width']==widths[j] and m['output_rank']==[1,1,10,8][j]
        assert m['security_route']['Linf']['ring_dimension']==dims[j]
        assert a['outer']['matrix']['sis_table_key']['ring_dimension']==[256,256,128,128][j]
        assert d['fold_challenge_config']==dict(count_pm1=31,count_pm2=10 if j==0 else 0)
        assert d['num_digits_fold']==[6,3,3,2][j]
        assert d['log_basis_open']==[3,4,4,5][j]
        assert a['outer']['digits']==dict(log_basis=d['log_basis_open'],num_digits=d['num_digits_open'])
        if j<2:
            assert d['num_digits_open']==[11,8][j]
            assert p['source_encoding']=='CanonicalCoefficientTable'
            w=d['opening_method']['SubringCoefficientPacking']['challenge_subring_dimension']
            assert w==[64,128][j]
            offsets.append(widths[j]*D*d['num_digits_fold']+blocks[j]*4*w*d['num_digits_open'])
        else:
            assert p['source_encoding']=={'TensorSubfieldProjection':{'extension_degree':4}}
    assert offsets==[16768*D,15808*128]
    assert all(Q%j for j in range(2,isqrt(Q)+1))
    order=next(k for k in range(1,4097) if pow(Q,k,4096)==1)
    assert order==1024 and pow(Q,64,256)==1 and pow(Q,32,256)!=1
    assert pow(2,(Q-1)//2,Q)==Q-1 and 2*128**2<Q
    edges=[]
    for b in range(65,110):
        p=max(0,b*256-16768)
        e=min(1024*11,(b+1)*256-16768)
        sizes=[min(11*i+11,e)-max(11*i,p) for i in range(p//11,(e-1)//11+1)]
        assert len(sizes)<=25 and sizes.count(11)>=11
        partial=[k for k in sizes if k<11]
        assert len(partial)<=2 and partial!=[1,1]
        if 1 in partial:
            edges.append(b)
    assert edges==[67,74,78,85,89,96,100,107]
    assert 16768+1024*11==109*256+128
    early=[]
    for b in range(30):
        x=b*1024-15808
        if 0<=x and x+1024<=110*128 and (x+1023)//128<65:
            assert x%128==64 and (x+1023)%128==63
            assert 64*128==4*256*8
            early.append([b,x//128,(x+1023)//128])
    assert [e[0] for e in early]==list(range(16,23))
    return dict(root_order=order,first_T_offset=offsets[0],second_T_offset=offsets[1],
                single_column_boundary_rows=edges,T2_early_windows=early)


def row_mgf(theta):
    cosh=up((exp_upper(16*theta)+expneg(16*theta))/2)
    def one(n,k):
        p=min(ONE,F(224*8**2,n*16**2))
        return up(cosh**(31-k)*(1+p*(cosh-1))**k)
    mix=sum(comb(n,k)*one(n,k) for n,k,_ in cylinders(128,31,2**98))/2**98
    return up(max(mix,one(128,31)))


def nonce():
    records=[]
    for h,(b,d,n,a,m,w) in enumerate([(8,6,2560*2048,64,1024,71),
                                        (16,3,256*2048,4,110,31),
                                        (16,3,1024*128,16,30,31)]):
        ends=[(b//2-i)*((b**d-1)//(b-1))+1 for i in (1,0)]
        var=a*a*m*w
        if h<2:
            tail=sum(n*expneg(F(e**2,2*var)) for e in ends)
        else:
            tail=sum(n*expneg(e*t)*row_mgf(t)**m for e,t in zip(ends,[F(18,1000),F(206,10000)]))
        hi=ceil(tail*10**10)
        records.append(dict(level=h,overflow=ends,failure_per_10_billion=hi,
                            retry_failure_bits=bits(F(hi,10**10))*4096))
    upper=[F(row['failure_per_10_billion'],10**10) for row in records]
    density=ONE
    for x in upper:
        assert x<F(1,200)
        density/=1-x
    assert density<F(1009,1000)
    return dict(rows=records,selected_density_ppm=ceil(density*10**6),
                cumulative_TV_ppm=ceil((1-1/density)*10**6))


def ranks():
    assert C**2048<2
    margin=min(32768*max(2,r-2)-6144*r for r in range(1,26))
    assert margin==40960
    assert min(5888*h-6144*r for r,h in [(1,2),(2,3)])>=5376
    unit=F(comb(D,K)*Q**K*2**256,8**1792)*C**256
    singular=2*F(comb(D//2,K//2)*Q**(K//2)*2**256*64**256,8**2048)*C**256
    assert bits(unit+singular)>=336
    assert 2*comb(D//2,K//2)*Q**(K//2)*2**256>8**768
    assert 33**2<2**11
    fail=20*Q**64*F(2**11,Q)**1024
    assert bits(fail)>=19450
    return dict(full_rank_margin=margin,edge_bits=bits(unit+singular),single_factor_bits=bits(singular),
                T2_bits=bits(fail))


def group_moment(n,k):
    """Moments of twice the centered, weighted sum of 8 digits per scalar."""
    choose=[[comb(i,j) for j in range(i+1)] for i in range(k+1)]
    def combine(a,b):
        return [sum(c*a[j]*b[i-j] for j,c in enumerate(choose[i])) for i in range(k+1)]
    def power(a,x):
        z=[1]+[0]*k
        while x:
            if x%2:
                z=combine(z,a)
            x//=2
            if x:
                a=combine(a,a)
        return z
    base=[sum((2*i*i-43)**j for i in range(-8,8)) for j in range(k+1)]
    w2=[x*2**j for j,x in enumerate(base)]
    grp=combine(base,combine(w2,combine(w2,w2)))
    return F(power(grp,2*n)[k],16**(8*n)*2**k)


def energy():
    k=128
    mu=lambda n: n*301
    def tail(n,t,u):
        v=1+t
        avg=lambda w: up(sum(v**(w*i*i) for i in range(-8,8))/16)
        return up(C**4*avg(1)**8*avg(2)**24/v**(u//(n//4)))**(n//4)
    normal=696000
    exceptional=735000
    second=449000
    n=2048
    assert mu(n)==616448
    p1=tail(n,F(38,10000),normal)
    p2=tail(1280,F(46,10000),second)
    moment=group_moment(n,k)
    pe=C**n*moment/(exceptional-mu(n))**k
    assert min(bits(p1),bits(p2),bits(pe))>=210
    p=(109*p1+8*(pe+F(1,2**336))+7*(p2+F(1,2**19450))+F(109,2**5000))*F(1009,1000)
    assert bits(p)>=201
    last=224*64*128
    return dict(T1_regular=normal,T1_regular_bits=bits(p1),T1_edge=exceptional,
                T1_edge_bits=bits(pe),T1_last=last,T1_total=101*normal+8*exceptional+last,
                T2_per_window=second,T2_per_window_bits=bits(p2),T2_seven=7*second,
                uniform_joint_bits=bits(p),ideal_joint_bits=transfer(bits(p)))


def compute():
    return dict(layout=geometry(),nonce=nonce(),rank=ranks(),energy=energy())


if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(compute(),indent=2))

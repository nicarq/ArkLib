"""Check two full B pivots and evaluate their negative-binary witness suffix."""
from fractions import Fraction as F
from hashlib import sha256, shake_256
from math import ceil, isqrt
from struct import iter_unpack
from geometry import ROOT, Q, geometry, after_A2, old_reads
import json
import sys
sys.path[:0]=[str(ROOT/s) for s in ['independent','extension','reachability','witness']]
import audit, occupied, rust_check
from forward import solved_inverse, planes
from prefix import ZERO, pack, unpack, mul
from history import correlations,dot


def negacyclic(x,y):
    n=len(x)
    assert len(y)==n
    z=[0]*n
    for j,b in enumerate(y):
        if b:
            for k,a in enumerate(x):
                z[(j+k)%n]+=a*b*(-1 if j+k>=n else 1)
    return tuple(v%Q for v in z)


def polynomials(values,n=128):
    assert len(values)%n==0
    return [tuple(values[j:j+n]) for j in range(0,len(values),n)]


def add(x,y):
    return tuple((v+w)%Q for v,w in zip(x,y,strict=True))


def binary(values):
    assert all(0<=x<Q for x in values)
    d=[-(((-x)%Q >> j)&1) for j in range(32) for x in values]
    assert list(values)==[sum(a*2**j for j,a in enumerate(d[i::len(values)]))%Q
                          for i in range(len(values))]
    return d


def apply_setup(u,v,start=0,n=128):
    out=(0,)*n
    for k,row in v.items():
        a=tuple(u.get(n*(start+k)+i,0) for i in range(n))
        if any(a) and any(row):
            out=add(out,negacyclic(a,row))
    return out


def suffix(u,y):
    first=binary(y)
    image=apply_setup(u,dict(enumerate(polynomials(first))))
    second=binary(image)
    payload=apply_setup(u,dict(enumerate(polynomials(second,64))),n=64)
    digits=first+[0]*8192+second+[0]*4096
    return [pack(v) for v in polynomials(digits)],image,payload


def known_source(u,rows,alternate):
    z=[[0]*128 for _ in range(512)]
    images=[]
    for b in range(12):
        c=tuple((-1)**j if alternate and b>=6 else 1 for j in range(31))+(0,)*97
        block={j:v for j,v in enumerate(rows[512*b:512*(b+1)]) if any(v)}
        assert 0 not in block
        for j,v in block.items():
            z[j]=[a+b for a,b in zip(z[j],mul(v,c))]
        for k in range(8):
            images.extend(pack(t) for t in planes(apply_setup(u,block,512*k),32,7))
    assert all(-528<=v<=495 for p in z for v in p)
    return [pack(t) for p in z for t in planes(p,32,2)]+[ZERO]*84+images


def bound(state,trace):
    blocks=[state[i*256:i*256+244] for i in range(7)]
    e,diagonal,cross=[],[],0
    for i,b in enumerate(blocks):
        g=correlations(b,b,128)
        e.append(g[0])
        diagonal.append(128*dot(g[1:],g[1:]))
        assert f'pair {i} {i} {g[0]} {diagonal[-1]}' in trace
        for j,a in enumerate(blocks[:i]):
            v=correlations(b,a,128)
            cross+=128*dot(v,v)
            assert f'pair {i} {j} {v[0]} {128*dot(v,v)}' in trace
    alpha=F(12,25)
    d=[F(2*31*30*h,128*127) for h in diagonal]
    op=max(e)+isqrt(sum(diagonal)+2*cross)+1
    var=ceil(sum(d)/alpha+4*(F(31,128)/alpha)**2*(cross+op*128*46080))
    gap=31*sum(e)-776026197-sum(isqrt(ceil(x*(1/alpha-1)))+1 for x in d)
    cv=audit.read('results/bounds.json')['128']['rational']
    assert F(cv['excess'])<=F(91,100000)
    refined=ceil(sum(d)/alpha+4*(F(3102821,12800000))**2*(cross+op*128*46080))
    return dict(energy=sum(e),gap=gap,variance=var,refined_variance=refined,
                refined_upper_ppm=ceil(F(10**6*refined,refined+gap**2)) if gap>0 else 10**6,
                upper_ppm=ceil(F(10**6*var,var+gap**2)) if gap>0 else 10**6)


def read_case(dependent):
    c=occupied.tape()[0] if dependent else audit.read('reachability/coins.json')
    _,known,raw,seen=audit.replay(c)
    rows=polynomials([x if x<128 else x-256 for x in raw])
    assert len(rows)==5904 and not any(any(p) for p in rows[5712:])
    v={j:unpack(x) for j,x in enumerate(rows[3312:5712]) if any(x)}
    reads=after_A2()
    assert seen==reads|set(v)|{2400+j for j in v}
    u={int(k):x for k,x in c['setup'].items()}
    assert all(apply_setup(u,v,i*2400)==ZERO for i in range(2))
    orig=polynomials([x for x, in iter_unpack('<h',known)])
    assert known_source(u,rows,dependent)==orig
    occupied_columns={j%512 for j,p in enumerate(rows) if any(p)}|set(range(80,272))
    avoid=reads|set(range(480))
    pivots=[[k for j in v if (k:=2400*i+j) not in avoid and
             (k>=4096 or k%512 not in occupied_columns)] for i in range(2)]
    assert all(pivots)
    return u,rows,v,orig,pivots


def vary(u,rows,v,orig,pivots,y,dependent):
    new=u.copy()
    for i in range(2):
        k=min(pivots[i])
        assert all(k*128+j not in new for j in range(128))
        delta=negacyclic(y[128*i:128*i+128],solved_inverse(v[k-2400*i]))
        new.update({128*k+j:a for j,a in enumerate(delta) if a})
        assert apply_setup(new,v,i*2400)==tuple(y[128*i:128*i+128])
    extra,img,payload=suffix(new,y)
    assert (extra,img,payload)==suffix(u,y)
    source=rows[:5712]+extra
    expanded=known_source(new,source,dependent)
    assert expanded==known_source(u,source,dependent)
    changed=[j for j,(a,b) in enumerate(zip(orig,expanded,strict=True)) if a!=b]
    check=dict(nonzero_B=sum(bool(z) for z in y),nonzero_F1=sum(bool(z) for z in img),
               nonzero_F2=sum(bool(z) for z in payload),
               nonzero_suffix=sum(bool(z) for p in extra for z in p),
               changed_known_L4=len(changed), changed_kept_L4=sum(j%256<244 for j in changed),
               state_digest=sha256(bytes(x%256 for p in expanded for x in p)).hexdigest())
    c=occupied.tape()[0] if dependent else audit.read('reachability/coins.json')
    c['setup']={str(j):a for j,a in new.items()}
    trace=rust_check.verify(c,audit.stream,source,expanded,y,img,payload)
    check['rust_verified']=True
    if not dependent:
        check['admission']=bound(expanded,trace)
        if check['admission']['upper_ppm'] <= 18318:
            assert audit.certificate(trace)['cantelli_upper_ppm']==check['admission']['upper_ppm']
    return check


def run(dependent):
    u,rows,v,orig,pivots=read_case(dependent)
    plain=tuple((-((i%7+1)<<21))%Q for i in range(256))
    dense=tuple(int.from_bytes(shake_256(f'compression-{i}'.encode()).digest(8),'little')%Q
                for i in range(256))
    info=dict(pivot_counts=[len(x) for x in pivots],pivots=[min(x) for x in pivots])
    for key,y in [('planes_21_23',plain),('all_planes',dense)]:
        info[key]=vary(u,rows,v,orig,pivots,y,dependent)
    if not dependent:
        assert not any(k//128 in range(42,48) for k in u)
        assert not any(122<=k//128%512<128 and k//128<4096 for k in u)
        assert not any(122<=j%512<128 and any(p) for j,p in enumerate(rows))
        assert all((2*j+r)%256 >=244 for j in range(122,128) for r in range(2))
        assert 2 not in after_A2() and 2 not in {j//128 for j in u}
        assert all(k//128%512 not in {2,82,210} for k in u if k//128<4096)
        assert not any(j%512 in (2,82,210) and any(p) for j,p in enumerate(rows))
        branch=dict(u)
        branch[2*128]=4
        coupled=list(plain)
        coupled[0]=(coupled[0]-2)%Q
        nonzero=vary(branch,rows,v,orig,pivots,coupled,False)
        assert nonzero['nonzero_F1']==nonzero['nonzero_F2']==1
        assert nonzero['admission']['upper_ppm']<18320
        info['both_F_outputs']=nonzero
        info['dense_both_F']=vary(branch,rows,v,orig,pivots,dense,False)
        t=info['planes_21_23']
        assert t['changed_kept_L4']==0 and t['admission']['upper_ppm']==18318
    return info


if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(dict(windows=geometry(),original=run(False),dependent=run(True)),indent=2))

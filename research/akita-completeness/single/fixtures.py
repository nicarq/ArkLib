"""Exact integer Gram calculations on the physical L4 tensor and two controls."""
from admission import admission,ROOT
from math import isqrt
from random import Random
from struct import iter_unpack
import sys,json
sys.path.insert(0,str(ROOT/'independent'))
import audit

def pack(x):
    w=[0]*128
    for j,v in enumerate(x):
        i,c=divmod(j,4)
        h=i%16+64*(i//16)
        w[h+16*c]+=v
        if c:
            if i<16:w[h+128-16*c]-=v
            else:w[h-16*c]+=v
    assert sum(a*a for a in w)==sum(v*v*(1 if j%4==0 else 2) for j,v in enumerate(x))
    return w

def dense(aligned):
    rng=Random(653)
    y=[]
    low_count=180
    for j in range(1972):
        if j<1024: v=4 if j%2 else 9
        elif j>=1780:
            y.append(pack([-rng.getrandbits(1) for _ in range(128)]))
            continue
        elif (j-1024)%7==6:v=1
        elif low_count:
            v=9
            low_count-=1
        else:v=10
        signs=[2*rng.getrandbits(1)-1 for _ in range(128)]
        y.append(pack([v*(1 if aligned else s) for s in signs]))
    assert low_count==0
    return y

def polynomial(row):
    out=0
    for a in reversed(row):
        out=(out<<32)+a
    return out

def product(a,b):
    c=sum(x*y for x,y in zip(a,b))
    base=2**32
    result=[0]*128
    for k in range(255):
        v=(c+base//2)%base-base//2
        c=(c-v)//base
        result[(k-127)%128]+=v*(1 if k>=127 else -1)
    assert c==0
    return result

def gram(rows):
    assert len(rows)<=2048 and all(len(r)==128 and max(map(abs,r))<=32 for r in rows)
    assert 256*128*32**2<2**31
    state=rows+[[0]*128]*(2048-len(rows))
    blocks=[state[i:i+256] for i in range(0,2048,256)]
    direct=[[polynomial(r) for r in b] for b in blocks]
    reverse=[[polynomial(r[::-1]) for r in b] for b in blocks]
    off=cross=energy=0
    for i in range(8):
        for j in range(i+1):
            c=product(direct[i],reverse[j])
            if i==j:
                energy+=c[0]
                off+=128*sum(v*v for v in c[1:])
            else:cross+=128*sum(v*v for v in c)
    assert energy==sum(x*x for r in rows for x in r)
    result=admission(energy,off,2*cross)
    result.update(diagonal_off=off,one_cross=cross,frobenius_floor=isqrt(off+2*cross))
    return result

def report():
    trace,known,_,_=audit.replay(audit.read('reachability/coins.json'))
    data=[v for v, in iter_unpack('<h',known)]
    prev=audit.certificate(trace.splitlines())
    main=[data[i:i+128] for i in range(0,len(data),128)]
    original=gram([p if j%256<244 else [0]*128 for j,p in enumerate(main)])
    full=gram(main)
    assert original['diagonal_off']==prev['off']
    assert original['one_cross']==prev['cross']
    assert original['energy']==sum(prev['energies'])==30141300
    spread=gram(dense(False))
    coherent=gram(dense(True))
    assert spread['energy']==coherent['energy']>24200000
    assert spread['passes'] and not coherent['passes']
    return dict(replayed_projection=original,main_without_suffix=full,synthetic_spread=spread,synthetic_aligned=coherent)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

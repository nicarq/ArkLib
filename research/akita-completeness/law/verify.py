from array import array
from math import gcd,comb
from pathlib import Path
from itertools import chain
from collections import Counter
import csv
import sys

q=2**32-99
here=Path(__file__).resolve().parent

def center(v):
    return (v+q//2)%q-q//2

def parts(v,n):
    assert len(v)%n==0
    return (v[i:i+n] for i in range(0,len(v),n))

def integer(a):
    return int.from_bytes(b''.join((x%q).to_bytes(12,'little') for x in a),'little')

def terms(z,n):
    assert z>=0
    b=z.to_bytes(24*n,'little')
    return [int.from_bytes(b[i:i+12],'little')%q for i in range(0,len(b),12)]

def reduced(z,n):
    c=terms(z,n)
    return [center(a-b) for a,b in zip(c[:n],c[n:])]

def digits(x,radix,n):
    high=(radix//2-1)*((radix**n-1)//(radix-1))
    v=x%q
    v=v-q if v>min(q//2,high) else v
    for _ in range(n):
        v,r=divmod(v+radix//2,radix)
        yield r-radix//2
    assert v==0

def planes(xs,b,n,width):
    out=array('b')
    for col in parts(xs,width):
        for plane in zip(*(digits(x,b,n) for x in col)):
            out.extend(plane)
    return out

def unpack(v):
    out=array('b')
    for p in parts(v,128):
        for k in range(32):
            offset=k%16+64*(k//16)
            out.append(p[offset])
            for j in (16,32,48):
                s=p[offset+j]+(1 if k>=16 else -1)*p[(offset-j)%128]
                assert s%2==0
                out.append(s//2)
    return out

def mt(seed):
    mask=2**64-1
    a=[seed]
    for i in range(1,312):
        a.append((6364136223846793005*(a[-1]^(a[-1]>>62))+i)&mask)
    while True:
        for i in range(312):
            x=(a[i]&~(2**31-1))|(a[(i+1)%312]&(2**31-1))
            a[i]=a[(i+156)%312]^(x>>1)^(0xb5026f5aa96619e9 if x%2 else 0)
        for x in a:
            x^=(x>>29)&0x5555555555555555
            x^=(x<<17)&0x71d67fffeda60000
            x^=(x<<37)&0xfff7eee000000000
            yield x^(x>>43)

def read(path,name,fmt='q'):
    return array(fmt,(path/name).read_bytes())

def matrix(s,x,n,m,rank):
    lhs=[integer(a) for a in parts(x,n)]
    assert len(lhs)==m and len(s)>=rank*m*n and m*n*(q-1)**2<2**96
    return list(chain.from_iterable(reduced(sum(v*integer(s[(r*m+i)*n:(r*m+i+1)*n])
         for i,v in enumerate(lhs) if v),n) for r in range(rank)))

def prefix(path,different,setup,s2):
    live=[327,492,703,891,1010,359]
    first=read(path,'first')
    rng=mt(23915804)
    s1={}
    c0=[0]*2048
    c0[::32]=[1]*31+[2]*10+[0]*23
    for r in range(4,60):
        h=43*r
        assert 6*h==256*r+2*r
        if h<640:
            assert not any(setup[h*2048:(h+1)*2048])
        s1[r,2*r]=c0
    for b,x in zip(live,parts(first,2048),strict=True):
        z=[center(next(rng)) for _ in range(2048)]
        z[:256]=[1]+[0]*255
        assert z==list(x)
        r=max(r for r in range(4,60) if live[(r-4)%6]==b)
        assert 1408<=43*r<2560 and 11*(b%128)>=640
        for i,v in enumerate(parts(planes(x,8,11,256),2048)):
            address=divmod(16768+11*b+i,256)
            assert address not in s1
            s1[address]=v
    assert len(s1)==56+66
    assert not any(setup[:4*2048])
    coeffs=[integer(p) for p in parts(setup[:256*2048],2048)]
    z=[0]*256
    a=[0]*110
    c=[]
    for r in range(110):
        h=[0]*2048
        for i in range(31):
            h[i*16]=-1 if different and (r,i)==(12,8) else 1
        c.append(integer(h))
    for (r,j),v in s1.items():
        assert j!=0
        z[j]+=c[r]*integer(v)
        a[r]+=coeffs[j]*integer(v)
    tt=[reduced(t,2048) for t in a]
    zz=[reduced(t,2048) for t in z]
    left=sum(h*integer(t) for h,t in zip(c,tt))
    right=sum(h*integer(t) for h,t in zip(coeffs,zz))
    assert reduced(left,2048)==reduced(right,2048)
    aq=[x-y for x,y in zip(terms(left,2048)[2048:],terms(right,2048)[2048:])]
    td=planes(list(chain.from_iterable(tt)),16,8,256)
    taps=[integer(u) for u in parts(setup[:224*2048],256)]
    qb=[]
    for r in range(4):
        start,end=(r*110//4,(r+1)*110//4)
        b=sum(h*integer(v) for h,v in zip(taps,parts(td[start*16384:end*16384],256)) if h)
        assert not any(reduced(b,256))
        qb.extend(terms(b,256)[256:])
    logical=unpack(s2)
    def segment(base,x):
        assert logical[base*128:base*128+len(x)]==x
    segment(0,planes(list(chain.from_iterable(zz)),16,3,2048))
    segment(15808,td)
    segment(29*1024+224,planes(aq,16,8,2048))
    segment(29*1024+352,planes(qb,16,8,256))
    for start,end in ((12288,15808),(29*1024+192,29*1024+224),(29*1024+416,30*1024)):
        assert not any(logical[start*128:end*128])
    return Counter((r,j) for r,j in s1)

def negative(x):
    return array('b',(-(((-v%q)>>d)&1) for d in range(32) for v in x))

def response(s,c,width):
    out=[0]*width
    for r,h in enumerate(c):
        for i,x in enumerate(parts(s[128*width*r:128*width*(r+1)],128)):
            if any(x):
                out[i]+=integer(x)*integer(h)
    return list(chain.from_iterable(reduced(v,128) for v in out))

def colex(coins):
    c=[]
    for word in parts(coins[:204],17):
        v=int.from_bytes(word,'little')%(2**129)
        r,signs=divmod(v,2**31)
        h=[0]*128
        for k in range(31,0,-1):
            j=max(j for j in range(128) if comb(j,k)<=r)
            assert not h[j]
            h[j]=1-2*((signs>>(k-1))%2)
            r-=comb(j,k)
        assert not r
        c.append(h)
    return c

def audit(path,different):
    s2,s3,t,baseline,updated=[read(path,n) for n in ('s2','s3','t','setup','lifted')]
    assert prefix(path,different,updated,s2)
    after=[]
    for b,row in enumerate(parts(s2,1024*128)):
        after.extend(matrix(updated,row,128,1024,10))
    assert list(t)==after
    e=planes(list(chain.from_iterable(v[:128] for v in parts(s2,128*1024))),16,8,128)
    d=matrix(baseline,e,128,240,2)
    assert d==matrix(updated,e,128,240,2)
    td=planes(t,16,8,128)
    y=matrix(baseline,td,128,2400,2)
    assert y==list(read(path,'original_y'))
    assert matrix(updated,td,128,2400,2)==[center(193417*k*k+549871) for k in range(256)]
    rng=mt(6815047)
    c2=[[1-2*(next(rng)%2) for _ in range(31)]+[0]*97 for _ in range(30)]
    z2=response(s2,c2,1024)
    logical=planes(z2,16,3,128)+e+td+negative(y)+negative(d)
    logical.extend([0]*(len(s3)-len(logical)))
    assert logical==unpack(s3)
    normalized=set()
    for b in range(6):
        for i in range(128):
            xs=s3[65536*b+i:65536*(b+1):128]
            row=[x-xs[0] for x in xs]
            g=gcd(*row)
            assert g>0 and max(map(abs,row))<=32
            if next(x for x in row if x)<0:g=-g
            normalized.add(tuple(x//g for x in row))
    assert len(normalized)==768
    first=response(s3,colex(read(path,'coins','B')),512)
    assert first==list(read(path,'z','i'))
    W=sum((1+(i%4!=0))*x*x for i,x in enumerate(first))
    row=next(csv.DictReader((here/(path.name+'.csv')).open()))
    assert int(row['firstW'])==W
    assert all(-528<=x<=495 for x in first)
    print(path.name,'matched S2, 300 images, two B2 choices, D2, S3, 768 fixed coefficient tables and first raw score',W,flush=True)

if __name__=='__main__':
    for branch in ('repeated','distinct'):
        audit(Path(sys.argv[1])/branch,branch=='distinct')

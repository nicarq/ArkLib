from pathlib import Path
import sys
import math
from array import array
from itertools import chain
from hashlib import shake_256
import importlib.util

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('integer',HERE.parent/'law/verify.py')
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
q=old.q
parts,center,reduced=old.parts,old.center,old.reduced
integer,planes,negative=old.integer,old.planes,old.negative
def challenge(level,m):
    n=64 if level==0 else 128
    total=(1024,110,30)[level]
    step=(32,16,1)[level]
    twos=10 if level==0 else 0
    if m==2:
        data=array('b',Path('masks').read_bytes())
        start=(0,65536,65536+110*128)[level]
        xs=list(parts(data[start:start+n*total],n))
        k=(math.comb(n,31)*math.comb(n-31,twos)).bit_length()-1+31+twos
        string=shake_256(b'fp32-n30/ideal-mask/test/0'+bytes([level])).digest((total*k+7)//8)
        tape=int.from_bytes(string,'little')
        for j,c in enumerate(xs):
            ones=[i for i in range(n) if abs(c[i])==1]
            other=[i for i in range(n) if i not in ones]
            double=[i for i,t in enumerate(other) if abs(c[t])==2]
            assert len(ones)==31 and len(double)==twos and max(map(abs,c))<=2
            support=lambda seq:sum(math.comb(a,i+1) for i,a in enumerate(seq))
            rank=support(ones)+math.comb(n,31)*support(double)
            mask=sum((int(v<0)<<k0) for k0,v in enumerate(t for t in c if t))
            assert (rank<<(31+twos))+mask==(tape>>(j*k))%(1<<k)
    elif level==2:
        g=old.mt(6815047)
        xs=[[(-1 if next(g)%2 else 1) for _ in range(31)]+[0]*97 for _ in range(total)]
    else:
        xs=[[1]*31+[2]*twos+[0]*(n-31-twos) for _ in range(total)]
        if level==1 and m==1:xs[12][8]=-1
    full=[]
    for row in xs:
        v=array('b',[0])*(step*n)
        v[::step]=array('b',row)
        full.append(v)
    return full

def high(v,d):
    return old.terms(v,d)[d:]
def formal(setup,inp,d):
    return sum(integer(setup[i*d:(i+1)*d])*integer(u) for i,u in enumerate(parts(inp,d)) if any(u))
def ladder(setup,images,depth):
    out=array('b')
    saved=[]
    for d in [128,64]:
        data=negative(images)
        out+=data
        out+=array('b',[0])*(d*64)
        z=formal(setup,data,d)
        saved.append(z)
        out+=planes(high(z,d),8 if depth==11 else 16,depth,d)
        out+=array('b',[0])*(d*depth)
        images=reduced(z,d)
    return out,saved
def tables(s):
    uniq=set()
    for r in range(6):
        for i in range(128):
            xs=s[r*65536+i:(r+1)*65536:128]
            d=[x-xs[0] for x in xs]
            g=math.gcd(*d)
            assert g and max(map(abs,d))<=32
            if next(x for x in d if x)<0:g=-g
            uniq.add(tuple(x//g for x in d))
    assert len(uniq)==768

def verify(path,u,m,delta=None):
    prefix=str(m)
    s2=old.read(path,prefix+'s2')
    s3=old.read(path,prefix+'s3')
    t=old.read(path,prefix+'t')
    c0,c1,c2=(challenge(i,m) for i in range(3))
    live=[327,492,703,891,1010,359]
    cells={}
    b0=[0]*8
    for r in range(4,60):
        cells[r,2*r]=c0[live[(r-4)%6]]
    for i,b in enumerate(live):
        raws=[u[2048*43*r:2048*(43*r+1)] for r in range(i+4,60,6)]
        im=[center(sum(v)) for v in zip(*raws)]
        data=planes(im,8,11,256)
        lo=11*(b%128)*2048
        b0[b//128]+=formal(u[lo:lo+11*2048],data,256)
        for t0,v in enumerate(parts(data,2048)):
            cells[divmod(16768+11*b+t0,256)]=v
    y0=list(chain.from_iterable(reduced(z,256) for z in b0))
    assert sum(any(v) for v in parts(y0,256))==5
    tail=array('b',[0])*((256+2048)*11)
    for z in b0:tail+=planes(high(z,256),8,11,256)
    tail+=array('b',[0])*(256*11)
    ctail,f0=ladder(u,y0,11)
    tail+=ctail
    assert len(tail)==57546368-28032*2048
    tail+=array('b',[0])*(67*2048-len(tail))
    for h,x in enumerate(parts(tail,2048)):
        if any(x):cells[109,128+h]=x
    setup=[integer(v) for v in parts(u[:256*2048],2048)]
    z=[0]*256
    a=[0]*110
    ch=[integer(c) for c in c1]
    for (i,h),v in cells.items():
        a[i]+=setup[h]*integer(v)
        z[h]+=ch[i]*integer(v)
    a=[reduced(v,2048) for v in a]
    z=[reduced(v,2048) for v in z]
    left=sum(h*integer(t1) for h,t1 in zip(ch,a))
    right=sum(h*integer(z1) for h,z1 in zip(setup,z))
    aq=[x-y for x,y in zip(high(left,2048),high(right,2048))]
    assert reduced(left,2048)==reduced(right,2048)
    td=planes(list(chain.from_iterable(a)),16,8,256)
    b1=[]
    for i in range(4):
        b1.append(formal(u,td[(i*110//4)*16384:((i+1)*110//4)*16384],256))
    y1=list(chain.from_iterable(reduced(z,256) for z in b1))
    assert sum(any(v) for v in parts(y1,256))==4
    ctail,f1=ladder(u,y1,8)
    src=planes(list(chain.from_iterable(z)),16,3,2048)+array('b',[0])*(110*512*8)+td
    src+=array('b',[0])*(512*8)
    src+=planes(aq,16,8,2048)
    for v in b1:src+=planes(high(v,256),16,8,256)
    src+=array('b',[0])*(256*8)
    src+=ctail
    assert len(src)==3908608
    src.extend([0]*(len(s2)-len(src)))
    assert old.unpack(s2)==src
    if delta is not None:
        assert not any(delta[:8192]) and not any(delta[256*2048:])
        for r in range(4,60):
            assert not any(delta[43*r*2048:(43*r+1)*2048])
        def zeroformal(inp,d):
            assert not any(old.terms(formal(delta,inp,d),d))
        for v in (y0,y1):zeroformal(negative(v),128)
        for i in range(4):zeroformal(td[(i*110//4)*16384:((i+1)*110//4)*16384],256)
        zeroformal(list(chain.from_iterable(z)),2048)
        for i in range(110):
            assert not any(reduced(sum(integer(v)*integer(delta[h*2048:(h+1)*2048]) for (r,h),v in cells.items() if r==i),2048))
    assert all(any(high(v,d)) for v,d in zip(f0+f1,[128,64]*2))
    changed=array('q',u[:640*2048])
    if delta is not None:
        for i,x in enumerate(delta):
            if x:changed[i]=center(changed[i]+x)
    for i,row in enumerate(parts(s2,1024*128)):
        assert old.matrix(changed,row,128,1024,10)==list(t[i*1280:(i+1)*1280])
    td2=planes(t,16,8,128)
    e=planes(list(chain.from_iterable(v[:128] for v in parts(s2,128*1024))),16,8,128)
    y=old.matrix(u,td2,128,2400,2)
    d=old.matrix(u,e,128,240,2)
    if delta is not None:
        assert d==old.matrix(changed,e,128,240,2)
        assert y!=old.matrix(changed,td2,128,2400,2)
    z2=old.response(s2,c2,1024)
    sz=planes(z2,16,3,128)+e+td2+negative(y)+negative(d)
    for v in [y,d]:sz+=negative(reduced(formal(u,negative(v),128),128))
    assert len(sz)==755712
    sz.extend([0]*(len(s3)-len(sz)))
    assert sz==old.unpack(s3)
    tables(s3)
    print('Prefix',m,'matched both active compression layers, S2, all T2, S3, 768 coefficient classes, perturbation',delta is not None,flush=True)

if __name__=='__main__':
    path=Path(sys.argv[1])
    tape=array('I',Path('fixture').read_bytes())
    assert len(tape)==2560*2048
    for b in range(3):verify(path,tape,b,old.read(path,'delta') if b==2 else None)

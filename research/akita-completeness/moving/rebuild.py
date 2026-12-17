from pathlib import Path
from array import array
from itertools import chain
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'selectors'))
from field import mul,eq,tensor,coords,add,scale,zero
from point import stream
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'denseb'))
from verify import integer,old,center,challenge,planes,reduced,parts,negative,tables,high,formal

def ladder(setup,images,opening,depth):
    out=array('b')
    saved=[]
    for d in [128,64]:
        y,h=negative(images),negative(opening)
        assert len(h)==64*d
        out+=y+h
        v,z=formal(setup,y,d),formal(setup,h,d)
        saved.extend([v,z])
        for product in (v,z):
            out+=planes(high(product,d),8 if depth==11 else 16,depth,d)
        images,opening=reduced(v,d),reduced(z,d)
    return out,saved

def direct(cells,count,n,point):
    stride=2048//n
    pack=eq(point[:stride.bit_length()-1])
    weights=eq(point[11:20 if n==64 else 19])
    out=[0]*(count*4*n)
    for (b,h),v in cells.items():
        for i,a in enumerate(pack):
            k=mul(a,weights[h])
            for j,x in enumerate(v[i::stride]):
                if x:
                    for t,c in enumerate(k):out[(4*b+t)*n+j]+=c*x
    return list(map(center,out))

def carrier(data,mask,n):
    stride=2048//n
    result=[0]*4
    for b,row in enumerate(parts(data,n*4)):
        if not any(row):continue
        c=integer(mask[b][::stride])
        for u,v in enumerate(parts(row,n)):
            result[u]+=c*integer(v)
    flat=lambda f:[center(a) for p in result for a in f(p,n)]
    return flat(reduced),flat(high)

def at_trace(source,point):
    weights=eq(point[5:15])
    basis=[tuple(int(i==k) for k in range(4)) for i in range(4)]
    products=[[mul(b,w) for b in basis] for w in weights]
    out=[]
    for row in parts(source,128*1024):
        ext=[[0]*4 for _ in range(32)]
        for values,tab in zip(parts(row,128),products,strict=True):
            for i,x in enumerate(values):
                if x:
                    bank=ext[i//4]
                    for t,w in enumerate(tab[i%4]):bank[t]+=w*x
        a=[0]*128
        for i,v in enumerate(ext):
            s=i%16+64*(i//16)
            a[s]+=v[0]
            for j in range(1,4):
                a[s+j*16]+=v[j]
                k=s-j*16
                a[k%128]+=v[j] if k>=0 else -v[j]
        out.extend(map(center,a))
    return out

def verify(path,u,delta):
    prefix=''
    m=2
    blob=Path('points').read_bytes()
    assert blob==stream(0)
    root,p1,r,eta,rho=coords(blob)
    theta=tensor(r[2:],eta,rho)
    assert theta!=zero
    print('Tensor factor',theta)
    s2=old.read(path,prefix+'s2')
    s3=old.read(path,prefix+'s3')
    t=old.read(path,prefix+'t')
    c0,c1,c2=(challenge(i,m) for i in range(3))
    entries=[tuple(map(int,line.split())) for line in Path('root').read_text().splitlines()]
    live=list(dict.fromkeys(b for b,k,s in entries))
    assert len(entries)==56 and len(live)==6
    cells={}
    b0=[0]*8
    data0={}
    for b,k,s in entries:
        data0.setdefault((b,k//5),[0]*2048)[0]+=s*128**(k%5)
    assert all(abs(v[0])<2**31 for v in data0.values())
    e0=direct(data0,1024,64,root)
    assert e0==list(old.read(path,'e0'))
    claim=zero
    blocks=eq(root[20:])
    for b in live:claim=add(claim,mul(blocks[b],mul(tuple(e0[b*256:b*256+256:64]),eq(root[5:11])[0])))
    expected=zero
    ws=eq(root[:11])[0]
    wpos=eq(root[11:20])
    for (b,h),v in data0.items():expected=add(expected,scale(mul(ws,mul(wpos[h],blocks[b])),v[0]))
    assert claim==expected and claim!=zero
    print('Root evaluation',claim)
    d0in=planes(e0,8,11,256)
    d0=formal(u,d0in,256)
    q0=carrier(e0,c0,64)[1]
    assert not any(q0)
    for j,x in enumerate(parts(d0in,2048)):
        if any(x):cells[divmod(15360+j,256)]=x
    for k in {k for b,k,s in entries}:
        v=[sum(s*c0[b][j] for b,h,s in entries if h==k) for j in range(2048)]
        assert max(map(abs,v))<=12
        if any(v):cells[divmod(6*k,256)]=v
    for b in live:
        slots=[(k,s) for t,k,s in entries if t==b]
        im=[center(sum(s*u[2048*k+j] for k,s in slots)) for j in range(2048)]
        data=planes(im,8,11,256)
        lo=11*(b%128)*2048
        b0[b//128]+=formal(u[lo:lo+11*2048],data,256)
        for t0,v in enumerate(parts(data,2048)):
            cells[divmod(16768+11*b+t0,256)]=v
    y0=list(chain.from_iterable(reduced(z,256) for z in b0))
    assert sum(any(v) for v in parts(y0,256))==len({b//128 for b in live})
    tail=array('b',[0])*((256+2048)*11)
    for z in b0:tail+=planes(high(z,256),8,11,256)
    tail+=planes(high(d0,256),8,11,256)
    ctail,f0=ladder(u,y0,reduced(d0,256),11)
    tail+=ctail
    assert len(tail)==57546368-28032*2048
    tail+=array('b',[0])*(67*2048-len(tail))
    assert list(tail)==list(old.read(path,'out0'))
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
    e1=direct(cells,110,128,p1)
    assert e1==list(old.read(path,'e1'))
    consistency,q1=carrier(e1,c1,128)
    assert any(q1) and q1==list(old.read(path,'q1'))
    assert consistency==direct({(0,h):v for h,v in enumerate(z)},1,128,p1)
    d1in=planes(e1,16,8,256)
    d1=formal(u,d1in,256)
    for name,v in [('d0',d0),('d1',d1)]:
        assert list(map(center,old.terms(v,256)))==list(old.read(path,name))
        assert any(reduced(v,256)) and any(high(v,256))
    ctail,f1=ladder(u,y1,reduced(d1,256),8)
    src=planes(list(chain.from_iterable(z)),16,3,2048)+d1in+td
    src+=planes(q1,16,8,512)
    src+=planes(aq,16,8,2048)
    for v in b1:src+=planes(high(v,256),16,8,256)
    src+=planes(high(d1,256),16,8,256)
    src+=ctail
    assert len(src)==3908608
    src.extend([0]*(len(s2)-len(src)))
    assert old.unpack(s2)==src
    if delta is not None:
        assert not any(delta[:8192]) and not any(delta[256*2048:])
        forbidden={k for b,k,s in entries}
        forbidden.update((11*b+d)//8 for b in live for d in range(11))
        forbidden.update(11*(b%128)+d for b in live for d in range(11))
        for h in forbidden:
            assert not any(delta[h*2048:(h+1)*2048])
        def zeroformal(inp,d):
            assert not any(old.terms(formal(delta,inp,d),d))
        zeroformal(d1in,256)
        zeroformal(d0in[:256*2048],256)
        for v in (y0,y1):zeroformal(negative(v),128)
        for i in range(4):zeroformal(td[(i*110//4)*16384:((i+1)*110//4)*16384],256)
        zeroformal(list(chain.from_iterable(z)),2048)
        for i in range(110):
            assert not any(reduced(sum(integer(v)*integer(delta[h*2048:(h+1)*2048]) for (r,h),v in cells.items() if r==i),2048))
    assert all(any(high(v,d)) for v,d in zip(f0+f1,[128,128,64,64]*2,strict=True))
    changed=array('q',u[:640*2048])
    if delta is not None:
        for i,x in enumerate(delta):
            if x:changed[i]=center(changed[i]+x)
    for i,row in enumerate(parts(s2,1024*128)):
        assert old.matrix(changed,row,128,1024,10)==list(t[i*1280:(i+1)*1280])
    td2=planes(t,16,8,128)
    e2=at_trace(src,rho)
    assert e2==list(old.read(path,'e2'))
    e=planes(e2,16,8,128)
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
    print('All three partials, D0/D1, both F/H layers, q1, S2, T2 and S3 matched.')
    print('Perturbation preserved D2 and earlier outputs and changed B2. All 768 fixed coefficient classes passed.')
if __name__=='__main__':
    path=Path(sys.argv[1])
    u=array('I',Path('fixture').read_bytes())
    assert len(u)==2560*2048
    verify(path,u,old.read(path,'delta'))

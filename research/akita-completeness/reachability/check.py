"""Independent sparse replay from a fixed root, setup vector and challenge signs."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt

HERE = Path(__file__).resolve().parent
Q = 4294967197


def digit(n,base,length):
    n=(n+Q//2)%Q-Q//2
    bias=(base**length-1)//(base-1)*(base//2)
    assert 0<=n+bias<base**length
    out=[(n+bias)//base**j%base-base//2 for j in range(length)]
    assert sum(x*base**j for j,x in enumerate(out))==n
    return out


def tensor(scalars):
    terms=defaultdict(int)
    for n,a in scalars.items():
        if not a:
            continue
        j,k=divmod(n,128)
        b,r=divmod(k,64)
        t,h=divmod(r,4)
        for e in ((0,) if h==0 else (16*h,-16*h)):
            turn,x=divmod(64*b+t+e,128)
            terms[j*128+x]+=(-1 if turn%2 else 1)*a
    return {i:v for i,v in terms.items() if v}


def replay(tape):
    S={int(i):a for i,a in tape['setup'].items()}
    assert max(S)<5242880 and min(S)>=0 and all(0<a<Q for a in S.values())
    src={}
    for b,x,n in tape['root']:
        for r,u in enumerate(digit(n,128,5)):
            if u:
                src[(2560*b+5*x+r)*2048]=u
    sizes=[]
    for h in range(4):
        d,w,a,m,depth,db,rank,radix,digits,offset,slices,width=[
            (2048,2560,1,1024,6,256,1,8,11,34340864,8,11264),
            (2048,256,1,110,3,256,1,16,8,2023424,4,1792),
            (128,1024,10,30,3,128,2,16,8,423936,1,2400),
            (128,512,8,12,2,128,2,32,7,141824,1,672)][h]
        ring=[64,128,128,128][h]
        assert offset==d*w*depth+[256,512,128,128][h]*digits*m
        assert max(src)<[1073741824*5,57546368,3908608,755712][h]
        challenge=[]
        for b in range(m):
            c=[1]*31+([2]*10 if h==0 else [])
            mode=tape['signs'][h].get(str(b))
            if mode=='negate':
                c=[-x for x in c]
            elif mode=='flip_except_first':
                c=[c[0]]+[-x for x in c[1:]]
            else:
                assert mode is None
            challenge.append(c)
        T=defaultdict(int)
        Z=defaultdict(int)
        rawA=defaultdict(int)
        for address,v in src.items():
            b,res=divmod(address,d*w)
            pos,u=divmod(res,d)
            assert pos>=(5 if not h else 1)
            for row in range(a):
                for k in range(d):
                    entry=S.get((row*w+pos)*d+k,0)
                    if not entry:
                        continue
                    sign,r=divmod(u+k,d)
                    T[b,row,r]+=v*entry*(-1)**sign
            for k,weight in enumerate(challenge[b]):
                sign,r=divmod(u+k*(d//ring),d)
                Z[d*pos+r]+=v*weight*(-1)**sign
        Z={i:x for i,x in Z.items() if x}
        out={}
        for i,v in Z.items():
            pos,u=divmod(i,d)
            for j,x in enumerate(digit(v,radix,depth)):
                if x:
                    out[(pos*depth+j)*d+u]=x
            if h<2:
                for k in range(d):
                    rawA[k+u]+=S.get(d*pos+k,0)*v
        for (b,row,r),n in T.items():
            y,k=divmod(r,db)
            start=max(t*m//slices for t in range(slices) if t*m//slices<=b)
            if h<2:
                for j,weight in enumerate(challenge[b]):
                    rawA[r+j*d//ring]-=weight*(n%Q)
            for j,u in enumerate(digit(n,radix,digits)):
                if not u:
                    continue
                col=(((b-start)*a+row)*(d//db)+y)*digits+j
                if h<3:
                    for l in range(rank):
                        i=(width*l+col)*db
                        assert all(p not in S for p in range(i,i+db))
                key=offset+(((b*a+row)*(d//db)+y)*digits+j)*db+k
                assert key not in out
                out[key]=u
        assert all(v%Q==0 for v in rawA.values())
        sizes.append([len(src),len(Z),len(T),len(out)])
        src=tensor(out) if h>=1 else out
    data=[[src.get(j*128+x,0) for x in range(128)] for j in range(1780)]
    digest=sha256(b''.join(x.to_bytes(2,'little',signed=True) for v in data for x in v)).hexdigest()
    return data,dict(counts=sizes,digest=digest)


def direct(data):
    B=[data[256*b:256*b+244] for b in range(7)]
    energy=0
    maxdiag=0
    off=cross=0
    for i,bi in enumerate(B):
        for j,bj in enumerate(B[:i+1]):
            ac=[0]*128
            for x,y in zip(bi,bj,strict=True):
                if not any(x) or not any(y):
                    continue
                indices=[(k,u) for k,u in enumerate(y) if u]
                for l,v in enumerate(x):
                    if v:
                        for k,u in indices:
                            ac[l-k]+=u*v if l>=k else -u*v
            if i==j:
                energy+=ac[0]
                maxdiag=max(maxdiag,ac[0])
                off+=128*sum(y*y for y in ac[1:])
            else:
                cross+=128*sum(y*y for y in ac)
    return energy,maxdiag,off,cross


def probability(E,dmax,off,cross):
    alpha=F(12,25)
    moment=2*F(31*30,128*127)*off
    correction=isqrt(ceil((1/alpha-1)*7*moment))+1
    mean=31*E-correction
    G=dmax+isqrt(off+2*cross)+1
    var=ceil(moment/alpha+4*(F(31,128)/alpha)**2*(cross+G*128*46080))
    gap=mean-776026197
    assert gap>0
    p=F(var,var+gap**2)
    assert p<F(19204,10**6)
    assert F(980796,1000000)**4096>F(1,2**115)
    return dict(energy=E,off=off,cross=cross,operator_upper=G,
                variance_upper=var,mean_lower=mean,pass_upper=str(p),ppm=ceil(p*10**6))


def main():
    assert __debug__
    coin=json.loads((HERE/'coins.json').read_text())
    data,summary=replay(coin)
    info=json.loads((HERE/'forward.json').read_text())
    assert summary['digest']==info['packed_sha256']
    E,dmax,off,cross=direct(data)
    r=info['result']
    assert E==sum(r['energy']) and off==r['off'] and cross==r['cross']
    summary['independent']=probability(E,dmax,off,cross)
    print(json.dumps(summary,indent=2))


if __name__=='__main__':
    if not __debug__:
        raise ValueError("No Python optimization")
    main()

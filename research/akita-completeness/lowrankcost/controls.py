from collections import Counter
from cmath import exp
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, pi, sin
from price import cycle_collision, packing_collision


def packed(n):
    k=n//8
    halves=[(j,j+4*k) for j in range(k)]
    paired=[(a*k+i,(8-a)*k+i) for i in range(k) for a in (1,2,3)]
    singles=[j for t in halves for j in t]
    assert sorted(singles+[j for t in paired for j in t])==list(range(n))
    return singles,paired


def negashift(x,i):
    n=len(x)
    return [(-1 if s>i else 1)*x[(i-s)%n] for s in range(n)]


def mapped(x):
    singles,pairs=packed(len(x))
    return tuple([x[i]%16 for i in singles]+[t%16 for i,j in pairs for t in (x[i]-x[j],x[i]+x[j])])


def signature(x):
    singles,pairs=packed(len(x))
    return tuple([x[i]%2 for i in singles]+[(x[i]+x[j])%2 for i,j in pairs])


def supports(n,w):
    for positions in sorted(combinations(range(n),w),key=lambda p:p[::-1]):
        yield tuple(int(i in positions) for i in range(n))


def masks(n,w,length):
    for x in list(supports(n,w))[:length]:
        for signs in product((-1,1),repeat=w):
            order=iter(signs)
            yield tuple(next(order) if bit else 0 for bit in x)


def count_controls():
    n=8
    for w in range(1,n):
        S=list(supports(n,w))
        assert sum(signature(x)==signature(y) for x,y in product(S,repeat=2))==packing_collision(n,w,2)
        for t in range(1,n):
            def periodic(x,y):
                return all((x[i]^y[i])==(x[(i+t)%n]^y[(i+t)%n]) for i in range(n))
            assert sum(periodic(x,y) for x,y in product(S,repeat=2))==cycle_collision(n,w,t)
    print("ordered support counts matched brute force at all 7 nontrivial weights and 7 lags")


def mask_controls():
    n,w=8,3
    labels=[i for i in range(1,16) if i!=8]
    law=list(masks(n,w,32))
    rows=[[(negashift(x,i),signature(negashift(x,i))) for x in law] for i in range(n)]
    counts=Counter()
    for i in range(n):
        with_label={k:[tuple((k*u)%16 for u in mapped(x)) for x,s in rows[i]]
                    for k in labels+[8]}
        for k in labels+[8]:
            seen={}
            for (x,s),f in zip(rows[i],with_label[k]):
                key=s if k==8 else tuple(t%2 for t in x)
                assert seen.setdefault(f,key)==key
                counts["parity" if k==8 else "single"]+=1
        for j in range(i+1,n):
            G=[mapped(x) for x,s in rows[j]]
            for a,b in product(labels,repeat=2):
                scale=gcd(16,gcd(a,b))
                kind="ordinary" if scale<4 else "half" if j-i==4 else "cycle"
                seen={}
                for (x,s),f,g in zip(rows[i],with_label[a],G):
                    key=tuple((u+b*v)%16 for u,v in zip(f,g))
                    if kind=="half":
                        check=tuple(t%2 for t in x[:1]+x[4:5])+tuple((x[t]+x[t+4])%2 for t in range(1,4))
                    elif kind=="cycle":
                        check=tuple((x[t]+x[(t+j-i)%n])%2 for t in range(n))
                    else:
                        check=tuple(t%2 for t in x)
                    assert seen.setdefault(key,check)==check
                    counts[kind]+=1
    print("frequency tests on the truncated colex law with signs",sorted(counts.items()))


def grid():
    n=8
    law=list(masks(n,2,16))
    for a,b in [(4,4),(4,12),(4,0),(8,0)]:
        for t in (1,4,6):
            Freq=[mapped([a*u+b*v for u,v in zip(negashift(x,0),negashift(x,t))]) for x in law]
            signs=[(-1)**sum(x[:3]) for x in law]
            grouped=Counter()
            for f,c in zip(Freq,signs):
                grouped[f]+=c
            exact=sum(z*z for z in grouped.values())
            upper=sum(z*z for z in Counter(Freq).values())
            assert exact<=upper
            from_grid=0
            for p in product(range(4),repeat=n):
                y=[0]*n
                y[0],y[4]=p[:2]
                for i in range(1,4):
                    u,v=p[2*i:2*i+2]
                    y[i],y[8-i]=u+v,v-u
                mult=[(a*u+b*v)%16 for u,v in zip(negashift(y,0),negashift(y,t))]
                phase=sum(c*(1j)**(sum(x[i]*mult[i] for i in range(n))//4%4) for x,c in zip(law,signs))
                from_grid+=int(phase.real)**2+int(phase.imag)**2
            assert from_grid==4**n*exact
    print("12 exact grid and collision comparisons with signed offsets, 65536 inputs each")


def digits():
    f=[((t+8)%16-8)**2-22+t%2 for t in range(16)]
    coeff=[sum(f[t]*exp(-2j*pi*t*k/16) for t in range(16))/16 for k in range(16)]
    for k,c in enumerate(coeff):
        assert abs(c-(0 if k in (0,8) else (-1)**k/(2*sin(pi*k/16)**2)))<1e-12
    assert abs(sum(map(abs,coeff))-42)<1e-11
    assert abs(abs(coeff[4])+abs(coeff[12])-2)<1e-12
    assert [sum(x*x for x in f[i::2])//8 for i in (0,1)]==[420,336]
    for x in range(8):
        s=(x==0)-(x==4)
        assert sum(w*((k*x+4)%8-4)**2 for k,w in enumerate([0,4,2,4,1]))==64*(1-s)
    upper=18*F(101,100)+(18-F(900000000*11,256*30595*64))/5
    bound=256*(245*F(128**2,127)*F(64,11)*upper-16*765*18)
    assert bound<784000000
    print("spectrum and activity checks, upper bound at 18 active blocks",bound)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    digits()
    count_controls()
    mask_controls()
    grid()

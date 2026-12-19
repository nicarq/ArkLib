from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd
from profile import walk
from windows import layouts,whole,images


def geometry():
    windows={}
    for b in range(24,29):
        for local in range(1024):
            x=(1024*b+local-15808)//128
            y=(local+64)//128
            windows.setdefault((b,y),set()).add(x)
    source=Counter()
    for i in range(1024):
        for j in range(11):
            row=(16768+11*i+j)//256
            source[row,i]+=1
    for (b,y),xs in windows.items():
        x,=xs
        S={i for row,i in source if row==x}
        assert S==images(b,y)
        assert {i for i in S if source[x,i]==11}==whole(b,y)
    for J,y in layouts():
        W=[(t,z) for t in range(24,29) for z in J]
        targets=[(t,y) for t in range(24,29)]
        if y==0:
            targets.reverse()
        for i,sel in enumerate(targets):
            past=[key for key in W if key[0] in {t for t,z in targets[:i]}]
            assert not whole(*sel).intersection(set().union(*(images(*key) for key in past)))
    print("verified 45 row windows from all 11264 native slots and the exposure order for 837 sets")


def small_ranks():
    def rank(values):
        pivots={}
        for v in values:
            while v:
                if v in pivots:
                    v=0
                elif v.bit_length() in [t.bit_length() for t in pivots]:
                    v^=next(t for t in pivots if t.bit_length()==v.bit_length())
                else:
                    pivots[v]=1
                    break
        return len(pivots)
    count=0
    for M in product(range(8),repeat=5):
        I=[{0,1,2},{2,3,4}]
        A=[{0,1},{3,4}]
        def r(S,tail=False):
            return rank((M[i]>>1 if tail else M[i]) for i in S)
        U=I[0]|I[1]
        d=sum(len(a)-r(s)+r(s-a) for s,a in zip(I,A))
        t=sum(r(s)-r(s,True) for s in I)
        assert d<=5-r(U) and t+d<=1+1+5-r(U)
        count+=1
    print("overlapping rank bounds checked on",count,"binary matrices")


def kernel():
    count=0
    for m in (2,4,8):
        for d,a,b in product(range(1,4),range(m),range(m)):
            if gcd(gcd(a,b),m)!=1:
                continue
            n=0
            for v in product(range(m),repeat=4):
                z=[(a*v[i]+b*v[i-d]*(-1 if i<d else 1))%m for i in range(4)]
                n+=not any(z)
            assert n==(2**gcd(4,d) if a%2 and b%2 else 1)
            count+=1
    print("negacyclic kernel check on",count,"small maps")


def grid():
    masks=[]
    for S in sorted(combinations(range(4),2),key=lambda z:z[::-1])[:4]:
        for signs in product((-1,1),repeat=2):
            x=[0]*4
            for i,a in zip(S,signs):
                x[i]=a
            masks.append(x)
    for d in (1,2,3):
        for sign in (-1,1):
            raw=Counter()
            for x in masks:
                z=[x[i]+sign*(-1 if i<d else 1)*x[i-d] for i in range(4)]
                freq=(z[0],z[1]-z[3],z[2],z[1]+z[3])
                raw[tuple(i%4 for i in freq)]+=1
            two=Counter()
            for a,b in product(raw,repeat=2):
                two[tuple((i+j)%4 for i,j in zip(a,b))]+=raw[a]*raw[b]
            ordered=sum(u*u for u in two.values())
            mass=0
            for v in product(range(4),repeat=4):
                y=[v[0],v[1]+v[3],v[2],v[3]-v[1]]
                coeff=[y[i]+sign*(-1 if i+d>=4 else 1)*y[(i+d)%4] for i in range(4)]
                z=sum(1j**(sum(a*b for a,b in zip(coeff,x))%4) for x in masks)
                assert z.imag==0
                mass+=int(z.real)**4
            assert mass==256*ordered
            p=F(1,2)
            accepted=4*p**2*(1-p)**2
            event=F(ordered,len(masks)**4)*accepted**4
            law=[F(1)]+[F(0)]*3
            for _ in range(4):
                law=[(law[i]*2+law[i-1]+law[(i+1)%4])/4 for i in range(4)]
            total=F(0)
            for v in product(range(4),repeat=4):
                z=[(v[i]+sign*v[i-d]*(-1 if i<d else 1))%4 for i in range(4)]
                if z[0]==z[2]==0 and z[1]==z[3] and z[1]%2==0:
                    total+=law[v[0]]*law[v[1]]*law[v[2]]*law[v[3]]
            assert event<=total<=2**(1+gcd(4,d))*walk(4,4,p)**4
    print("six exact fourth moments matched mask counts on all 256 grids each")


def sparse_energy():
    for z in range(-930*16,930*16+1):
        v=abs(z)
        q=(v+8)//16
        r=(q+8)//16
        x=(z+8)%16-8
        y=((z-x)//16+8)%16-8
        h=(z-x-16*y)//256
        assert abs(x)<=min(8,v) and abs(y)<=min(8,q) and abs(h)<=r
    for j in range(512):
        assert sum(i%512==j for i in range(3312,5712))<=5
        assert sum(i%512==j for i in range(5712,5904))==int(80<=j<272)
        assert all(3*(171*(j-d)%512)%512==(j-d)%512 for d in range(3))
    assert 448*4**2+224*8**2+224+5*4816==45808<46000
    print("all 29761 raw scalars, all 512 columns and the sparse energy ceiling 45808 verified")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    geometry()
    small_ranks()
    kernel()
    grid()
    sparse_energy()

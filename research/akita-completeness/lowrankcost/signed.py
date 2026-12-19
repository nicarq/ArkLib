from collections import Counter
from itertools import product
from math import comb, gcd


def multiply(p,q):
    out=Counter()
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            if max(i+k,j+l)<=31:
                out[i+k,j+l]+=a*b
    return out


def local(indices,lag,sign):
    n=len(indices)
    partner={i+16*j:i+16*(8-j) for i in range(16) for j in (1,2,3,5,6,7)}
    active=set(indices)
    assert all(partner.get(i,i) in active and (i-lag)%128 in active for i in active)
    poly=Counter()
    for v in product((-1,0,1),repeat=2*n):
        delta={i:v[k]-v[n+k] for k,i in enumerate(indices)}
        y={i:(delta[i]+sign*(-1 if i<lag else 1)*delta[(i-lag)%128])%4 for i in indices}
        if all((y[i]==0 if i not in partner else y[i]%2==0 and y[i]==y[partner[i]]) for i in indices):
            poly[sum(map(abs,v[:n])),sum(map(abs,v[n:]))]+=1
    return poly


def exceptions():
    for lag,exponent in ((32,116),(64,106),(96,116)):
        for sign in (-1,1):
            groups=[(0,64),(32,96),(16,48,80,112)] if lag==64 else [(0,32,64,96),(16,48,80,112)]
            assert sorted(k+i for g in groups for k in g for i in range(16))==list(range(128))
            p=Counter({(0,0):1})
            for g in groups:
                q=local(g,lag,sign)
                for _ in range(16):
                    p=multiply(p,q)
            count=p[31,31]
            print("top pair at lag",lag,"sign",sign,"count",count,"below 2^-"+str(exponent))
            assert count*2**exponent<2**258


def support_counts():
    p=Counter({(0,0):1})
    for _ in range(32):
        p=multiply(p,{(0,0):1,(1,1):2})
    for _ in range(48):
        p=multiply(p,{(0,0):1,(1,1):4,(2,2):8})
    assert p[31,31]*2**124<2**258
    print("singleton order four",p[31,31],"below 2^-124")
    for d in (1,2,4,8,16,32,64):
        r=128//d
        choices=sum(comb(d,i)*comb(128-r*i,31-r*i) for i in range(31//r+1))
        assert choices*2**(31+123)<2**258
    print("double odd, order eight or higher, all seven cycle lengths below 2^-123")
    from price import cycle_collision
    for lag in range(1,128):
        if lag in (32,64,96):
            continue
        assert gcd(128,lag)<=16
        count=cycle_collision(128,31,lag)
        assert count*2**95<2**196
        paired={i+16*j:i+16*(8-j) for i in range(16) for j in (1,2,3,5,6,7)}
        def vertex(i):
            return min(i,paired.get(i,i))
        edges=[(vertex(i),vertex((i+lag)%128)) for i in range(128)]
        assert all(u!=v for u,v in edges)
        assert max(Counter(i for e in edges for i in e).values())==4
    assert all(v-v//2>=8 for v in range(16,81))
    print("124 other lags, support cost below 2^-95 and at least eight independent sign equations")


def parity_checks():
    for word in product(range(2),repeat=8):
        for k in range(8):
            w=sum(word[i]^word[(i+k)%8] for i in range(8))
            w2=sum(word[i]^word[(i+2*k)%8] for i in range(8))
            assert w2<=2*min(w,8-w)
    for lag in range(128):
        assert (2*lag%128==0)==(lag in (0,64))
    print("parity doubling checked at every shift of all 256 binary words of length eight")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    support_counts()
    exceptions()
    parity_checks()

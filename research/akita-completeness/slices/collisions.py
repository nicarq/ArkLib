from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, gcd, isqrt

Q = 2**32-99
TRANSFER = F(251,250)
DENSITY = F(Q,Q-99*1280)
MASKS = 1<<98
PRECISION = 1<<120
FOURTH = 134000


def sqrt_upper(x):
    a = isqrt(x.numerator*PRECISION**2//x.denominator)
    return F(a+1,PRECISION)


def binary_rank(xs):
    pivots = {}
    for x in xs:
        while x:
            h = x.bit_length()
            if h not in pivots:
                pivots[h]=x
                break
            x^=pivots[h]
    return len(pivots)


def pack_basis():
    for j in range(16):
        yield 1<<j
        yield 1<<(64+j)
        for a in (1,2,3):
            yield (1<<(16*a+j))^(1<<(128-16*a+j))


EXPANSION = tuple(sum((comb(j,i)%2)<<i for i in range(j+1)) for j in range(128))


def transform(x):
    y=0
    while x:
        y^=EXPANSION[(x&-x).bit_length()-1]
        x&=x-1
    return y


@cache
def rank(v):
    return binary_rank(transform(b)&((1<<(128-v))-1) for b in pack_basis())


def valuation(indices):
    y=0
    for i in indices:
        y^=EXPANSION[i]
    return (y&-y).bit_length()-1 if y else 128


def histogram(size):
    if not size:
        return {128:1}
    counts = Counter(valuation((0,)+d) for d in combinations(range(1,128),size-1))
    assert all(128*h%size==0 for h in counts.values())
    result = {i:128*h//size for i,h in counts.items()}
    assert sum(result.values())==comb(128,size)
    return result


def cyclic(x,d):
    y=0
    for j in d:
        y^=((x<<j)|(x>>(128-j)))&((1<<128)-1)
    return y


def check_basis():
    assert rank(0)==80 and rank(128)==0 and rank(96)==16
    for v in range(129):
        d=[i for i in range(128) if comb(v,i)%2] if v<128 else []
        assert valuation(d)==v
        assert binary_rank(cyclic(b,d) for b in pack_basis())==rank(v)
    print("binary packing ranks checked by direct cyclic multiplication",129)


def masses(n,k):
    return [comb(2*j,j)*comb(n-2*j,k-j) for j in range(k+1)]


@cache
def collision(r):
    counts=masses(128,31)
    assert all(a>=b for a,b in zip(counts,counts[1:]))
    pairs=sum(comb(128-r,t)*counts[(t+1)//2] for t in range(63))
    return min(F(1),F(pairs,MASKS**2))


def controls():
    for n in range(4,13):
        for k in range(1,n//2+1):
            masks=[sum(1<<i for i in u) for u in combinations(range(n),k)]
            freq=Counter(x^y for x in masks for y in masks)
            mass=masses(n,k)
            assert all(count==mass[z.bit_count()//2] for z,count in freq.items())
            assert sum(comb(n,2*j)*a for j,a in enumerate(mass))==len(masks)**2
    assert F(2**32,Q)**1280<=DENSITY
    assert 31617+ceil(F(FOURTH,96**2))+ceil(2*sqrt_upper(F(31617*FOURTH))/96)<=33000
    print("ordered differences checked on lengths 4 through 12")


def rows(r,b):
    return tuple((1024*b+r+512*i-15808)//128 for i in (0,1))


def free_words(row):
    return [i for i in range(1024) if i%128 not in range(2,24) and
            32<=16768+11*i-256*row<=245]


def placement():
    seen=set()
    for r in range(512):
        seq = [x for b in range(24,29) for x in rows(r,b)]
        assert min(seq)>=66 and max(seq)<=108 and len(set(x%11 for x in seq))==10
        assert all(b==a+4 for a,b in zip(seq,seq[1:]))
        assert len({(16768-256*x)%11 for x in seq})==10
        for p in (1,2,4,8):
            assert gcd(1024,11*p)==gcd(256,11*p)==p
        good=[b for b in range(24,29) if all(len(free_words(x))>=10 for x in rows(r,b))]
        assert len(good)==4
        chosen=[x for b in good for x in rows(r,b)]
        sizes=[len(free_words(x)) for x in chosen]
        assert sum(x<19 for x in sizes)<=2
        for x in chosen:
            for i in free_words(x):
                assert all(256*x+32<=16768+11*i+k<256*(x+1) for k in range(11))
        seen.add((seq[0],tuple(good)))
    assert len(seen)==5
    print("T1 initial row and full-rank blocks",*sorted(seen))
    for j in range(88,176):
        for d in (176,1056):
            assert 256<=j+d<1408 and d%11==0
            assert (j%11)==(j+d)%11
            for k in range(8):
                i,u=divmod(8*j+k,88)
                l,v=divmod(8*(j+d)+k,88)
                assert u==v and (d!=176 or max(i,l)<59)
                a,u=divmod(8*j+k,11)
                b,v=divmod(8*(j+d)+k,11)
                assert u==v and (b-a)%128==0 and (d!=1056 or (b-a)%384==0)
    assert {j//11 for j in range(32,256)}==set(range(2,24))
    assert {r for r in range(66,109) if len(free_words(r))<10}=={71,82,93,104}
    print("paired repairs, whole words and unavailable rows checked")


def interval_controls():
    def digit(x,q):
        return ((x+q//2)%q-q//2+4)//8
    for q in (29,37,61,97,157,257,1021):
        def count(slope,delta):
            return {x for x in range(q) if digit(slope*x+delta,q)!=digit(slope*(x+1)+delta,q)
                    or (slope*x+delta+q//2)%q+slope not in range(q)}
        edges = [count(a,0) for a in (-1,1,2)]
        for a,cuts in zip((1,1,2),edges):
            assert len(cuts)<=(a*q+7)//8+2*a
        for delta in (0,1,2,q//2,q-1):
            assert len(edges[1]|count(1,delta))<=2*((q+7)//8+2)
    print("common low-digit variation checked on seven odd moduli")


def character_controls():
    for n in (5,6,7,8):
        draws = [sum(1<<i for i in u) for u in combinations(range(n),3)]
        draws.sort()
        draws=draws[:1<<(len(draws).bit_length()-1)]
        for taps in ((0,),(0,1),(0,2,3),(0,1,2,3)):
            def label(y):
                x=0
                for j in taps:
                    x^=((y<<j)|(y>>(n-j)))&((1<<n)-1)
                return x
            histogram=Counter(map(label,draws))
            count=sum(v*v for v in histogram.values())
            sums=[sum((-1)**((x&label(y)).bit_count()) for y in draws) for x in range(1<<n)]
            assert sum(a*a for a in sums)==count*(1<<n)
            assert sum(a**4 for a in sums) > count**2*(1<<n)
    print("small-mask orthogonality checks and negative controls for reused inputs")


def departures():
    rank_drop = max(F(2*2**11*8**(5*p*2048), Q**(2048*((p+1)//2))) for p in (1,2,4,8))
    assert rank_drop<F(1,2**4083)
    assert F(2*11*8**(10*256),Q**256)<F(1,2**506)
    many = 5*(F(1,Q**(19*2048-8*2048-6646))+F(1,Q**(10*2048-2*2048-6646)))
    assert many<F(1,2**4083)
    cuts = sum((a*Q+7)//8+2*a for a in (1,1,2))
    repeated=5*2*10*F(cuts,Q)**256
    assert repeated<F(1,2**249)
    print("pre-transfer rank exceptions periodic <2^-4083, dense <2^-4083, bands <2^-249")


def tensor_counts():
    hist=[histogram(i) for i in range(5)]
    weighted=Counter()
    for d,coefficient in ((2,2496),(4,24)):
        by_rank=Counter()
        for k in range(d+1):
            for i,a in hist[k].items():
                for j,b in hist[d-k].items():
                    by_rank[max(rank(i),rank(j))]+=a*b
        assert sum(by_rank.values())==comb(256,d)
        assert by_rank[16]==(64 if d==4 else 0)
        print("subset size, lower rank and count",d,sorted(by_rank.items()))
        for r,n in by_rank.items():
            weighted[r]+=coefficient*n
    return weighted


def probabilities():
    weighted=tensor_counts()
    reserve=FOURTH-3*832**2//16-weighted.pop(16)
    assert reserve==2672 and min(weighted)==32
    for s,exponent in ((2,5),(3,11),(4,17),(5,23)):
        norm=sum(n*sqrt_upper(collision(r)**s) for r,n in weighted.items())
        risk=TRANSFER*(F(1,2**249)+512*DENSITY*(norm/reserve)**2)
        print("blocks, rounded norm x 10^15, rounded risk x 10^26",s,ceil(norm*10**15),ceil(risk*10**26))
        assert risk<F(1,10**exponent)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_basis()
    controls()
    placement()
    character_controls()
    interval_controls()
    departures()
    probabilities()

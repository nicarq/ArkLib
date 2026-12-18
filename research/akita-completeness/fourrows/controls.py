from collections import Counter
from itertools import combinations, product
from math import comb, factorial, gcd
from moments import ALL, BAD, C, F, FEES, GRID, TOP, exp_upper, layers, tangent


def physical():
    singles = set()
    pairs = {}
    for i in range(16):
        singles.update((i,i+64))
        for a in (1,2,3):
            s,t = i+16*a,i+64+16*(4-a)
            assert s not in pairs and t not in pairs
            pairs[s],pairs[t] = t,s
    assert set(pairs).isdisjoint(singles) and len(pairs)+len(singles)==128
    count = Counter((s-t)%128 for s,t in pairs.items())
    assert count=={32:32,64:32,96:32}
    weights = [1 if i%4==0 else 2 for i in range(128)]
    assert sum(weights)==224 and sum(w*w for w in weights)==416
    assert BAD-C==2*4*sum(weights[i]*weights[(i+t)%128] for t in count for i in range(128))
    assert TOP-C==2*4*sum(weights)**2
    assert ALL-C==448**2*(42**2+2*27*42)
    for out in range(128):
        for lag in range(1,128):
            occurrences = sum(pairs.get((out-k)%128)==(out+lag-k)%128 for k in range(128))
            assert occurrences==count[lag]
    law=Counter(((x+y)%8,(y-x)%8) for x,y in product(range(-8,8),repeat=2))
    assert law==Counter({(i,j):8 for i,j in product(range(8),repeat=2) if i%2==j%2})
    for p in (0,1):
        f = [x*x-22+p for x in range(-8+p,8,2)]
        assert sum(f)==0 and sum(x*x for x in f)==8*(378+42*(-1)**p)
    print("rotation pairs checked",128*127,"partner counts",sorted(count.items()),"residue pairs",len(law))


def digit_cells():
    positions = set()
    for b,r in product([*range(16,23),*range(24,29)],range(1024)):
        t=1024*b+r-15808
        row,u=divmod(t,128)
        assert row==8*b-124+(r+64)//128
        assert (4<=row<=60 if b<23 else 68<=row<=108)
        first_digit = u//2%8
        words = 2048*row+256*(u//16)+128*(u%2)
        assert 2048*row<=words<=2048*(row+1)-128
        assert (words,first_digit) not in positions
        positions.add((words,first_digit))
    assert len(positions)==12*1024
    assert gcd(512,171)==1
    shapes=set()
    for j,l in product(range(512),repeat=2):
        if j==l:
            continue
        a,b=171*j%512,171*l%512
        c,d=(a-171)%512,(b-171)%512
        assert a!=b and a!=c and b!=d and c!=d
        assert a!=d or b!=c
        shapes.add(tuple((i+64)//128 for i in (a,b,c,d)))
    windows = [set(),set(),set()]
    for a,b,c,d in shapes:
        for i,j,k,l in product((0,4),repeat=4):
            for m,rows in enumerate(((a+i,a+j,b+k,b+l),(a+i,a+j,b+k,d+l),(a+i,c+j,b+k,d+l))):
                windows[m].add(tuple(sorted(set(rows))))
    assert [len(w) for w in windows]==[88,191,233]
    print("distinct early and late cells",len(positions),"column pairs",512*511,
          "row subsets",*(len(w) for w in windows))


def cosines():
    def atan(a,n):
        return sum(F((-1)**i,(2*i+1)*a**(2*i+1)) for i in range(n))
    lower = 16*atan(5,14)-4*atan(239,5)
    assert F(3141592653589793,10**15)<lower<4
    for d,fee in enumerate(FEES):
        x = lower*d/128
        upper=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(13))
        assert 0<=F(fee,100000)<=1-upper
    print("cosine prices verified",len(FEES))


def check_exponential():
    def reference(x):
        z=abs(x)/256
        s=sum(z**k/factorial(k) for k in range(20))
        if x<0:
            return 1/s**256
        return (s+z**20/factorial(20)/(1-z/21))**256
    for x in (-100,-30,-12,F(-3,7),0,F(1,101),4,17,100):
        assert reference(x if isinstance(x,F) else F(x))<=F(exp_upper(x),GRID)
    assert all(tangent(g)>0 for g in (3,4,5,6,8,10))
    print("directed exponential controls",9,"colex layers",len(list(layers())))


def parity_control():
    supports=list(combinations(range(6),3))[:16]
    for i,j in product(range(6),repeat=2):
        moments=0
        for a,b,c,d in product((0,1),repeat=4):
            row=(a,b,c,d,c,d)
            u = sum((-1)**sum(row[(i-s)%6] for s in S) for S in supports)
            v = sum((-1)**sum(row[(j-s)%6] for s in S) for S in supports)
            moments+=u*v
        if i==j:
            assert 0<moments<=16*len(supports)*4
    print("shared-support parity control",36,"ordered pairs on 16 assignments")


def colex_control():
    supports=sorted(combinations(range(6),3),key=lambda s: tuple(reversed(s)))[:16]
    for bits in product((0,1),repeat=6):
        signed=sum((-1)**sum(bits[i] for i in s) for s in supports)
        check=0
        for n,k,forced in [(5,3,0),(4,2,bits[5])]:
            x=sum(bits[:n])
            check+=sum((-1)**(i+forced)*comb(x,i)*comb(n-x,k-i) for i in range(k+1))
        assert check==signed
    print("signed colex layer controls",64)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    physical()
    digit_cells()
    cosines()
    check_exponential()
    parity_control()
    colex_control()

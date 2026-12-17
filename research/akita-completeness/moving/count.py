from collections import Counter,defaultdict
from fractions import Fraction
from math import comb,log2
from itertools import combinations
from functools import lru_cache
from json import dumps

sizes=(10,10,9,9,9,9)
def addresses(a,b):
    def inrow(reads):
        return sum(1<<(h-64*a) for h in set(reads) if 64*a<=h<64*a+64)
    return (inrow(11*(b%128)+i for i in range(11)),inrow((11*b+i)//8 for i in range(11)))

def outer(a,k,verify=False):
    rows=[addresses(a,b) for b in range(1024)]
    mixed=Counter(b|d for b,d in rows if b)
    only=[d for b,d in rows if not b and d]
    outside=rows.count((0,0))
    assert outside+len(only)+sum(mixed.values())==1024
    for i,d in enumerate(only):
        assert all(d&z==0 for z in only[:max(0,i-1)])
    dp={(0,0):1}
    for mask,n in mixed.items():
        more=defaultdict(int,dp)
        for (j,h),v in dp.items():
            for t in range(1,min(n,k-j)+1):
                more[j+t,h|mask]+=v*comb(n,t)
        dp=more
    rem=Counter()
    for (j,h),weight in dp.items():
        prev=0
        ways={(0,0,False):1}
        for d in only:
            more=defaultdict(int)
            gain=[(d&~h).bit_count(),(d&~h&~prev).bit_count()]
            for (n,u,last),v in ways.items():
                more[n,u,False]+=v
                if n<k-j:more[n+1,u+gain[last],True]+=v
            prev=d
            ways=more
        for (n,u,_),v in ways.items():
            rem[64-h.bit_count()-u]+=weight*v*comb(outside,k-j-n)
    assert sum(rem.values())==comb(1024,k)
    if verify:
        masks=[]
        window=set(range(64*a,64*a+64))
        for b in range(1024):
            b0=set(range(88*(b%128),88*(b%128+1)))
            d0=set(range(11*b,11*b+11))
            slots=window&{x//8 for x in b0|d0}
            masks.append(sum(1<<(h%64) for h in slots))
        assert k==2
        assert rem==Counter(64-(i|j).bit_count() for i,j in combinations(masks,2))
    return rem

def hit(count,n,universe=2560):
    new=Counter()
    for r,m in count.items():
        for j in range(min(r,n)+1):
            new[r-j]+=m*comb(r,j)*comb(universe-r,n-j)
    assert sum(new.values())==sum(count.values())*comb(universe,n)
    return new

def row(a):
    outer(a,2,True)
    ways=outer(a,6)
    for n in sizes:ways=hit(ways,n)
    return ways

def test():
    u=range(9)
    cnt=Counter([5])
    cnt=hit(hit(cnt,3,9),2,9)
    assert cnt==Counter(len(set(range(5))-set(s)-set(t)) for s in combinations(u,3) for t in combinations(u,2))
    assert max(len({(11*b+j)//8 for j in range(11)}) for b in range(1024))==3
    assert 5*64-(56+6*11+6*3)==180

if __name__=='__main__':
    test()
    distributions=[row(a) for a in range(5,10)]
    assert len(set(sum(t.values()) for t in distributions))==1
    total=sum(distributions[0].values())
    for floor in (1,2,4,8,12,16,24,32,40):
        num=[sum(c for k,c in t.items() if k<floor) for t in distributions]
        f=Fraction(sum(num),total)
        bits=max(0,int(-log2(float(f))))
        assert f<=Fraction(1,1<<bits)
        print(dumps(dict(min_free=floor,per_row_numerators=num,denominator=total,
                         union_upper_bits=bits,approximate_union_upper=float(f))))

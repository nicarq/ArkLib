"""Support, pivot and common endpoint certificates for two early response blocks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import comb
from fractions import Fraction as F
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'placement'))
from layout import BIG_T0,slots,plane

PAIRS=(4,6,8)
BLOCKS=(1,2,3,4)
ALL=sorted(sum(slots().values(),[]))
ACTIVE=sorted({v%128 for v in ALL if v%128<59})
@lru_cache(None)
def support(b):
    return {6*r%64:r for r in range(4,60) if 6*r//64==b}
def rank_slots(a,b,drop):
    return [j for j in support(b) if 64*a+j not in BIG_T0 and (64*a+j)//11 not in drop]
def passes(pair,drop):
    return all(len(rank_slots(a,b,drop))>=(7 if b==2 else 8)
               for a in (pair,pair+1) for b in [1,2,3])
def sources():
    assert len(ALL)==306 and len(ACTIVE)==34 and all(sum(v%128==r for v in ALL)==3 for r in ACTIVE)
    assert len([v for v in ALL if v%128>=59])==204
    assert 2**129<=comb(128,31)*2**31<2**130
    assert 2*31<7*17 and 2*31<8*17
    assert [len(support(b)) for b in range(6)]==[7,11,10,11,11,6]
    assert set(support(1))==set(support(4))
    out=[]
    for b in BLOCKS:
        v=support(b)
        names=[]
        for z in range(5):
            if z!=b and set(v)&{j+k for j in support(z) for k in (0,1)}:names.append(z)
        assert names=={1:[4],2:[],3:[0],4:[1]}[b]
        assert all(6*r-64*b==j and j%2==0 and j+1<64 for j,r in v.items())
        assert 48*120//1024>=5
        out.append(dict(block=b,rows=sorted(v.values()),low_slots=list(v),other_early=names,pivots=5+len(names)))
    for a in range(4,10):
        for b in BLOCKS:
            assert all(256<=a*64+j<640 for j in support(b))
    return out
def faces():
    out=[]
    for a in PAIRS:
        rows={}
        for b in BLOCKS:
            i=10*b+a
            r,x=plane(i,0)
            assert r==(6 if b<=2 else 7) and x%16==0
            assert [plane(i+d//8,d%8) for d in range(16)]==[(r,x+d) for d in range(16)]
            rows.setdefault(r,[]).append(x//16)
        rows[8]=[31]
        rows[10]=[0,1]
        for r in [6,7]:
            x,y=rows[r]
            assert x!=y and (x^y)!=31
        counts=[]
        for j,c in product(range(9),range(2)):
            keep=[]
            for r,h in rows.items():
                dim=4-int(j<4)
                active=h if j<4 else [v for v in h if (v>>(j-4))%2==c]
                if not active:continue
                dim+=int(len(active)==2)
                if dim>=4:keep.append(r)
            assert len(keep)>=2
            counts.append(len(keep))
        out.append(dict(first=a,faces=rows,surviving=counts))
    return out

def local_failures(pair,overlap):
    region={j//11 for j in range(64*pair,64*(pair+2))}
    options=sorted(region.intersection(ACTIVE)-{46})
    subsets=Counter()
    example=None
    for k in range(len(options)+1):
        for v in combinations(options,k):
            if not passes(pair,set(v)|overlap):
                subsets[k]+=1
                if example is None:example=list(v)
    return subsets,example
def coverage():
    failed=Counter()
    examples=[]
    for shared in (set(),{46}):
        hist=Counter({len(shared):1})
        example=list(shared)
        for a in PAIRS:
            bins,sample=local_failures(a,shared)
            example+=sample
            new=Counter()
            for k,n in hist.items():
                for j,m in bins.items():new[k+j]+=n*m
            hist=new
        failed+=hist
        assert not any(passes(a,set(example)) for a in PAIRS)
        examples.append(sorted(example))
    regions=[{h//11 for h in range(64*a,64*(a+2))}&set(ACTIVE)-{46} for a in PAIRS]
    assert set.union(*regions)==set(ACTIVE)-{46} and sum(map(len,regions))==33
    def weight(k):
        return sum((-1)**(k-i)*comb(k,i)*(204+3*i)**56 for i in range(k+1))
    total=306**56
    assert sum(comb(34,k)*weight(k) for k in range(35))==total
    skip=sum(weight(k)*v for k,v in failed.items())
    best=min(examples,key=len)
    assert len(best)==min(failed)
    example=[min(b for b in ALL if b%128==x) for x in best]
    return dict(least_failing_residues=min(failed),example=example,failing_sets=dict(sorted(failed.items())),
        ordered_choices=total,passing_choices=total-skip,passing_per_million=(total-skip)*10**6//total,
        all_high_choices=204**56)

def offsets():
    high = [set(v%128 for v in ALL if v//128==k and v%128>=59) for k in range(2,8)]
    assert all(len(x)==34 for x in high)
    assert all(s==high[j%2] for j,s in enumerate(high)) and high[0].isdisjoint(high[1])
    assert all(11*t>=640 and 11*(t+1)<=1408 for s in high for t in s)
    losses={t:len(set(range(11*t,11*t+11))&BIG_T0) for s in high for t in s}
    assert max(losses.values())<=1
    for parity,pair in enumerate([4,6]):
        other={b%128 for b in ALL if b%128<59 and (b//128)%2!=parity}
        assert passes(pair,other)
    q=2**32-99
    ratio=F(8**16,q**10)
    assert 8*ratio/(1-ratio)<F(1,2**268)
    assert 11*8*256==11*2048 and 8*256==2048
    return dict(even_high=sorted(high[0]),odd_high=sorted(high[1]),worst_missing_taps=8,
                hankel_bad_bits=268,remaining_low=34)
def parity_coverage():
    def deficient(j):
        return sum(comb(j,i)*34**i*(-33)**(j-i)*(306-34*j+i)**56 for i in range(j+1))
    fail=sum((-1)**(i+j)*comb(3,i)*comb(3,j)*deficient(i+j)
             for i in range(1,4) for j in range(1,4))
    total=306**56
    assert 0<fail*10000<7*total
    return dict(ordered_choices=total,passing_choices=total-fail,
                passing_per_million=(total-fail)*10**6//total)

def report():
    return dict(sources=sources(),faces=faces(),coverage=coverage(),offsets=offsets(),parity=parity_coverage())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

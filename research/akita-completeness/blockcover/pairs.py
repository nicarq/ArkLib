from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from windows import budget

N=512


def physical(j,bit):
    return 171*(j%N)%N+512*bit


def row(cell):
    return (cell+64)//128


def signature(j):
    return row(physical(j,0)),row(physical(j-1,0))


def shapes(j):
    low=[physical(j,i) for i in range(2)]
    lead=[physical(j-1,i) for i in range(2)]
    return [({a},set()) for a in low]+[(set(low),set())]+[({a},{b}) for a,b in product(low,lead)]


def masks(forms,loc):
    result=set()
    for (a,b),(c,d) in product(*forms):
        allrows=tuple(sorted({loc(x) for x in a|b|c|d}))
        marked=tuple(sorted({loc(x) for x in (a|c)-(b|d)}))
        assert 1<=len(allrows)<=4 and marked
        result.add((allrows,marked))
    return frozenset(result)


def symbolic(sig,j):
    low,lead=sig
    return [({(j,i,low+4*i)},set()) for i in range(2)]+[
        ({(j,0,low),(j,1,low+4)},set())]+[
        ({(j,i,low+4*i)},{(j-1,k,lead+4*k)}) for i,k in product(range(2),repeat=2)]


def classify():
    sizes=Counter()
    reps={}
    for j in range(N):
        for h in range(2):
            for d in range(2):
                r=physical(j-d,h)
                assert row(r)==signature(j)[d]+4*h
                for b in (*range(16,23),*range(24,29)):
                    assert (1024*b+r-15808)//128==8*b-124+row(r)
    for j,l in combinations(range(N),2):
        if (l-j)%N in [1,N-1]:
            if j==0 and l==N-1:
                j,l=l,j
            key=signature(j),signature(l),True
        else:
            if signature(j)>signature(l):
                j,l=l,j
            key=signature(j),signature(l),False
        sizes[key]+=1
        reps[key]=(j,l)
    assert sum(sizes.values())==N*(N-1)//2
    assert sum(v for k,v in sizes.items() if k[-1])==512
    records=Counter()
    for (s,t,adj),count in sizes.items():
        patterns=masks((symbolic(s,0),symbolic(t,1 if adj else 2)),lambda x:x[-1])
        j,l=reps[s,t,adj]
        assert patterns==masks((shapes(j),shapes(l)),row)
        records[patterns]+=count
    required={(J,y) for patterns in records for J,A in patterns for y in A}
    covered={(J,y) for J,y in required if budget(J,y)[0]>=153}
    assert required==covered
    hard={k:min(max(budget(J,y)[0] for y in A) for patterns in records
                for J,A in patterns if len(J)==k) for k in range(1,5)}
    print("column signatures",len(set(map(signature,range(N)))),"pair classes",len(sizes),
          "distinct lists",len(records),"marked tests",len(required))
    print("weakest necessary local deficit by row count",*hard.values())
    print("class frequencies",min(records.values()),max(records.values()),
          "total unordered pairs",sum(records.values()))
    return records


def price():
    u0=336*832
    v0=F(261,10)**2*416
    mixed=u0*v0-201
    variance=F(121,100)-((u0-3)**2+v0**2+2*mixed)/10**12
    cap=F(894,1000)
    assert variance<cap
    print("sum of variances at most",variance)
    alpha=F(1009,1000)
    gap=F(1100,11063)
    top=F(80202795,10**8)
    common=F(4*10**6,71710402)
    assert top**2/gap< F(13,2) and common/gap<F(562,1000)
    for c,p in [(F(13,2),197),(F(562,1000),2280)]:
        charge=cap*c*alpha*p/10**9
        assert charge<F(11599,10**10)
        print("early event ppb",p,"charge parts per trillion",ceil(charge*10**12))
    fee=cap*top**2*2/N**2
    print("one unordered pair prior to division by gap, parts per trillion",ceil(fee*10**12))
    for pairs,rest in [(1,201),(8,170),(24,100),(46,4)]:
        assert fee*pairs+F(rest,10**6)<F(206,10**6)
        print("unresolved pairs",pairs,"remaining leading allowance ppm",rest)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    classify()
    price()

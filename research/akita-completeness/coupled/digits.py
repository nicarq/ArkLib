from collections import Counter
from fractions import Fraction as F
from math import gcd
from itertools import product

D=tuple(range(-4,4))


def bal(x):
    return (x+4)%8-4


def planes(x,n):
    out=[]
    for _ in range(n):
        z=bal(x)
        out.append(z)
        x=(x-z)//8
    return out


def adaptive(pairs,active,level):
    if level==len(active):
        return len(pairs)
    branches={}
    for x,y in pairs:
        branches.setdefault(x[level],[]).append((x,y))
    groups=Counter()
    for d,values in branches.items():
        key=values[0][1][level]
        assert all(y[level]==key for _,y in values)
        groups[key]+=adaptive(values,active,level+1)
    return max(groups.values()) if active[level] else sum(groups.values())


def check_offset(sign,n):
    size=8**n
    raw=[planes(i,n) for i in range(size)]
    for test in product((0,1),repeat=n):
        best=0
        for h in range(size):
            pairs=[]
            for i,x in enumerate(raw):
                y=raw[(sign*i+h)%size]
                pairs.append((x,tuple(b-sign*a for a,b in zip(x,y,strict=True))))
            best+=adaptive(pairs,test,0)
        assert F(best,size**2)<=F(13,16)**sum(test)
        if all(test):
            print("adaptive grid",sign,"max probability",F(best,size**2))


def report():
    sizes=[]
    for eps in [-1,1]:
        hits=[]
        for h in range(8):
            residual=[bal(eps*x+h)-eps*x for x in D]
            p=max(Counter(residual).values())
            expected=max((h+(eps==-1))%8,8-(h+(eps==-1))%8)
            assert p==expected
            hits.append(p)
        assert (eps==-1 and hits[:2]==[7,6]) or eps==1
        for first in range(8):
            assert sum(max(hits[(h+first)%8],hits[(h+first+1)%8]) for h in range(8))==52
        assert max(hits)==8
        sizes.append(hits)
    print("offset counts",sizes,"two possible carries cost 52/64")
    assert max(sizes[1])==8
    print("a fixed zero shift can hit with certainty")
    q=2**32-99
    m=q//2
    offset=sum(8**i for i in range(10))
    assert 8**10==1+7*offset
    assert all(-1-x in D for x in D)
    assert m-offset-(-m)+1==q-offset
    assert F(q-offset,q)>F(96,100)
    assert F(q-offset,q)**3>F(2**32,q)**6*F(7,8)**25
    for x in [-m,-23456789,0,78654234,m-offset]:
        pair=zip(planes(x,10),planes(-x-offset,10),strict=True)
        assert all(a+b==-1 for a,b in pair)
    print("fixed opposite shift forces ten sums on at least",q-offset,"of",q,"inputs")
    tested=0
    for a in range(-7,8):
        for b in (1,3,5,7):
            m=max(abs(a),b)
            if not a or m<2 or gcd(a,b)>1:
                continue
            counts=Counter(b*y-a*x for x in D for y in D)
            assert max(counts.values())==1+7//m
            for shift in range(8):
                inv=pow(b,-1,8)
                pts=[(x,bal(inv*(a*x+shift))) for x in D]
                assert max(Counter(b*y-a*x for x,y in pts).values())<=1+7//m
                tested+=1
    print("checked",tested,"primitive slopes and offsets")
    for sign in [-1,1]:
        check_offset(sign,2)
    for q in [59,61,67,251]:
        m=q//2
        vals=range(-m,m+1)
        for eps in [-1,1]:
            assert len({(x,y-eps*x) for x,y in product(vals,repeat=2)})==q*q
        for a,b in [(2,1),(-5,3),(7,5)]:
            for h in range(q):
                lifts={b*((pow(b,-1,q)*(a*x+h)+m)%q-m)-a*x for x in vals}
                assert len(lifts)<=abs(a)+b
    print("centered lift tests at four small primes")


if __name__=="__main__":
    report()

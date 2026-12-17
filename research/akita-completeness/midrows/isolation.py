"""Support windows modulo 64 and the count of digit-carry intervals."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import json
@lru_cache(None)
def count(d,n=64,w=31):
    ans=0
    for initial in product(range(3),repeat=3):
        hist=Counter({(initial,sum(initial)):2**initial.count(1)})
        for m in range(3,n+3):
            step=Counter()
            for (key,k),v in hist.items():
                for a in (range(3) if m<n else [initial[m-n]]):
                    block=key+(a,)
                    if sum(block)==1 and block[d]:continue
                    b=k+a*(m<n)
                    if b<=w:step[block[1:],b]+=v*2**int(a==1 and m<n)
            hist=step
        ans+=hist[initial,w]
    return ans
def carry(a,b):
    groups={}
    for x,y in product(range(-8,8),repeat=2):
        groups.setdefault(b(x,y),[]).append(a(x,y))
    return sum(max(len({(v+s)//16 for v in values}) for s in range(16))
               for values in groups.values())
def report():
    q=2**32-99
    assert F(2**32,q)**(4*64*256)<F(1002,1000)
    cases=[count(d) for d in range(4)]
    assert cases[0]==cases[3] and cases[1]==cases[2]
    assert 2**98<=comb(128,31)<2**99
    p=sum(F(v,2**98)**4 for v in cases)
    assert p<2**-30
    a=carry(lambda x,y:x+y,lambda x,y:x-y)
    b=carry(lambda x,y:x-y,lambda x,y:x+y)
    assert a==b==73
    assert max(F(2,16),F(a,256),F(b,256))**4<F(1,128)
    assert F(3**2,256)<F(1,4)**2
    assert {2*((1024*i+j-15808)//128) for i in range(18,22) for j in range(1024)}==set(range(40,105,2))
    return dict(failing_supports=cases,support_failure_bits=30,carry_counts=[a,b],collision_bits=7)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

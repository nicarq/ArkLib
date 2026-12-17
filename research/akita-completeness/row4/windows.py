"""Count supports missing any specified subset of isolated offsets."""
from functools import lru_cache
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
import json

@lru_cache(None)
def count(axes,n=64,w=31):
    reflected=tuple(3-i for i in axes[::-1])
    if reflected<axes:return count(reflected,n,w)
    forbidden={tuple(int(i==d) for i in range(4)) for d in axes}
    transitions={a:[b for b in range(3) if a+(b,) not in forbidden]
                 for a in product(range(3),repeat=3)}
    total=0
    for start in transitions:
        hist=Counter({(start,sum(start)):2**start.count(1)})
        for m in range(3,n+3):
            dst=Counter()
            for (key,k),v in hist.items():
                for b in transitions[key]:
                    if m>=n and start[m-n]!=b:continue
                    a=k+b*(m<n)
                    if a<=w:dst[key[1:]+(b,),a]+=v<<int(m<n and b==1)
            hist=dst
        total+=hist[start,w]
    return total

def report():
    upper=[0,37,53,99]
    out=[]
    for missing in range(1,4):
        raw=[count(s) for s in combinations(range(4),missing)]
        p=2*sum(F(v,2**98)**5 for v in raw)
        assert 0<p<F(1,2**upper[missing])
        out.append(dict(missing=missing,counts=raw,bits=upper[missing]))
    assert all(F(73,256)**n<F(1,2**a) for n,a in [(4,7),(3,5),(2,3)])
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

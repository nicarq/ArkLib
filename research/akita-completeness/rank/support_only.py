from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import comb,ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"selection"))
from law import cylinders

def signs(n,a):
    return {(2*k-n)*a:comb(n,k) for k in range(n+1)}

def mul(x,y):
    z=Counter()
    for i,c in x.items():
        for j,d in y.items():z[i+j]+=c*d
    return z

@lru_cache(None)
def maximal():
    out=Counter()
    for n,k,forced in cylinders(128,31,2**98):
        f=len(forced)
        a=min(48-f,n)
        b=min(32,n-a)
        c=n-a-b
        for i in range(min(a,k)+1):
            for j in range(min(k-i,b)+1):
                z=k-i-j
                if z>c:continue
                num=comb(a,i)*comb(b,j)*comb(c,z)*2**z
                for y,h in mul(signs(i+f,16),signs(j,8)).items():out[y]+=num*h
    assert sum(out.values())==2**129
    return out

def risk(x,T):
    return min((F(sum(max(y-h,0)*c for y,c in x.items()),(T-h)*sum(x.values())),h)
         for h in range(0,T,8))

def report():
    assert sum(v for v in [48,32,48])==128
    x={0:1}
    out=[]
    for r in range(1,13):
        x=mul(x,maximal())
        assert sum(x.values())==2**(129*r)
        assert all(x[v]==x[-v] for v in x)
        a,h=risk(x,496)
        b,g=risk(x,529)
        u=(a+b)*128
        ppb=ceil(u*10**9)
        m=max(0,(24200000-49152-r*9*344960)//114688)
        l=min(m,(960637*1000)//ppb)
        out.append(dict(rows=r,positive_hinge=h,negative_hinge=g,position_ppb=ppb,
                  L3_positions=min(512,960637000//ppb),L4_positions=m,both=l,
                  energy_at_joint_limit=49152+r*9*344960+l*114688 if l else None))
        if r==4:
            assert u*102<F(598,1000)
            assert F(598,1000)**4096<F(1,2**3000)
            assert ppb*102<598000000
    assert [d['both'] for d in out[:7]]==[183,156,129,102,22,6,2]
    assert F(971,1000)**4096+F(1,2**237)<F(1,2**173)
    return out

if __name__=='__main__':
    import json
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))

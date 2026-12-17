from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import ceil, comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
Q = 2**32 - 99
SCALE = 512 * 10**9
ORDER = 32

def regenerate_prices():
    sys.path.insert(0,str(HERE.parent/"joint"))
    import admission
    rows = []
    for energy in range(0,176001,250):
        v = ceil(admission.raw(energy)*10**9)
        rows.append((energy,min(v,SCALE)))
        if v>=SCALE:
            break
    assert rows[-1][1]==SCALE
    prior = {int(e):int(v) for e,v in (s.split() for s in
              (HERE.parent/"law/rejection.txt").read_text().splitlines())}
    assert all(dict(rows)[e]==v for e,v in prior.items())
    return "".join(f"{e} {v}\n" for e,v in rows)

def read_prices():
    table = [tuple(map(int,s.split())) for s in (HERE/"prices.txt").read_text().splitlines()]
    assert table[0][0]==0 and table[-1][1]==SCALE
    assert all(a<c and 0<=b<=d<=SCALE for (a,b),(c,d) in zip(table,table[1:]))
    return table

@lru_cache(None)
def square_cdf(n):
    assert 0<=n<=6
    if n==0:
        return [1]
    multiplicities,weights = Counter(),Counter()
    for x in range(-8,8):
        for y in range(-8,8):
            z=x*x+2*y*y
            multiplicities[z]+=1
            weights[z]+=n*(32*x*x+192*y*y)
    coeffs = [1]
    terms = [(k,c,weights[k]+k*c) for k,c in multiplicities.items() if k>0]
    for j in range(1,14336*n+1):
        value=sum((w-j*c)*coeffs[j-k] for k,c,w in terms if k<=j)
        step,rem=divmod(value,j)
        assert step>=0 and rem==0
        coeffs.append(step)
    mass = 1<<(512*n)
    assert sum(coeffs)==mass
    assert sum(i*c for i,c in enumerate(coeffs))==4816*n*mass
    assert sum((i-4816*n)**2*c for i,c in enumerate(coeffs))==104*n*1513*mass
    return list(accumulate(coeffs))

def distribution(table,n,base):
    assert 0<=base<=12*14336
    support = square_cdf(n)
    if not n:
        return [(table[min(bisect_left(table,(base,)),len(table)-1)][1],1)]
    mass = support[-1]
    steps = []
    before = 0
    for cut,rate in table:
        if rate==SCALE:
            after=mass
        elif cut<base:
            continue
        else:
            after=support[min(len(support)-1,cut-base)]
        if after>before:
            steps.append((rate,after-before))
        before=after
        if before==mass:
            break
    assert sum(w for _,w in steps)==mass
    return steps

def advance(values,law):
    order = len(values)-1
    total = sum(w for _,w in law)
    moments = [sum(w*v**k for v,w in law) for k in range(order+1)]
    numerators = [sum(comb(k,j)*values[k-j]*moments[j] for j in range(k+1))
                  for k in range(order+1)]
    return [(v+total-1)//total for v in numerators]

def all_moments(profile,table,order):
    fixed = sum(distribution(table,0,base)[0][0] for n,base in profile if n==0)
    values = [fixed**k for k in range(order+1)]
    for n,base in profile:
        if n:
            values = advance(values,distribution(table,n,base))
    assert values[0]==1
    cells = sum(n for n,_ in profile)
    assert cells%8==0
    words = 16*cells
    density=F(Q,Q-99*words)
    return [density*x for x in values]

def integer_moment(profile,table,k):
    return all_moments(profile,table,k)[k]

def costs(profile,table,order=ORDER):
    assert len(profile)==512
    values=all_moments(profile,table,order)
    return [min(F(1),x/SCALE**k) for k,x in enumerate(values)]

def bits(x):
    assert 0<x<=1
    x=F(x)
    b=x.denominator.bit_length()-x.numerator.bit_length()
    return b-int((1<<b)*x>1)

if __name__=="__main__":
    print(regenerate_prices(),end="")

from functools import lru_cache
from math import comb
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/"exterior"))
from rotation import mix,ceildiv,TOTAL,SCALE

UNIT = 1<<60
GRID = 1024
TERMS = 372

def convex_cover(path):
    tail = []
    for line in path.read_text().splitlines():
        v,x,y = map(int,line.split())
        assert v==len(tail) and 0<=x<=UNIT//2 and 0<=y<=UNIT//2
        tail.append(x+y)
    assert len(tail)==256*TERMS+1 and tail[0]==0
    hull = []
    for i,y in enumerate(tail[::256]):
        while len(hull)>1:
            a,b = hull[-2]
            c,d = hull[-1]
            if (d-b)*(i-c)<(y-d)*(c-a):
                break
            hull.pop()
        hull.append((i,y))
    values = [2**18]
    for (a,b),(c,d) in zip(hull,hull[1:]):
        for i in range(a+1,c+1):
            y = (c-i)*b+(i-a)*d
            values.append(ceildiv(104*y,100*(c-a))+2**18+i*i)
    assert len(values)==TERMS+1 and values[-1]<UNIT
    assert all(0<=y-x<=z-y for x,y,z in zip(values,values[1:],values[2:]))
    for m in range(TERMS):
        for j in range(257):
            assert 256*tail[m*256+j]<=(256-j)*values[m]+j*values[m+1],(m,j)
    return values

def binomial_prices(values):
    @lru_cache(None)
    def coefficients(n):
        return [comb(n,k)*values[k] for k in range(n+1)]
    @lru_cache(None)
    def price(n,g):
        assert 0<=g<=GRID
        if g==0:
            return values[0]
        if g==GRID:
            return values[n]
        h = GRID-g
        p = 1
        total = 0
        for c in coefficients(n):
            total = total*h+c*p
            p *= g
        return ceildiv(total,GRID**n)
    return price

def mask_prices(values):
    law = mix()
    missing = TOTAL-sum(law.values())
    assert 0<=missing<TOTAL
    price = binomial_prices(values)
    out = [0]
    mean = GRID*31//128
    for m in range(1,TERMS+1):
        total = missing*UNIT
        for (low,high),weight in law.items():
            l = max(0,GRID*(31*m-low)//(126*m))
            h = min(GRID,ceildiv(GRID*(31*m+high),126*m))
            assert l<=mean<=h
            if l==h:
                c = price(m,l)
            else:
                c = ceildiv((h-mean)*price(m,l)+(mean-l)*price(m,h),h-l)
            total += weight*c
        out.append(min(SCALE,ceildiv(128*SCALE*total,TOTAL*UNIT)))
    return out

def staircase(values):
    previous = [tuple(map(int,line.split())) for line in (BASE/"exterior/rotation.txt").read_text().splitlines()]
    assert previous[-1][1]==SCALE and all(e==125*i for i,(e,_) in enumerate(previous))
    table = []
    for e in range(0,previous[-1][0]+1,50):
        m,r = divmod(e,256)
        old = previous[ceildiv(e,125)][1]
        if m<TERMS and values[m+1]<SCALE and values[m]<SCALE:
            old = min(old,ceildiv((256-r)*values[m]+r*values[m+1],256))
        table.append([e,old])
    for i in reversed(range(len(table)-1)):
        table[i][1] = min(table[i][1],table[i+1][1])
    assert table[-1][1]==SCALE and table[0][1]==0
    return table

if __name__=="__main__":
    cover = convex_cover(Path("signs.txt"))
    rates = mask_prices(cover)
    for e,v in staircase(rates):
        print(e,v)

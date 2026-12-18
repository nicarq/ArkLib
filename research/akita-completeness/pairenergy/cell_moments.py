from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"rotloss"))
from layout import Q, pair, plans, schedule

TRANSFER = F(251,250)
K = F(171,10**6)
D = F(1465,10**6)
VAR = F(352,7)
SPECTRAL = {1:9735,2:16390,4:29500,5:36030,10:68650,12:81700}
CELL = 224*64
EXCESS = 175


def multiply(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(5)]


def law(m,t):
    return [sum(F(factorial(2*k)*comb(m+2*k-1,2*k-i), factorial(k)*factorial(i))
                *t**i for i in range(2*k+1)) for k in range(5)]


def log_coefficients(m):
    values = [law(m,t) for t in range(9)]
    rows = []
    for a in values:
        c = [0]
        for k in range(1,5):
            c.append(a[k]-sum(F(i,k)*c[i]*a[k-i] for i in range(1,k)))
        rows.append(c)
    for k in range(1,5):
        col = [row[k] for row in rows]
        coeff = [F(0)]*9
        poly = [F(1)]
        while col:
            deg = len(poly)-1
            for i,c in enumerate(poly):
                coeff[i] += col[0]*c
            poly = [(x-deg*y)/(deg+1) for x,y in zip([0]+poly,poly+[0],strict=True)]
            col = [b-a for a,b in zip(col,col[1:])]
        assert all(x>=0 for x in coeff) and not any(coeff[2*k+1:])
        yield coeff


def spectrum(m):
    coeffs = list(log_coefficients(m))
    t = F(56*m,2*VAR)
    p = law(m,t)
    even = [1,0,0,0,0]
    spread = [1,0,0,0,0]
    for i in range(64):
        if i:
            p = multiply(p,law(m,0))
        even = multiply(even,law(m,t/64))
        spread = multiply(spread,law(m,t*F(2*i+1,4096)))
    assert even[4] < spread[4] < p[4]
    density = F(Q,Q-99*128*m)
    bound = TRANSFER*density*24*p[4]*(16*VAR)**8
    assert bound < SPECTRAL[m]**8
    print("cells, log terms, eighth norm ceiling",m,sum(x>0 for row in coeffs for x in row),SPECTRAL[m])
    return bound


def cell_energy():
    sys.path.insert(0,str(ROOT/"reference"))
    from prices import square_cdf
    cdf = square_cdf(1)
    mass = 1<<512
    assert cdf[-1]==mass and len(cdf)==CELL+1
    counts = [cdf[0]]+[b-a for a,b in zip(cdf,cdf[1:])]
    assert sum(i*n for i,n in enumerate(counts))==4816*mass
    value = sum(max(0,i-6000)**8*n for i,n in enumerate(counts))
    bound = TRANSFER*F(Q,Q-99*128)*F(value,mass)
    assert (EXCESS-1)**8 < bound < EXCESS**8
    print("one cell, centered above 6000, eighth norm ceiling",EXCESS)


def tail(i):
    if 432<=i<752 or 768<=i<832:
        return 224
    return 0 if i>=840 else CELL


def layouts():
    assert schedule()==[(8,6),(16,3),(16,3),(32,2)]
    record=(ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert record[:2]==["fp32_dense","final=30:1;precommitted="] and record[5]=="73231"
    assert 171*3%512==1
    mass=Counter()
    for r in range(512):
        slots=[1024*b+r+i for b,i in product(range(30),(0,512))]
        counts=Counter(i//16%3 for i in slots if i<12288)
        assert counts=={0:8,1:8,2:8}
        front=sum(i<15808 for i in slots)
        images={i for i in slots if 15808<=i<29696}
        assert len(images)==27+(r>=448) and front+len(images)==58
        early,late=plans(r)
        kept={1024*b+r+i for b,i in product([*early,*late],(0,512))}
        assert len(kept)==24 and kept<=images
        assert all(0<=(i-15808)//128<=108 for i in images-kept)
        rows=[row for b in early for row in pair(b,r)]
        assert [len(set(t%3 for t in rows[j:j+3])) for j in range(0,14,3)]==[3]*4+[2]
        assert len(late)==5
        mass[tail(r)+tail(r+512)]+=1
    assert mass[2*CELL]==24
    eighth=sum((8*K*x)**8*n for x,n in mass.items())/512
    assert 26**8<eighth<27**8
    grouped=max(2*SPECTRAL[12],4*SPECTRAL[5]+SPECTRAL[4])+4*SPECTRAL[1]
    regular=2*SPECTRAL[10]+SPECTRAL[4]+4*SPECTRAL[1]
    wide=8*SPECTRAL[2]+2*SPECTRAL[4]+4*SPECTRAL[1]
    assert K*regular<=K*grouped<=37 and D*28*EXCESS<=8 and K*wide<=40
    assert 8*K*(327936+2*CELL)+K*wide<=528
    print("nonconstant and all periodic spectrum ceilings",regular,wide)
    print("block 29, pair ceilings and counts",sorted(mass.items()))
    print("image spectrum ceiling",grouped,"scaled",ceil(K*grouped))
    print("scaled image excess and suffix ceilings",ceil(D*28*EXCESS),27)
    print("direct proof bytes",record[5])


def low(z):
    return (z+8)%16-8


def response():
    both=max(F(low(z-d)**16+low(z+d)**16,2*8**16)
             for z,d in product(range(16),range(1,5)))
    assert both==F(8**16+6**16,2*8**16)
    assert F(1,1000)+F(51,100)*(2-F(1,2)*F(22,7)**2/16**2)>=1
    assert F(51,100)>F(7,8)**16
    assert F(5,8)**16<=F(1,1000)
    for z in range(-128,128):
        y=abs(low((z-low(z))//16))
        assert abs(z)>=16*y-8
    assert max(both,F(511,1000))*TRANSFER*64**8<59**8
    assert 9*52 <= (K*126976)**2 and 186<=D*126976
    v=110*31*16
    assert 3*v>0 and TRANSFER*2027025*(3*v)**8 < (9*126976-83776)**8
    front=224*(16*59+8*9)+7*CELL
    extra=8*224*9+28*EXCESS
    assert D*extra<=31
    assert 8*K*front+8*K*2*CELL+37<=525
    print("response square ceilings",59,59,9,"front energy",front)
    print("raw second norm ceiling",ceil(8*K*front+8*K*2*CELL+37),"excess",ceil(D*extra))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for size in SPECTRAL:
        spectrum(size)
    cell_energy()
    layouts()
    response()

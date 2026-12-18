from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
import json
from charges import N, Q, verify
from quadratic import bound, arithmetic, BUDGET

SMALL = F(12,100000)
MIXED = F(2,100000)
SAME = F(1)
LIMIT = F(10,10**6)


def column(data,b,i):
    pos = b*131072
    def diff(t,h):
        index = pos+t%128
        sign = 1 if 0<=t<128 else -1
        return sign*(data[index+128*h]-data[index])
    one,two = 0,0
    for n in range(1,65):
        h = n*137%1024
        for r in (0,16,32,48):
            z = diff(i,h) if r==0 else diff(i-r,h)+diff(i+r,h)
            assert abs(z)<=64
            one = (one<<1) | (z%3==1)
            two = (two<<1) | (z%3==2)
    return one,two


def add(x,y):
    a,b = x
    c,d = y
    u,v = ~(a|b),~(c|d)
    return (a&v)|(c&u)|(b&d),(b&v)|(d&u)|(a&c)


def signatures(columns):
    def line(pair):
        x,y = pair
        return (x,y) if x<=y else (y,x)
    points = set(map(line,columns))
    for x,y in combinations(columns,2):
        points.add(line(add(x,y)))
        points.add(line(add(x,y[::-1])))
    assert (0,0) not in points
    return points


def matches(name):
    data = memoryview(Path(name+".source").read_bytes()).cast("b")
    assert len(data)==30*131072 and min(data)>=-16 and max(data)<=16
    masks = [line.split()[0] for line in Path(name+".basis").read_text().splitlines()]
    assert len(masks)==30 and all(len(m)==128 and set(m)<=set("PCR") for m in masks)
    groups = [signatures([column(data,b,i) for i,p in enumerate(m) if p=="P"])
              for b,m in enumerate(masks)]
    repeat = set()
    for b,d in combinations(range(30),2):
        if not groups[b].isdisjoint(groups[d]):
            assert masks[b]==masks[d]
            assert data[b*131072:(b+1)*131072]==data[d*131072:(d+1)*131072]
            repeat.add((b,d))
    return repeat


def verify_projection():
    assert (2*64)**4<Q
    eps = F(9,Q**4)
    bias = eps*F(224*1200,1000)**4
    assert bias<F(1,10**26)
    assert F(2**32,Q)**256<1+F(6,10**6)
    mu = F(224*99*85,2*Q*1000)+bias
    assert mu<F(1,10**6)
    grid = F(416*1513,4*10**6)
    assert grid<F(158,1000)
    assert grid*F(2**32,Q)**128+bias<F(158,1000)
    assert 3*grid**2*F(2**32,Q)**128+bias<F(75,1000)
    loss = 2*mu+F(416*99*85**2,4*Q*10**6)+bias
    assert loss<F(3,10**6)
    assert F(121,100)<16
    assert F(6,10**6)*17+2*loss+100*bias<SMALL
    assert 2*4*mu<MIXED
    assert F(85,100)**2>F(71,100)
    assert F(11,100)**2>F(158*75,10**6)
    assert SMALL+(1+F(6,10**6))*(4*F(71*158,10**5)+4*F(85*11,10**4)+F(75,1000))<SAME


def correction(name,cells,rows):
    _,room,weights = bound(name,cells,rows)
    repeated = matches(name)
    cross = sum(weights[:240])*sum(weights[240:])*MIXED
    for j,l in combinations(range(240),2):
        duplicate = (j//8,l//8) in repeated and j%8==l%8
        cross += weights[j]*weights[l]*(SAME if duplicate else SMALL)
    delta = 2*cross/N**2
    print(name,"equal pairs",sorted(repeated),"opening ppb",ceil(10**9*delta),
          "remaining ppm",int(10**6*(room-delta)),flush=True)
    assert delta<=LIMIT and room>BUDGET==LIMIT+F(210,10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    arithmetic()
    verify_projection()
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        correction(name,cells,rows)

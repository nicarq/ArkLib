from cmath import exp,pi
from math import comb
from pathlib import Path
import re
from moments import HERE, MEAN, PRICE, CAP, RADIUS, WIDTH, F, cell, envelope, total_norm
from profiles import price

def audit():
    names = set()
    for file in ("MaskBits","DigitMix","MiddleDigit"):
        src = (HERE/(file+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",src)
        names.update(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==17
    for line in Path("AuditMixed.out").read_text().splitlines():
        name,axioms = re.fullmatch(r"'AkitaMixed\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

def product(x,y):
    n = len(x)
    z = [0]*n
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[(i+j)%n] += (1 if i+j<n else -1)*a*b
    return z

def ramification():
    for n in (64,128):
        h = [comb(n,i)//2%2 for i in range(1,n)]
        assert all(comb(n,i)%2==0 for i in range(1,n))
        assert [i+1 for i,v in enumerate(h) if v]==[n//2]
    words = [tuple(x>>i&1 for i in range(8)) for x in range(1,256)]
    for x in words:
        for y in words:
            assert any(v%4 for v in product(x,y))
    aligned = product([1]*128,[2,-2]+[0]*126)
    assert aligned==[4]+[0]*127
    for i in range(8):
        for j in range(i+8,128,8):
            assert all((comb(j,r)-comb(i,r))%2==0 for r in range(8))

def spectrum():
    d = [((x+8)%16-8)**2-(22-x%2) for x in range(16)]
    a = [sum(y*exp(-2j*pi*k*i/16) for i,y in enumerate(d))/16 for k in range(16)]
    assert abs(a[0])+abs(a[8])<1e-10
    assert abs(sum(map(abs,a))*WIDTH-RADIUS)<1e-9
    assert cell(16)[1]==0
    assert cell(16)[2]==266240
    assert total_norm(10,PRICE)==30584910745

def columns():
    for t,(a,b) in enumerate(PRICE):
        for c in (0,25555,34876,36000,49999,100002):
            assert envelope(c,t,0)==price(c)
            for n in (1,2):
                direct = 0
                for y in range(n*CAP+1):
                    d = y-n*MEAN
                    cost = F(-n*a*a,4*b) if 2*b*d < -a*n else a*d+F(b*d*d,n)
                    direct = max(direct,price(c+y)-cost)
                value = envelope(c,t,n)
                assert value-1<direct<=value

if __name__=="__main__":
    audit()
    ramification()
    spectrum()
    columns()
    print("Checked small rings, the tight bit example, harmonic cost, envelope and axioms.")

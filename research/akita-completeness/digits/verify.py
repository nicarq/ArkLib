from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import re

from masks import overlaps,pairs,laplace,MASS,cylinders
from spectrum import digits,prices,uniform_digit,decay,ROOT,UNIT,majorant
from bounds import Q,bits
from moments import segments

HERE = Path(__file__).resolve().parent

def audit():
    src = (HERE/"Digits.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b",src)
    names = set(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==9
    for line in (HERE/"axioms.log").read_text().splitlines():
        name,axioms = re.fullmatch(r"'AkitaDigits\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

def cylinder_overlaps():
    result = Counter()
    blocks = list(cylinders(128,31,2**98))
    for a in blocks:
        for b in blocks:
            (n,k,f),(m,l,g) = sorted((a,b))
            assert n<=m and all(x>=m for x in g)
            fixed = len(set(f).intersection(g))
            live = k+sum(x<m for x in f)
            for j in range(l+1):
                count = comb(n,k)*comb(live,j)*comb(m-live,l-j)
                if count:
                    result[fixed+j] += count
    return result

def exact_counts():
    for n,w in [(6,2),(8,4),(10,3)]:
        masks = sorted(sum(1<<i for i in c) for c in combinations(range(n),w))
        for k in (1,len(masks)//2,len(masks)-1,len(masks)):
            expected = Counter(bin(x&y).count("1") for x in masks[:k] for y in masks[:k])
            assert overlaps(n,w,k)==expected
    assert cylinder_overlaps()==overlaps(128,31,2**98)
    law = pairs(2)
    assert sum(i*p for i,p in enumerate(law))==31*sum(law)
    for z in [F(1,4),F(3,4),F(15,16),F(127,128),F(1)]:
        assert sum(p*z**(2*i) for i,p in enumerate(law))*MASS<=laplace(2,z)*sum(law)
    assert sum(pairs(6))==2**774
    assert 2**98<comb(128,31)<2**99

def packing():
    for z in range(-14880,14881):
        x,y = digits(z)
        assert (z+136)%256==x+8+16*(y+8)
    assert digits(7)==(7,0) and digits(8)==(-8,1)
    assert digits(-8)==(-8,0) and digits(-9)==(7,-1)
    majorant()
    for label in ("middle","both","overlap","major","sumMajor"):
        c,b,v,a,rare = prices(label,4,372)
        assert 0<c<b and v[0]<=a and rare==(label not in ("middle","major"))
    for limit in (4,12):
        for f in range(1,128):
            if f%16==0:
                continue
            for j in range(1,limit+1):
                assert UNIT*decay(f,limit)**(j*j)>=ROOT**(j*j)*uniform_digit(f*j%256)
    weights = [1 if i%4==0 else 2 for i in range(128)]
    physical = [1 if i%64<16 else 2 for i in range(128)]
    assert sum(weights)==sum(physical)==224
    for shift in range(128):
        assert sum(w*physical[(i-shift)%128] for i,w in enumerate(weights))==392
    assert len({pow(Q,j,4096) for j in range(1024)})==1024
    assert pow(Q,1024,4096)==1

def geometry():
    def row(b,j):
        return (1024*b+j-15808)//128
    for b in range(16,22):
        r = 4+8*(b-16)
        assert {row(b,j) for j in range(1024)}==set(range(r,r+9))
    assert Counter(len(g) for _,g in segments())=={64:2,128:7}
    for d in range(5):
        designated = {}
        for r in range(4,53):
            slots = [6*k-256*r for k in range(d,2560,5) if 0<=6*k-256*r<=250]
            assert len(slots)>=8
            designated[r] = slots
        for start in (16,19):
            block = range(start,start+3)
            all_rows = {row(b,j) for b in block for j in range(1024)}
            assert len(all_rows)==25
            for bit in (0,1):
                positions = [j for j in range(1024) if row(start,j)%2==bit]
                assert len(positions)==512
                cells = {1024*b+j for b in block for j in positions}
                assert len(cells)==1536 and all((j//16)*16+k in cells for j in cells for k in range(16))
                rows = sorted({row(b,j) for b in block for j in positions})
                assert rows==sorted(r for r in all_rows if r%2==bit)
                assert len(rows)==len({r%15 for r in rows})==13-bit
                occupied = set()
                for r in rows:
                    for j in designated[r]:
                        assert {j,j+1}.isdisjoint(occupied)
                    occupied.update(j for j in range(256) if (256*r+j-6*d)%30<6)
    for r in range(4,53):
        k = 43*r
        assert divmod(6*k,256)==(r,2*r)
        assert 0<=k<2560
    for r in range(60):
        k = 43*(r%12)+512*(r//12)
        assert divmod(6*k,256)==(r,2*(r%12))
        assert 0<=k<2560

def simultaneous():
    rows = (HERE/"bounds.tsv").read_text().splitlines()[1:]
    table = {}
    for line in rows:
        mode,d,label,t,s,b,i = line.split()
        key = (mode,int(d),label,int(t))
        assert key not in table
        table[key] = int(i)
    previous = (HERE.parent/"mixed/bounds.tsv").read_text().splitlines()[1].split()
    assert previous==["25","14","35","31"]
    checks = [("joint",6,"middle",32,1024,20),("parity",6,"middle",35,1024,20),
              ("window",6,"major",48,2048,19),("rows",6,"major",52,2112,20),
              ("rows",2,"middle",54,2112,20)]
    for mode,d,label,t,b,want in checks:
        u = table[mode,d,label,t]
        v = table[mode,2 if mode=="rows" else d,"overlap",b]
        loss = sum(F(1,2**k) for k in (31,u,v))
        assert bits(loss)==want and loss<F(1,2**want)
        print(mode,d,"low 25","middle",t,"overlap",b,"joint bits",want)

if __name__=="__main__":
    audit()
    exact_counts()
    packing()
    geometry()
    simultaneous()
    print("Verified colex, digit, harmonic, packing, rank and probability comparisons.")

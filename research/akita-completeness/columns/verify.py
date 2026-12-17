from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import re

from budget import ANY,SPAN,HERE,BASE,FIXED,geometry,dual,adaptive
from energy import UNIT,GRID,binomial_prices,convex_cover
from rotation import mix,TOTAL
from results import price,previous

def audit():
    names = set()
    for file in ("Charges","Signed"):
        src = (HERE/(file+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",src)
        names.update(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==12
    for line in (HERE/"axioms.log").read_text().splitlines():
        name,axioms = re.fullmatch(r"'AkitaColumns\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

def sign_checks():
    data = [tuple(map(int,line.split())) for line in Path("signs.txt").read_text().splitlines()]
    center = UNIT
    for m in range(1,373):
        if m%2:
            center -= center//(m+1)
        assert 0<=center*2**m-UNIT*comb(m,m//2)<=m*2**m
    tests = [([a]*k) for a in (2,3,5,7,9,11,13,15,16) for k in (33,81,129,196,267,372)]
    tests += [[1+(i*j)%16 for i in range(372)] for j in (3,7,13)]
    for xs in tests:
        v = sum(x*x for x in xs)
        _,p,q = data[v]
        if len(set(xs))==1:
            law = {(2*i-len(xs))*xs[0]:comb(len(xs),i) for i in range(len(xs)+1)}
        else:
            law = {0:1}
            for x in xs:
                nxt = Counter()
                for i,m in law.items():
                    nxt[i+x] += m
                    nxt[i-x] += m
                law = nxt
        assert sum(law.values())==2**len(xs)
        for target,cap in [(496,p),(529,q)]:
            mass = sum(n for i,n in law.items() if i>=target)
            assert mass*UNIT<=cap*2**len(xs)

def sampling_checks():
    h = convex_cover(Path("signs.txt"))
    price_at = binomial_prices(h)
    for n in (1,31,120,180,199,256,372):
        for g in (0,19,221,248,250,303,897,1024):
            raw = sum(comb(n,j)*g**j*(GRID-g)**(n-j)*h[j] for j in range(n+1))
            rounded = price_at(n,g)
            assert (rounded-1)*GRID**n<raw<=rounded*GRID**n
    for n,k in ((6,2),(7,3),(8,5)):
        supports = list(combinations(range(n),k))
        for m in range(1,n+1):
            law = Counter(sum(i<m for i in s) for s in supports)
            for t in range(m):
                left = sum(max(j-t,0)*p for j,p in law.items())
                right = sum(comb(m,j)*max(j-t,0)*k**j*(n-k)**(m-j) for j in range(m+1))
                assert left*n**m<=right*len(supports)
    assert sum(mix().values())<TOTAL
    assert 372*255<496**2
    assert price(46000)==360799525
    assert F(price(51500),10**9)**4096<F(1,2**50)
    assert F(price(51000),10**9)**4096<F(1,2**560)
    assert previous(46000)==760181234
    assert all(price(e)<previous(e) for e in range(34000,60100,100))

def dual_checks():
    for rule in ANY,SPAN:
        n,cap = geometry(rule)
        for t in (0,1):
            a,b = rule.plan.linear[t],rule.plan.quadratic[t]
            for target in (0,BASE[t]-3000,BASE[t],BASE[t]+3800,BASE[t]+cap,BASE[t]+cap+8000):
                d = target-BASE[t]
                lower = dual(rule,t,d)
                assert price(target)-FIXED[t]<=lower
                for x in range(-n*a//(2*b)-2,cap+1):
                    num = max(0,n*a+2*b*x)**2-(n*a)**2
                    y = max(0,d-x)
                    assert num+4*b*n*rule.beta*y*y>=4*b*n*lower
    assert adaptive()>=20

if __name__=="__main__":
    audit()
    sign_checks()
    sampling_checks()
    dual_checks()
    print("Checked Lean coverage, exact signed laws, sampling and both column inequalities.")
    print("energy\tprevious_ppb\tcurrent_ppb")
    for x in (38000,43000,46000,50000,51000,51500,52000):
        print(x,previous(x),price(x),sep="\t")

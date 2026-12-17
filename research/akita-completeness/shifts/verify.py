from fractions import Fraction as F
from itertools import product
from math import comb
import json
import re

from risks import HERE,levels,window,Q
from window_rows import geometry,pieces
from layout import footprint

def rank(rows,p):
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]%p:
                continue
            if j not in basis:
                u = pow(v[j],-1,p)
                basis[j] = [x*u%p for x in v]
                break
            v = [(x-v[j]*y)%p for x,y in zip(v,basis[j])]
    return len(basis)

def multiply_row(s,i):
    n = len(s)
    return [s[(i-j)%n]*(1 if j<=i else -1) for j in range(n)]

def small_fields():
    p,n,w = 13,6,3
    roots = [i for i in range(p) if pow(i,n,p)==p-1]
    assert len(roots)==n
    assert any(sum((1-a*x**3)%p==0 for x in roots)>1 for a in range(1,p))
    for g in product(range(p),repeat=w):
        if not any(g):
            continue
        j = sum(sum(c*pow(x,k,p) for k,c in enumerate(g))%p==0 for x in roots)
        matrix = [multiply_row(g+(0,)*(n-w),k) for k in range(n)]
        assert j<w and rank(matrix,p)+j==n
    for leak in ([[1,0,0,0,0,0]],[[1,2,4,8,3,6]],[[0,1,0,0,0,0],[2,1,1,1,1,1]]):
        h = len(leak)
        assert rank(leak,p)==h
        for start in (0,n-w):
            bad = 0
            for s in product(range(4),repeat=n):
                f = [multiply_row(s,i) for i in range(start,start+w)]
                bad += rank(leak+f,p)<w+h
            assert 0<bad<=comb(n-h,w-1)*4**(w-1+h)<4**n
    p,n = 5,4
    s = (2,4,1,1)
    for w in (1,2):
        f = [multiply_row(s,i) for i in range(w)]
        for leak in ([1,0,1,1],f[0]):
            m = [leak]+f
            images = {tuple(sum(a*b for a,b in zip(r,x))%p for r in m)
                      for x in product(range(p),repeat=n)}
            assert len(images)==p**rank(m,p)
            assert (len(images)==p**(1+w))==(leak!=f[0])

def cuts():
    for n in range(1,8):
        for k in (0,2):
            for x in product((0,1,2,3),repeat=n):
                dropped = sum(v>k for v in x)
                assert (k+1)*dropped+sum(v for v in x if v<=k)<=sum(x)
    assert 90+6*10+9*9==231
    assert 90+6*10+3*9==177
    assert sum(1 for b in (0,1,2,3,4,5,10,11,14) if footprint(b))==9
    for i in range(1024):
        touched = {r for r in range(65,109) if pieces(r).get(i)}
        actual = {(16768+11*i+j)//256 for j in range(11)}-{109}
        assert actual==touched and len(actual)<=2

def limits():
    h = levels()
    assert F(1,2**291)<window(1024)<F(1,2**290)
    assert comb(1792,1023)==comb(1792,769)
    assert 2**290*comb(1792,1023)*2**(33*256)<8**769*Q**256
    assert 2**451*comb(64,32)*2**(32*1024)<16**(32*4)*Q**1024
    assert 218*h[3]+h[2]+F(872,Q**256)==h[-1]
    assert (4*1009)*h[-1]*2**284<1000
    assert window(1152)>1

def audit():
    names = set()
    for name in ("Fiber","Coverage"):
        text = (HERE/(name+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",text)
        names.update(re.findall(r"^theorem (\w+)",text,re.M))
    assert len(names)==9
    for line in (HERE/"axioms.log").read_text().splitlines():
        n,ax = re.fullmatch(r"'FoldWindow\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(ax.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(n)
    assert not names
    recorded = json.loads((HERE.parent/"reference/profiles.json").read_text())
    data = (HERE/"hashes.tsv").read_text().splitlines()
    assert len(data)==14
    for line in data[1:]:
        name,digest,raw,basis = line.split("\t")
        assert all(len(v)==64 for v in (digest,raw,basis))
        if name in recorded:
            assert recorded[name]["sha256"]==digest
        else:
            assert name in ("scatterRankOne","scatterEdge")

if __name__=="__main__":
    audit()
    geometry()
    limits()
    small_fields()
    cuts()
    print("Checked finite-field ranks, consecutive windows, rank budgets, exact probabilities and saved hashes.")

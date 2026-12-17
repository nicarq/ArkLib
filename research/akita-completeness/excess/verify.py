from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import isqrt,pi,sin
import re

from opening import HERE,Q,BIAS,ideal_cell,prices,NOISE,RESIDUAL,JOINT
from digit_bound import batches
from histories import balanced,separate_scores,split_score
from prices import square_cdf

def audit():
    source = (HERE/"Openings.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b",source)
    names = set(re.findall(r"^theorem (\w+)",source,re.M))
    assert len(names)==16
    for line in (HERE/"axioms.log").read_text().splitlines():
        name,ax = re.fullmatch(r"'AkitaOpenings\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(ax.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

def field():
    assert all(Q%n for n in range(2,isqrt(Q)+1))
    assert {pow(Q,i,16) for i in range(4)}=={1,5,9,13}
    assert BIAS<F(1,2**124)
    q = 7
    for a,b in product(range(q),repeat=2):
        if not a and not b:
            continue
        vals = [(a*x+b*x*y)%q for x,y in product(range(q),repeat=2)]
        bad = sum((a+b*y)%q==0 for y in range(q))
        assert bad==int(b!=0)
        assert vals.count(0)==q*bad+q-bad
        assert all(vals.count(i)==q-bad for i in range(1,q))
    assert sum(x==0 and x*y%q==0 for x,y in product(range(q),repeat=2))==q

def digit_checks():
    m = (2**32-1)//15
    assert -8*m+99==7*m-Q+1
    for x in [0,1,-1,7*m-Q+1,7*m,(Q-1)//2,(1-Q)//2,*range(7*m-99,7*m+101)]:
        z = x if x<=7*m else x-Q
        ds = list(balanced(z))
        assert sum(a*16**j for j,a in enumerate(ds))==z
        assert ds==[((z+8*m)//16**j)%16-8 for j in range(8)]
    for p in (16,256,4096,65536):
        seen = [k+16*t for k,n in batches(p) for t in range(n)]
        assert sorted(seen)==list(range(1,p//2))
    for h in (1,16):
        p = 16*h
        for k in range(p):
            z = sum(((i//h-8)**2-21.5)*exp(-2j*pi*i*k/p) for i in range(p))/p
            expect = 0 if k%16==0 else 1/(2*h*abs(sin(pi*k/16))*sin(pi*k/p))
            assert abs(abs(z)-expect)<1e-10

def moment_check():
    cdf = square_cdf(1)
    mass = [v-(cdf[i-1] if i else 0) for i,v in enumerate(cdf)]
    assert sum(mass)==2**512
    for j,z in enumerate(ideal_cell()):
        assert sum(n*(i-4816)**(2*j) for i,n in enumerate(mass))==z*2**512
    grid,error = prices()
    assert grid+error<F(1,2**21) and error<F(1,2**32)
    assert 5*RESIDUAL==980000000
    assert F(5,2)*RESIDUAL+F(5,3)*NOISE==JOINT
    assert isqrt(5*RESIDUAL//2)<23520

def budget_checks():
    assert 403*18000**2+558*13000**2==234*31000**2
    assert 31000**2<5*RESIDUAL
    for x,y,t in product((-9600,-250,0,250,13000,18000),repeat=3):
        assert 234*max(0,x+y)**2<=403*max(0,x-t)**2+558*max(0,y+t)**2
    for k in range(9):
        a = [(7381*i+2003*k)%14337 for i in range(5904)] + [0]*240
        counts = [2 if r<k else 1 for r in range(8)]
        images,responses = separate_scores(a,counts)
        inside,outside = split_score(a,counts)
        assert 234*(5*inside+2*outside)<=403*images+558*responses

if __name__=="__main__":
    audit()
    field()
    digit_checks()
    moment_check()
    budget_checks()
    print("Checked the field, a dependent two-coordinate example, digit spectra and exact moments.")

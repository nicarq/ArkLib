from report import *
from long import factor, GRID
from cut import floor_power
from itertools import product
import re

def rounded_powers():
    for k in (1,2,32,128):
        for v in (0,1,68,SCALE//9,SCALE-1,SCALE):
            exact=F(15*SCALE+v,15*SCALE)**(16*k)
            assert floor_power(F(v,SCALE),16*k)<=GRID*exact<=factor(v,k)
    for i in range(1,9):
        for m in range(-1,2):
            for k in (1,2,4,8,32):
                x=F(17*i**k+m,17)
                r=ceil_root(x,k)
                assert (r-1)**k<x<=r**k

def energies():
    for x,y in product(range(-8,8),repeat=2):
        assert (x+y)**2+(y-x)**2==2*(x*x+y*y)
    grid=528
    p=1
    for n,weight in [(32,1),(96,2)]:
        p*=sum(1<<(grid*weight*x*x) for x in range(-8,8))**n
    data=p.to_bytes(grid//8*14337,"little")
    observed=0
    for j,total in enumerate(square_cdf(1)):
        start=grid//8*j
        observed+=int.from_bytes(data[start:start+grid//8],"little")
        assert observed==total
    assert observed==1<<512

def retry():
    x,y=[(1,2),(4,3)],[(31,1),(13,2),(6,4)]
    v=advance(advance([3**k for k in range(33)],x),y)
    for k,z in enumerate(v):
        exact=sum(F(a*b,35)*(3+i+j)**k for (i,a),(j,b) in product(x,y))
        assert exact<=z
    bad=F(1,1000)
    assert bad>(bad**32)
    assert F(Q,Q-99*38400)>F(2**32,Q)**38400
    assert ((3312+8*2)%512)//128==((3312+8*12)%512)//128
    assert ((3312+8*2)%512)//16!=((3312+8*12)%512)//16
    assert len(PAIR)==96

def audit():
    names=set()
    for file in ("Reference","Pairs","Product","Transfer"):
        src=(HERE/(file+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",src)
        names.update(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==17
    for line in Path("Audit.out").read_text().splitlines():
        name,axioms=re.fullmatch(r"'AkitaReference\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

if __name__=="__main__":
    rounded_powers()
    energies()
    retry()
    audit()
    print("Checked rounded factors, square distribution, retry order, layout counterexample and all axiom lists.")

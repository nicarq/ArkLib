from fractions import Fraction as F
import json
from pathlib import Path
from charges import N, K, verify
from exterior import REQUIRED, OPTIONAL, QUOTAS, MU, price

EXTRA = {0,1,4,10,11,20,28,36,37,38,46,47,56,57,100,102,110,111,230,238,239,
         245,248,249,255,256,257,260,266,267,276,277,278,284,288,289}
SELECTED = REQUIRED|EXTRA
WEIGHT = F(1,249)
HEIGHT = 7480


def moments():
    assert EXTRA<=OPTIONAL and len(SELECTED)==126
    assert all(sum(i//10==b for i in EXTRA)==q for b,q in QUOTAS.items())
    one = [8]+[-1]*8
    other = [-1,8]+[-1]*7
    assert sum(one)==0 and sum(other)==0
    assert sum(a*b for a,b in zip(one,other,strict=True))==-9
    second,fourth = [WEIGHT*(F(sum(a**n for a in one),9)+1)/8**n for n in (2,4)]
    assert second*HEIGHT**2<31617 and fourth*F(687,100)**4<1
    assert WEIGHT>F(4,1000)
    cross = WEIGHT*F(63,100)**2-F(51,100000)
    assert cross>F(1083,10**6)
    print("probability, R second, Y fourth multiplier, cross lower ppm floor",
          WEIGHT,second*HEIGHT**2,fourth*F(687,100)**4,int(cross*10**6))


def event(name,cells,rows):
    values = []
    for j,u,v,w in rows:
        assert v>=31617
        costs = [(i//8,cells[i]) for i in range((j-3312)%512,2400,512)]
        m = sum(a in SELECTED for a,x in costs)
        base = u+sum(MU if a in SELECTED else x for a,x in costs)
        top = HEIGHT+687*w//100
        lower = price(m,base-top//8-int(top%8!=0))
        upper = price(m,base+top)
        values.append((upper-lower,j,lower))
    values.sort(reverse=True)
    assert sorted(j for d,j,l in values)==list(range(N))
    assert len(values)==56*9+8
    minimum = sum(l for d,j,l in values)+sum(d for d,j,l in values[8::9])
    assert minimum>K
    print(name,"minimum sum, margin, ratio ppm floor",minimum,minimum-K,minimum*10**6//K)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    moments()
    for n,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        event(n,cells,rows)

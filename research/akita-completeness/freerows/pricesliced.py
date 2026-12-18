from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
from slots import BASE, front
from price import prices, mixed_moments, high, complete
from estimate import denominator, c, grid, ETA, tariff_fourth, NEW, fourth_up


@cache
def squares(n):
    if n==0:
        return [1]
    tail=squares(n-1)
    law=[0]*(64*n+1)
    for x in range(-8,8):
        for i,p in enumerate(tail):
            law[i+x*x]+=p
    assert sum(law)==16**n
    return law


def projected(a,b):
    t=grid.tariff(0)
    rounded=Counter()
    for i,wi in enumerate(squares(a)):
        for j,wj in enumerate(squares(b)):
            x=32*(b*i+6*a*j)
            lo,r=divmod(x,a*b)
            fee=t[lo] if not r else ceil(F((a*b-r)*t[lo]+r*t[lo+1],a*b))
            if wi and wj:
                rounded[fee]+=wi*wj
    mass=16**(a+b)
    assert sum(rounded.values())==mass

    def average(power,center=0):
        return F(sum((x-center)**power*n for x,n in rounded.items()),mass)

    mu=ceil(average(1))
    bounds=tuple(ceil(abs(average(k,mu))) for k in range(7))
    assert bounds[:2]==(1,1)
    row=(1,0,0,0,0,0,0)
    for _ in range(8):
        row=grid.t.combine(row,bounds)
    return mu,row,average(4)


def charge(a,b):
    mu,row,fourth=projected(a,b)
    data=[tuple(max(grid.block(p)[k] for p in part) for k in (1,2,6)) for part in c.parts(296)]
    data+=[tuple(row[k] for k in (1,2,6))]*4
    sizes=[1+isqrt(m[1]) for m in data]
    weights=[F(x,sum(sizes)) for x in sizes]
    mean=c.baseline()+32*(mu-grid.moments(0)[0])
    ratio,_,h=c.parameters(mean)
    first,second,sixth=tuple(h**k*sum(m[j]/wt**(k-1) for m,wt in zip(data,weights,strict=True))
                             for j,k in enumerate((1,2,6)))
    transfer=grid.START*grid.RHO
    tail=transfer*sixth/ETA**6
    inverse=fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    cutoff=2368*transfer*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    reserve=cutoff+F(1,2**77)+grid.TAIL+c.OPENING+F(1,2**39)+c.EXCEPTION+NEW
    changed=4*fourth_up(transfer*tariff_fourth(0))+fourth_up(transfer*fourth)
    costs=[fourth_up(transfer*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    if (a,b)==(3,20):
        assert inverse<=F(1069,1000) and tail+reserve<=F(346,10**6)
        assert mean==513804708048 and changed<=2270*10**6
        assert all(x<=y*10**6 for x,y in zip(costs,(1935,867,896,859,3542),strict=True))
    assert [j for j0 in range(4) for j in c.columns(29,j0)]==list(range(32))
    assert all(i==0 for i in prices["COLUMNS"][:32])
    penalty=0
    for j,i in enumerate(prices["COLUMNS"]):
        count=8+len(front(171*(j-1)%512))//2
        values=mixed_moments(count,*high(171*(j-2)%512,0))
        cost=changed if j<32 else costs[i]
        penalty+=cost*complete(values,i<2)/prices["capacity"](i)
    variable=penalty*inverse*ratio/mean
    total=variable+tail+reserve
    print("Window, mean, baseline, first 32 price norm ceiling",a,b,mu,mean,ceil(changed))
    print("Reciprocal norm per billion, tail, reserve, variable, total per trillion",
          ceil(inverse*10**9),*(ceil(x*10**12) for x in (tail,reserve,variable,total)))
    return ceil(total*10**6)


def window_energy():
    uses=Counter()
    for half in (0,64):
        light=[half+j for j in range(64) if j%4==0]
        heavy=[half+j for j in range(64) if j%4]
        for k in range(48):
            chosen={light[(k+i)%16] for i in range(3)}
            chosen.update(heavy[(k+i)%48] for i in range(20))
            assert len(chosen)==23 and all((j+64)%128 not in chosen for j in chosen)
            uses.update(chosen)
    assert len(uses)==128
    for i,n in uses.items():
        assert n*(F(192,20) if i%4 else F(32,3))==96*(2 if i%4 else 1)
    assert (3*F(32,3)+20*F(192,20))*64==14336
    print("Window multiplicities",sorted(Counter(uses.values()).items()))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest()==(
        BASE/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    prices["setup"]()
    window_energy()
    for a,b,expected in [(4,12,10474),(5,15,10102),(3,19,9922),(3,20,9881),(16,48,9404)]:
        ppm=charge(a,b)
        assert ppm==expected
        print("Joint L3 ceiling in ppm",ppm)

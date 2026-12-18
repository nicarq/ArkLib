from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys

from energy import K, Q, fold, repeat

COEFFICIENTS = (10073879531,1250001590,5857974997,4208399584,-3498357337,-260144564,2854036044)
DENOM = 10**10
LIMIT = 2350
FEE = 3577541051
RATE = 200000000


def majorant(d):
    return F(sum(c*d**j*800**(6-j) for j,c in enumerate(COEFFICIENTS)),DENOM*800**6)


def positive_upper(n):
    assert 0 <= n <= 6*RATE
    s = 2
    b = 1
    for j in range(33,0,-1):
        b *= RATE*j
        s = b+n*s
    return F(s,b)


def expectations():
    def fixed(w):
        return [sum((w*(2*i*i-43))**n for i in range(-8,8)) for n in range(K+1)]
    m = fold(repeat(fixed(1),32),repeat(fixed(2),96))
    assert m[1] == 0 and m[0] == 16**128
    powers = [F(m[i],m[0]*2**i) for i in range(45)]
    mean = sum(F(c,DENOM*800**j)*powers[j] for j,c in enumerate(COEFFICIENTS))
    return mean, powers[32]/(LIMIT+1)**32, powers[44]/2801**44


def direct_sum(mean, escape, cutoff):
    from budget_check import square_cdf
    cdf = square_cdf(1)
    assert len(cdf) == 14337 and cdf[-1] == 16**128
    mass = [v-(cdf[i-1] if i else 0) for i,v in enumerate(cdf)]
    assert mean == sum(majorant(i-4816)*v for i,v in enumerate(mass))/cdf[-1]
    for k, limit, expected in ((32,LIMIT+1,escape),(44,2801,cutoff)):
        moment = sum((i-4816)**k*v for i,v in enumerate(mass))
        assert F(moment,cdf[-1]*limit**k) == expected
    print("direct grid distribution agrees on the degree-six cost and both escape moments")


def shares():
    from partitions import groups
    from marginals import parts
    from budget_check import CUTOFF, IMAGE, IMAGE_CURVE, LINEAR, UNIT, columns
    assert (IMAGE,CUTOFF,LINEAR[0],IMAGE_CURVE[0],UNIT) == (4816,2800,44000,167,10**9)
    assert columns(15) == list(range(416,496))
    for plan in ("general","tail","two","one"):
        data = [(b,n,w,r,f) for b,_,n,w,r,f in parts()] if plan=="general" else list(groups(plan))
        row, = [item for item in data if item[0]==15]
        assert row == (15,10,0,16,FEE)
        yield plan,F(1,16)/sum(F(1,r) for _,_,_,r,_ in data)


def report():
    assert 4816 == (32+2*96)*43//2
    assert positive_upper(0) == 1
    for energy in range(14337):
        d = energy-4816
        val = majorant(d)
        assert val >= 1
        if 0 < d <= LIMIT:
            assert val >= positive_upper(d*(44000+167*d))
    print("14337 integer energies, majorant at least one, exponential covered through",4816+LIMIT)
    mean, escape, cutoff = expectations()
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"overlap"))
    direct_sum(mean, escape, cutoff)
    assert mean < F(11544,10000)
    assert 80*escape < F(6183,10**9)
    print("grid cost below 1.1544 per cell, union beyond 7166 below 6183 per billion")
    density = F(2**32,Q)**1280
    def total(v):
        return F(1009,1000)*(F(1,2**126)+density*v)
    assert total(80*cutoff) < F(92,10**10)
    print("actual 7616 cutoff, joint with reach below 9.2 per billion")
    exponent = F(3,8)+F(FEE,RATE)
    lower = sum(exponent**k/factorial(k) for k in range(70))
    for plan,w in shares():
        prior = 61 if plan == "general" else 110
        bits = {"general":43,"tail":56,"two":48,"one":56}[plan]
        price = total(80*escape+w*F(8,5)*mean**80/lower)
        assert price < F(bits,10**6)
        assert price > F(bits-1,10**6)
        print(plan,w,"block 15 expected loss below",bits,"per million, allowance",prior+bits)


if __name__ == "__main__":
    report()

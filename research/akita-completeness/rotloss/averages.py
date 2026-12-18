from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import ceil
import sys

from layout import ROOT, Q, EARLY, LATE
sys.path.insert(0,str(ROOT/"shortspan"))
from mode_bounds import SCALE, FEES, GRID, cos_bound, loss, decay, TRANSFER

RATES = {2:(6075,5846,5636), 4:(5347,4707,4227)}
DENSITY = F(2**32,Q)**3072
TRANSFER_NORM = F(10023,10000)
SITE_WEIGHT = F(245,1000)
RAW_WEIGHT = 121*SITE_WEIGHT + 5*F(19,100)
PACKED_WEIGHT = 2*RAW_WEIGHT - 32*SITE_WEIGHT


@cache
def centered_histogram(coeffs):
    result = Counter({0:1})
    for a in coeffs:
        expanded = Counter()
        for x,n in result.items():
            for j in range(-15,16,2):
                expanded[x+a*j] += n
        result = expanded
    assert sum(result.values()) == 16**len(coeffs)
    return result


@cache
def table(read):
    return tuple(int(SCALE*decay(2*read*SITE_WEIGHT*loss(j))) for j in range(128))


def site_mean(coeffs,read):
    distribution = centered_histogram(coeffs)
    offsets = {abs(sum(a*s for a,s in zip(coeffs,signs,strict=True)))
               for signs in product((-1,1),repeat=len(coeffs))}
    values = table(read)
    best = 0
    for offset in offsets:
        assert all((k+offset)%2 == 0 for k in distribution)
        total = sum(values[((k+offset)//2)%128]*n for k,n in distribution.items())
        best = max(best,total)
    return F(best,SCALE*16**len(coeffs))


def lower_exp(x):
    assert 0 <= x < 10
    n = 1<<22
    z = int((1-x/n)*SCALE)
    for _ in range(22):
        z = z*z//SCALE
    return F(z,SCALE)


def main_patterns(m):
    for size in range(1,2*m+1):
        for coeffs in combinations_with_replacement(range(1,m+1),size):
            squares = sum(z*z for z in coeffs)
            if sum(coeffs)<=2*m and squares>=m:
                yield coeffs,min(squares,2*m)


def residual_patterns():
    for k in (2,3):
        yield 1,(k,)
        yield 1,(k,k)
        for l in (2,3):
            for i,j in product((1,2),repeat=2):
                yield 2,tuple(sorted([k]*i+[l]*j))
            yield 2,tuple(x for x in (abs(k-l),k+l) if x)


def verify_sites():
    for d,f in enumerate(FEES):
        assert 0<=f<=100000 and (100000-f)*GRID >= 100000*cos_bound(2*d)[1]
    checks = 0
    for h in (1,2,3):
        for m in (2,4):
            d = 2*m*h
            rate = F(RATES[m][h-1],10**6)
            for coeffs,n in main_patterns(m):
                assert site_mean(coeffs,d)<=lower_exp(2*d*SITE_WEIGHT*n*rate)
                checks += 1
        for arity,coeffs in sorted(set(residual_patterns())):
            d = 2*arity*h
            rate = F(24 if arity==1 else 41,1000)
            assert site_mean(coeffs,d)<=lower_exp(2*d*SITE_WEIGHT*rate)
            checks += 1
    assert site_mean((1,)*8,24)>decay(48*SITE_WEIGHT*8*F(4228,10**6))
    print("site checks and negative rate control",checks,4228)


def norm_limits():
    assert TRANSFER*DENSITY <= TRANSFER_NORM**2
    assert RAW_WEIGHT==F(30595,1000) and PACKED_WEIGHT==F(5335,100)
    print("grid plus selection norm factor",TRANSFER_NORM)
    for early,late in ((2,2),(3,1)):
        for m in (2,4):
            rates = RATES[m]
            exponent = m*PACKED_WEIGHT*(EARLY*rates[early-1]+LATE*rates[late-1])/10**6
            bound = TRANSFER_NORM*448**m*decay(exponent)
            print("multiplicity, degree and second norm in thousandths",early,late,m,ceil(bound*1000))
            assert bound <= (117 if m==2 else 244000)
    diagonal = 832*(23+466)*decay(12*RAW_WEIGHT*F(24,1000))
    cross = (448**2-832)*(45+42+10)*decay(12*RAW_WEIGHT*F(41,1000))
    residual = TRANSFER_NORM*(diagonal+cross)
    print("remaining low modes second norm in thousandths",ceil(residual*1000))
    assert residual <= 67


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify_sites()
    norm_limits()

from fractions import Fraction as F
from math import ceil,comb
from itertools import product
from cell_moments import Q,TRANSFER
from averages import (main_patterns, residual_patterns, site_mean, lower_exp, decay,
                      TRANSFER_NORM, SITE_WEIGHT, PACKED_WEIGHT, RAW_WEIGHT, verify_sites)

RATES = {3:(5636,4227,24910,41600),7:(4942,3082,23920,33830)}
BALL = sum(comb(31,i)*comb(10,j) for i in range(8) for j in range(4) if i+2*j<=7)
NONCONSTANT = (148,804000,67)
PERIODIC = (250,4500000,143)


def rates():
    verify_sites()
    checks = 0
    for h,(a,b,c,d) in RATES.items():
        for m,rate in ((2,a),(4,b)):
            read = 2*m*h
            for coeffs,n in main_patterns(m):
                rhs = lower_exp(2*read*SITE_WEIGHT*n*F(rate,10**6))
                assert site_mean(coeffs,read)<=rhs
                checks += 1
        for arity,coeffs in sorted(set(residual_patterns())):
            read = 2*arity*h
            rate = F(c if arity==1 else d,10**6)
            assert site_mean(coeffs,read)<=lower_exp(2*read*SITE_WEIGHT*rate)
            checks += 1
    print("extended site checks",checks)
    for h,target in ((3,NONCONSTANT),(7,PERIODIC)):
        values = []
        for i,m in enumerate((2,4)):
            rate = 7*RATES[h][i]+5*RATES[3][i]
            values.append(TRANSFER_NORM*448**m*decay(m*PACKED_WEIGHT*rate/10**6))
        diag = 832*489*decay(12*RAW_WEIGHT*RATES[h][2]/10**6)
        cross = 199872*97*decay(12*RAW_WEIGHT*RATES[h][3]/10**6)
        values.append(TRANSFER_NORM*(diag+cross))
        assert all(x<=t for x,t in zip(values,target,strict=True))
        print("early multiplicity, second norms",h,*(ceil(x*1000) for x in values))


def ranks():
    assert (Q**4-1)%15==0
    assert len({(4*256*i)%30 for i in range(15)})==15
    assert 2*(2*8*16)**2 < Q
    assert 8**4+8**2+1==4161
    assert (31+20)*64<4161 and 2*1024*(31+20)*64<Q
    assert 3600**32<Q**12 and 3600**32>Q**8
    assert BALL==5864384 and TRANSFER/BALL<F(172,10**9)
    assert 2*128*14 < 4096-64-1 <= 2*128*16
    print("lift cutoff, weighted radius-seven ball",3,BALL)
    for a,b in product(range(3),range(5)):
        x=next(t for t in range(15) if t%3==a and t%5==b)
        y=next(t for t in range(15) if t%3==a and t%5==0)
        z=next(t for t in range(15) if t%3==0 and t%5==b)
        w=[0]*15
        w[x]+=1
        w[y]-=1
        w[z]-=1
        w[0]+=1
        assert all(sum(w[i::3])==0 for i in range(3))
        assert all(sum(w[i::5])==0 for i in range(5))
    assert {(3*i+2)%5 for i in range(5)}==set(range(5))
    print("fifteen mixed differences, two-periodic readout",4161)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ranks()
    rates()

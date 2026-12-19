from fractions import Fraction as F
from math import ceil, comb, gcd
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"fourrows"))
from moments import ALL, C, DENSITY, FIRST_PASS, MAX_C, GAP, COST, RATE, GRID, exp_upper, root, support_bound

P=2**98
N=128
W=31
TOP=2*(224*2)**2
PAIR=F(1,2**66)
OTHER=F(1,2**103)
ORDINARY=F(1,2**123)
UNITS=10**12


def packing_collision(n,weight,single):
    pairs=(n-single)//2
    assert 2*pairs+single==n
    total=0
    for a in range(min(single,weight)+1):
        for b in range(min(pairs,weight-a)+1):
            missing=weight-a-b
            if missing%2:
                continue
            choices=2**b*comb(pairs-b,missing//2)
            total+=comb(single,a)*comb(pairs,b)*choices**2
    return total


def cycle_collision(n,weight,lag):
    d=gcd(n,lag)
    total=0
    for j in range(d+1):
        h=j*(n//d)
        if h%2 or h>2*weight:
            continue
        total+=comb(d,j)*comb(h,h//2)*comb(n-h,weight-h//2)
    return total


def collisions():
    assert comb(128,31)>=P
    count=packing_collision(128,31,32)
    assert F(count,P*P)<PAIR
    print("parity or top lag 64 ordered collisions",count,"below 2^-66 after normalization")
    for d in (1,2,4,8,16,32):
        numerator=cycle_collision(N,W,d)
        assert F(numerator,P*P)<F(1,2**84)
        print("cycle gcd",d,"ordered collisions",numerator)
    assert all(cycle_collision(N,W,t)<=OTHER*256*P**2 for t in range(1,N) if t%32)
    w=[1 if i%4==0 else 2 for i in range(128)]
    assert 2*sum(w)**2*4==TOP
    assert 683*65**2<27**2*64**2
    assert F(1,2)**(28000**2//4096000)*(448*42)**2 < F(1,2*10**30)
    assert F(1,2)**(24000**2//4096000)*2*(448*42)*(448*27) < F(1,2*10**30)
    assert (3062500+245*16-1)//(245*16)==782
    assert 2*(27+13+28*9)<782
    assert max(support_bound(t)**k for t,k in [(28,1),(14,2),(10,3)]) < F(1,2**18)



def signed_mass(bits,candidates):
    scale=DENSITY*candidates*2**bits
    return ALL**2*root(scale*ORDINARY)+2*ALL*TOP*root(scale*OTHER)


def before_tests():
    joint=signed_mass(0,1)+C**2*root(DENSITY*PAIR)
    mean=ALL*root(DENSITY*ORDINARY)+TOP*root(DENSITY*OTHER)+C*root(DENSITY*PAIR)
    sparse=FIRST_PASS*(joint+mean**2)/UNITS+2*F(ALL**2,UNITS*2**498)
    assert sparse<F(552,10**15)
    print("before eligibility, structural-class absolute covariance in parts per quadrillion",ceil(sparse*10**15))


def reserved():
    low=42*448
    lead=27*448
    assert F(low**2,672)+4*42*14<F(low**2,624)
    assert F(2*low*lead,672)<F(2*low*lead,624)
    assert 2*14*672==low
    assert 2**2*26*4096000 < 28000**2
    assert 2*34944*100==2*C*100
    sign=4*42**2*(2*(32+96*16)+F(416**2,2**18))
    prior=2*(35285001+2*285100)
    mixed=2*(2*C*100+1+285000+2*285100)
    assert sign+mixed+1<37820278
    assert prior==71710402
    print("previous mixed allowance, new mixed ceiling and parity ceiling in parts per trillion",
          prior,mixed,ceil(sign))
    return prior-sign-mixed-1


def prices():
    before_tests()
    margin=reserved()
    assert MAX_C==F(80202795,10**8) and GAP==F(1100,11063)
    print("direct threshold, missing bits, spare before averaging, charged and permitted residual in parts per trillion")
    for cut,bits,ppm in [(24,0,1200),(24,40,1200),(24,48,1160),(25,52,840),(26,53,600)]:
        spare=margin-ALL**2*F(exp_upper(-cut),GRID)
        assert spare>0
        J=signed_mass(bits,5)
        charge=FIRST_PASS*MAX_C**2*J**2/(GAP*624*4*spare*UNITS)
        residual=F(ppm,10**9)
        total=F(4,10000)+F(200,199)*(RATE+COST*(residual+charge))
        assert total<F(4,1000)
        print(cut,bits,int(spare),ceil(charge*UNITS),int(residual*UNITS))
        if (cut,bits)==(24,48):
            assert ceil(charge*UNITS)<=65818
            total=F(4,10000)+F(200,199)*(RATE+COST*(residual+F(65818,UNITS)))
            assert total<F(4,1000)
            print("conditional L3 six-test bound with rounded charges",total)
    assert 2*ALL**2*MAX_C**2/(GAP*UNITS*2**498)<F(1,2**474)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    collisions()
    prices()

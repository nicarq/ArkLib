from fractions import Fraction as F
from math import comb,ceil
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"fourrows"))
from moments import ALL, FIRST_PASS, DENSITY, MAX_C, GAP, GRID, FEES, exp_upper, RATE, COST

ORDERS=(4,6,8,10,12)
PERCENT=(35,31,29,28,28)
STEPS={4:(53,73,83,85,82),8:(54,78,94,105,113),16:(54,78,94,105,113)}


def walk(n,m,p):
    law=[F(1)]+[F(0)]*(m-1)
    for _ in range(n):
        law=[(1-p)*law[i]+p*(law[i-1]+law[(i+1)%m])/2 for i in range(m)]
    assert sum(law)==1 and max(law)==law[0]
    total=F(0)
    for j in range(n+1):
        ways=sum(comb(j,l) for l in range(j+1) if (2*l-j)%m==0)
        total+=comb(n,j)*(p/2)**j*(1-p)**(n-j)*ways
    assert total==law[0]
    return law[0]


def check_walk():
    for m,loss in STEPS.items():
        counts=[]
        for n,num,h in zip(ORDERS,PERCENT,loss,strict=True):
            p=F(num,100)
            event=2**98*p**31*(1-p)**97
            charge=DENSITY*2**(48+h)*walk(n,m,p)**128/event**n
            assert 2**60*charge<1
            counts.append(h//(m.bit_length()-1))
        print("order",m,"allowed bits plus cycle cost",*loss,"singleton missing words",*counts)
    weight=FIRST_PASS*12*sum(F(1,n) for n in ORDERS)
    assert weight<9
    mass=weight*F(1,2**60)
    prob=mass*F(exp_upper(24),GRID)
    assert mass < F(1,2**56) and prob < F(1,2**21)
    print("moment factor",weight,"residual event probability per term below 2^-21")
    charge=(MAX_C**2/GAP)*F(ALL**2,10**12)*F(1,2**56)
    assert charge<F(6,10**11)
    assert (MAX_C**2/GAP)*F(ALL**2,10**12)*F(1,2**2033)<F(1,2**2010)
    price=F(4,10000)+F(200,199)*(RATE+COST*(F(65818,10**12)+F(6,10**11)+F(1,2**2010)+F(11599,10**10)))
    assert price<F(4,1000)
    print("extra weak-block price in parts per trillion",ceil(charge*10**12))
    print("six-test ceiling in parts per trillion if remaining conditions hold",ceil(price*10**12))


def cost(z,q,t):
    def val(i):
        j=i%128
        return exp_upper(-t*z*F(FEES[min(j,128-j)],10**5))
    d=128//q
    return F(max(sum(val(i+d*k) for k in range(q)) for i in range(d)),q*GRID)


def loss_check():
    for m,tests in [(8,[(8,F(5,4),44),(10,F(1),53),(12,F(1),60)]),
                    (16,[(8,F(5,2),71),(10,F(5,2),91),(12,F(9,4),106)])]:
        for n,t,h in tests:
            a=cost(F(245,1000),m//4,t*n)
            b=cost(F(19,100),m//4,t*n)
            total=FIRST_PASS*DENSITY*F(12,n)*2**h*a**121*b**5*F(exp_upper(24*t),GRID)
            assert total < F(1,2**20)
            print("direct loss order, blocks, tilt, charged bits, event ppb",
                  m,n,t,h,ceil(total*10**9))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check_walk()
    loss_check()

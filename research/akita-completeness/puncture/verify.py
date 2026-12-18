from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

from energy import K, Q, RATE, terms


def cumulants(w):
    moments = [sum((RATE*w*(i*i-F(43,2)))**k for i in range(-8,8))/(16*factorial(k))
               for k in range(K+1)]
    coefficients = [F(0)]
    for n in range(1,K+1):
        coefficients.append(n*moments[n]-sum(coefficients[j]*moments[n-j] for j in range(1,n)))
    return coefficients


def moment_check():
    first, second = cumulants(1), cumulants(2)
    derivative = [256*x+768*y for x,y in zip(first,second,strict=True)]
    out = [F(1)]
    for n in range(1,K+1):
        out.append(sum(derivative[j]*out[n-j] for j in range(1,n+1))/n)
    assert out == terms()
    print("formal logarithmic derivative reproduces every coefficient through degree", K)


def modular_digits():
    start = -8*(2**32-1)//15
    stop = 7*(2**32-1)//15
    assert stop-start+1 == 2**32 and start+99 == stop-Q+1
    for plane in range(8):
        missing = [(v >> (4*plane))%16-8 for v in range(99)]
        first = F(-2**31-sum(missing), Q)
        second = F(43*2**31-sum(d*d for d in missing), Q)
        plus, minus = 2*(second+first**2), 2*(second-first**2)
        assert F(43499997,10**6) < plus < F(87,2)
        assert F(42499998,10**6) < minus < F(85,2)
        assert plus > 2*second and plus+minus == 4*second
        print("plane", plane, "sum",first.numerator*(Q//first.denominator),
              "sum of squares",second.numerator*(Q//second.denominator))
    print("independent words have nonzero digit cross moment, total norm identity holds")


def low_digits():
    alphabet = range(-4,4)
    slopes = {a*pow(b,-1,Q)%Q for a,b in product(range(-7,8),repeat=2) if a and b}
    for slope in slopes-{1,Q-1}:
        hits = Counter((y-slope*x)%Q for x,y in product(alphabet,repeat=2))
        assert max(hits.values()) <= 4
    worst = 0
    for c, h in product((0,1),range(8)):
        targets = {}
        for x in alphabet:
            y = (c-x+4)%8-4
            z = (2*x+h+4)%8-4
            assert x+y == c-8*(x<c-3)
            targets.setdefault(x+y,Counter())[z-2*x] += 1
        assert max(map(lambda bins: sum(bins.values()),targets.values())) <= 7
        worst = max(worst,sum(max(bins.values()) for bins in targets.values()))
    assert worst == 6
    m = Q//2
    interval = [m-Q//4, 2*(Q//4)+1, m-Q//4]
    assert sum(interval)==Q
    assert [(x+8**10-1)//8**10 for x in interval]==[1,2,1]
    print(len(slopes),"small ratios, 16 carry states, adaptive doubled-digit count",worst)
    print("centered doubling intervals",interval,"grid copies 1 2 1")


def pivot_selection():
    def works(x):
        b = (2*x+4)%8-4-2*x
        return b == (8 if x < -2 else 0)

    grid = list(product(range(-4,4),repeat=2))
    fixed = sum(works(x) for x,_ in grid)
    adaptive = sum(works(x if x < -2 else y) for x,y in grid)
    assert fixed == 48 and adaptive == 52
    assert fixed < adaptive <= 2*fixed
    print("fixed pivot 48/64, selecting after the signs 52/64, union required")


def joint_projection():
    grid = tuple(product(range(3),repeat=3))
    all_rows = list(product(grid,repeat=2))
    tied = [(a,b) for a,b in all_rows if (sum(a)+sum(b))%3==0]
    for i,j in product(range(3),repeat=2):
        counts = Counter((a[:i]+a[i+1:],b[:j]+b[j+1:]) for a,b in tied)
        assert len(counts)==81 and set(counts.values())=={3}

    def moment(pairs, n, m):
        return F(sum(sum(x*x for x in a)**n*sum(x*x for x in b)**m for a,b in pairs),len(pairs))

    for i,j in product(range(3),repeat=2):
        assert moment(tied,i,j)==moment(all_rows,i,j)
    assert moment(tied,3,3)!=moment(all_rows,3,3)
    duplicate = [(a,a) for a in grid]
    assert moment(duplicate,1,0)==moment(all_rows,1,0)
    assert moment(duplicate,0,1)==moment(all_rows,0,1)
    assert moment(duplicate,1,1)!=moment(all_rows,1,1)
    print("two rows, nine projections and nine mixed moments, higher moment and duplicate controls fail")


if __name__ == "__main__":
    moment_check()
    modular_digits()
    low_digits()
    pivot_selection()
    joint_projection()

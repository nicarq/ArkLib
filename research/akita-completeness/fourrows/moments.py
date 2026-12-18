from fractions import Fraction as F
from functools import cache
from math import ceil, comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32-99
GRID = 10**32
S = 10**6
L = 448*42
A = 448*27
C = 832*42
ALL = L**2+2*L*A+C
PARITY = F(C,2**25)
FIRST_PASS = F(1009,1000)
DENSITY = F(2**32,Q)**128
PRICES = [tuple(map(int,r.split())) for r in (ROOT/"pairmass/weights.txt").read_text().splitlines()]
MAX_C = F(max(r[4] for r in PRICES),10**8)
RATE = F(358,100000)
GAP = F(22,100000)/(2*F(185,10000)*F(598,10000))
COST = RATE/(2*F(185,10000)*F(598,10000))
FEES = tuple(map(int,(ROOT/"powers/fees.txt").read_text().splitlines()[0].split()))


def ceildiv(x,y):
    return -(-x//y)


def root(x):
    y = ceil(x*GRID**2)
    r = isqrt(y)
    return F(r+(r*r<y),GRID)


def exp_upper(t):
    assert -200<t<200
    a = ceil(GRID/(1-F(t,2**32)))
    for _ in range(32):
        a = ceildiv(a*a,GRID)
    return a


def layers():
    remaining = 2**98
    for k in range(31,0,-1):
        if not remaining:
            break
        n = max(i for i in range(k,129) if comb(i,k)<=remaining)
        remaining -= comb(n,k)
        yield n,k,F(comb(n,k),2**98)
    assert not remaining


@cache
def tangent(g):
    t = F({3:19,4:12,5:7,6:5,8:2,10:1}[g],100)
    total = F(0)
    for n,k,weight in layers():
        z = 2*g*k/(n*(1-t))
        raw = [exp_upper(-z*F(FEES[min(i,128-i)],100000)) for i in range(128)]
        site = max(F(sum(raw[v::d]),(128//d)*GRID) for d in (16,32,64) for v in range(d))
        prefactor = (1-t)**(k*g)*F(exp_upper(g*k*t/(1-t)),GRID)
        total += weight*ceil(GRID*min(1,prefactor*root(site**n)))
    return F(ceil(total),GRID)


@cache
def parity(g,drop):
    def moment(rho):
        return F(GRID+exp_upper(-4*g*F(rho,1000)),2*GRID)
    return root(root(moment(245)**(121-drop)*moment(190)**5))


TOP = 2*(224*2)**2+C
BAD = 2*3*416*2**2+C


def envelope(g,power):
    charges = [ALL,TOP,BAD]
    upper = [tangent(g*power),parity(g*power,0),parity(g*power,32)]
    if power==1:
        return sum(m*m*u for m,u in zip(charges,upper,strict=True))
    assert power==2
    return sum(m*root(u) for m,u in zip(charges,upper,strict=True))


def bounds(g,candidates):
    assert 3<=g<=5 and g<=candidates
    density = F(candidates,g)*DENSITY
    joint = envelope(g,1)+C*PARITY
    marginal = envelope(g,2)+PARITY
    raw = FIRST_PASS*density*(joint+marginal**2)/S**2
    return raw,raw*MAX_C**2/GAP


def hybrid(g,overhead,threshold):
    density = overhead*DENSITY
    direct = F(exp_upper(-threshold),GRID)
    bias = F(1,2**18)
    joint = density*(envelope(g,1)+C*PARITY)+ALL**2*direct+C**2*bias
    marginal = root(density)*(envelope(g,2)+PARITY)+ALL*direct+C*bias
    charge = FIRST_PASS*(joint+2*marginal**2)/S**2
    return charge,charge*MAX_C**2/GAP


def support_bound(t):
    upper=F(0)
    for n,k,p in layers():
        interval=range(max(0,t-128+n),min(n,128-t)+1)
        def numerator(x):
            return abs(sum((-1)**i*comb(x,i)*comb(n-x,k-i) for i in range(k+1)))
        upper+=p*F(max(numerator(x) for x in interval),comb(n,k))
    return upper


def rates():
    assert len(FEES)==65 and len(PRICES)==240
    assert len(list(layers()))==30
    assert sum(p for n,k,p in layers())==1
    assert DENSITY<F(1000003,1000000)
    assert F(1,2)**50==F(2**48,2**98)
    assert MAX_C<=F(803,1000) and GAP>F(99,1000)
    assert MAX_C**2/GAP<F(13,2)
    print("maximum weight, gap lower bound, price multiplier",MAX_C,GAP,COST)
    print("envelopes",ALL,TOP,BAD,C)
    print("p, tangent, ordinary parity, exceptional parity at scale 10^21 rounded up")
    for p in (3,4,5,6,8,10):
        print(p,*(ceil(u*10**21) for u in [tangent(p),parity(p,0),parity(p,32)]))
    print("g, candidates, covariance, weighted covariance in parts per trillion")
    for n,g in [(3,3),(5,3),(5,4),(5,5),(12,3),(12,4),(12,5)]:
        print(g,n,*[ceil(10**12*x) for x in bounds(g,n)])
    print("five-block estimates before residual cost, g, raw, weighted at scale 10^12")
    for g in (3,4,5):
        charge=hybrid(g,F(5,g),32)
        print(g,*[ceil(10**12*x) for x in charge])
        assert charge[0]<=F(145469,10**12) and charge[1]<F(1,10**6)
    overhead=F(199,108)
    for e,a,b in [(0,1,1),(1,F(16,9),F(3,4)),(2,2,F(1,4)),(3,1,0)]:
        assert a**e*b**(3-e)==1
        assert e*a+5*b<=3*overhead
    charge=hybrid(3,overhead,34)
    print("three of twelve before residual, raw and weighted at scale 10^12",
          *(ceil(10**12*x) for x in charge))
    assert charge[0]<=F(152207,10**12) and charge[1]<F(1,10**6)
    assert F(76,1000)*F(447369,1000)>=34 and F(292,1000)*F(116439,1000)>=34
    assert F(13,2)*F(152207,10**12)<F(1,10**6)
    for t,n in [(28,1),(14,2),(10,3)]:
        bias = support_bound(t)**n
        assert bias<F(1,2**18)
        print("ones and zeros at least",t,"in",n,"blocks, bias at scale 10^9",ceil(bias*10**9))
    assert F(76,1000)*F(421053,1000)>=32
    assert F(292,1000)*F(109590,1000)>=32
    assert F(13,2)*F(145469,10**12)<F(1,10**6)
    print("g, conditional L3 test target in parts per trillion with five candidates")
    for g in (3,4,5):
        raw,weighted = bounds(g,5)
        assert raw<F(15,10**8) and weighted<F(1,10**6)
        total = F(4,10000)+F(200,199)*(RATE+COST*weighted)
        assert total<F(4,1000)
        print(g,ceil(10**12*total))
    risk = F(4,10000)+F(200,199)*(RATE+COST*(F(1,10**6)+F(121,100)*F(18,10**8)))
    assert risk<F(4,1000)
    print("including weighted exceptional-pair mass 1.8e-7",ceil(10**12*risk))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    rates()

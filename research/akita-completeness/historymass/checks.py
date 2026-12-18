"""Independent finite controls. Floating checks of cosines are diagnostics only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, cos, pi
from pathlib import Path

import columns
import digits
import images
import law


def adaptive():
    q = 5
    draws = range(q)
    seeds = list(product(draws, repeat=2))

    def distance(seed, i):
        counts = Counter((seed[i]*x + seed[0]*seed[1]) % q for x in draws)
        return sum(F(abs(counts[k]-1), 2*q) for k in draws)

    tests = [[distance(seed, i) for i in range(2)] for seed in seeds]
    fixed = sum(v[0] for v in tests)/len(seeds)
    chosen = sum(v[int(a != 0)] for (a, _), v in zip(seeds, tests))/len(seeds)
    square = sum(x*x for pair in tests for x in pair)/len(seeds)
    assert chosen == F(36, 125) > fixed == F(4, 25)
    assert chosen**2 <= square
    assert all(distance(seed, i) == F(4,5)*int(seed[i]==0) for seed in seeds for i in range(2))
    print('exhaustive adaptive example, fixed TV', fixed, 'selected TV', chosen)


def raw_moments():
    n = images.DEGREE
    values = [64*x**2-5472 for x in range(-16, 16)]
    raw = [sum(x**i for x in values)//32 for i in range(n+1)]
    k = [0]
    agg = [1]
    for r in range(1, n+1):
        k.append(raw[r]-sum(comb(r-1, j-1)*k[j]*raw[r-j] for j in range(1, r)))
        agg.append(sum(comb(r-1, j-1)*(1536+4608*2**j)*k[j]*agg[r-j] for j in range(1, r+1)))
    assert agg == images.reference()
    for bits, t, order in [(64, 1029572, 88),(170, 1097544, 192)]:
        actual = F(1009,1000)*(F(10001,10000)*F(agg[order],64**order)
                                + F(1833216**order, 2**(4095-16*order)))
        assert (t-926465)**order <= actual*2**bits < (t-926464)**order
    print('cumulants agree through order', n, 'and both stated thresholds are tight at their orders')


def grid():
    counts = [1]
    for weight in [1]*32+[2]*96:
        old = counts
        counts = [0]*(len(old)+64*weight)
        for j, c in Counter(weight*x*x for x in range(-8,8)).items():
            for i, v in enumerate(old):
                counts[i+j] += v*c
    assert counts == columns.grid_counts()
    costs = [int(s.split()[1]) for s in Path("levels.txt").read_text().splitlines()]
    last = last_delta = 0
    for e in range(142501):
        value = columns.ceiling_at(50*e, 50)
        assert value >= 50*costs[(e+49)//50]
        if e:
            assert value-last >= last_delta
            last_delta = value-last
        last = value
    for m in range(6):
        for e in (0, 30000, 51500-4816*m, 125611, 172032):
            z = (6-m)*51500+6*(e+4816*m-51500)
            v = columns.residual(51500,m,e)
            u = columns.ceiling_at(z*50, 50*(6-m))
            assert (v-1)*50 < u <= v*50
    for tilt, n in product([12,19,22],[0,1,2,3,65,330,513]):
        b = 1+F(tilt,10**10)
        assert columns.dyadic(b,n,False) <= b**n <= columns.dyadic(b,n,True)
    print('direct cell polynomial, convex cover at all 142501 energies, fractional inputs and directed powers agree')


def factors():
    def check(vals, table):
        for (a,b), bound in table.items():
            coeff = 0
            for v in vals:
                linear = sum(v)
                prod = v[0]*v[-1]
                terms = [1, linear, prod]
                coeff += terms[a]*terms[b]
            assert abs(coeff)/len(vals) <= float(bound)+1e-11
    for j in range(1,32):
        a = F(0) if j%2==0 else (F(16,25) if j in [1,31] else F(11,50))
        single, pair = digits.terms(a,j==16)
        f = lambda x: cos(2*pi*j*x/32)
        v = range(-8,8)
        check([(f(x),) for x in v],single)
        check([(f(x+y),f(x-y)) for x,y in product(v,repeat=2)], pair)
    print('numerical diagnostic, singleton and pair polynomials at all 31 frequencies')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    assert len(law.physical_row()) == 10
    adaptive()
    raw_moments()
    grid()
    factors()

"""A convex price for the unobserved T2 contribution to L3 rejection."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys
from law import Q, ROOT

sys.path.insert(0, str(ROOT/'reference'))
from prices import square_cdf

SCALE = 512*10**9
CENTER = 4816
WEIGHT = 6
CELLS = 1008
PARTS = 23
DYAD = 2**160
DENSITY = F(Q, Q-99*1280)
TRANSFER = F(1009, 1000)
RANK = F(1, 2**91)
TABLE = 'c1e0a437cce851c1510ad1392ef4205f3b05ada984292d7d139f06e6d127d071'
PLANS = [(46000, 25, 600), (47500, 25, 500), (49000, 20, 330),
         (50000, 20, 200), (51000, 20, 80), (51500, 19, 20)]


def layout():
    groups = [10]*9+[3]*8+[2]*6
    assert sum(groups)*8 == CELLS and len(groups) == PARTS
    addr = [(3312+i) % 512 for i in range(2400)]
    assert max(addr.count(j) for j in range(512)) == 5 < WEIGHT
    assert (F(2**32, Q)**1280) <= DENSITY


@cache
def cover():
    path = Path("levels.txt")
    assert sha256(path.read_bytes()).hexdigest() == TABLE
    pairs = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    bound = [0]
    slope = 0
    for index, (energy, actual) in enumerate(pairs):
        assert energy == index*50
        if index:
            slope = max(slope, actual-bound[-1])
            bound.append(bound[-1]+slope)
        assert 0 <= actual <= bound[-1]
    assert pairs[-1] == (142500, SCALE)
    assert all(b-a <= c-b for a,b,c in zip(bound,bound[1:],bound[2:]))
    assert all(x[1] <= y[1] for x,y in zip(pairs, pairs[1:]))
    return bound


def ceiling_at(energy, mult=1):
    points = cover()
    i, rem = divmod(energy+mult*50, mult*50)
    if i < 0:
        return 0
    j = min(i, len(points)-2)
    slope = points[j+1]-points[j]
    return mult*(points[j]+(i-j)*slope)+(rem*slope+49)//50


def residual(center, count, energy):
    assert 0 <= count <= 5 and 0 <= energy
    mult = WEIGHT-count
    x = energy+count*CENTER
    return ceiling_at(mult*center+WEIGHT*(x-center), mult)


def dyadic(base, exponent, round_up):
    def rounded(x):
        return (x + int(round_up)*(DYAD-1))//DYAD
    product = DYAD
    assert base >= 1 and exponent >= 0
    x = ceil(base*DYAD) if round_up else int(base*DYAD)
    while exponent:
        if exponent & 1:
            product = rounded(product*x)
        exponent //= 2
        if exponent:
            x = rounded(x*x)
    return F(product, DYAD)


@cache
def grid_counts():
    cdf = square_cdf(1)
    out = [cdf[0]] + [b-a for a,b in zip(cdf,cdf[1:])]
    assert len(out)==14337 and sum(out)==2**512
    assert sum(i*n for i,n in enumerate(out)) == CENTER*2**512
    return out


@cache
def grid_moment(center, tilt):
    base = 1+F(tilt, 10**10)
    upper = sum(n*int(DYAD*dyadic(base, ceiling_at(center+WEIGHT*(e-CENTER)), True))
                for e,n in enumerate(grid_counts()) if n)
    return F((upper + 2**512-1)//2**512, DYAD)


def bits_of(bad):
    exponent = bad.denominator.bit_length()-bad.numerator.bit_length()
    if bad*2**exponent >= 1:
        exponent -= 1
    assert bad*2**exponent < 1 <= bad*2**(exponent+1)
    return exponent


def test(center, tilt, lower_pass):
    ceiling = int(SCALE*(1-lower_pass))
    base = 1+F(tilt, 10**10)
    allowance = (512*WEIGHT-CELLS)*ceiling_at(center)
    assert center % 50 == 0
    edge = WEIGHT*ceiling-allowance
    assert 0 < edge
    mgf = grid_moment(center, tilt)
    threshold = dyadic(base, edge, False)
    risk_power = (DENSITY*TRANSFER)**PARTS * mgf**CELLS / threshold
    selected = bits_of(risk_power)//PARTS
    price = RANK+F(1, 2**selected)
    missed = (1-lower_pass)**4096
    assert price+missed < 1
    return (center, tilt, lower_pass, edge, selected, bits_of(price),
            bits_of(missed), bits_of(price+missed))


def report():
    layout()
    print("center tilt pass_floor cells_budget moment_bits prefix_bits retry_bits joint_bits")
    for r,v,p in PLANS:
        print(*test(r, v, F(p, 1000)))
    print("uniform exterior prices by designated count at center 51500")
    print([residual(51500, m, 51500-m*CENTER) for m in range(6)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()

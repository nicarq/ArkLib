from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "mixed"))
from moments import EPSILON, RADIUS, compose, kind, repeat, root_up, scaled, segments

ORDER = 38
SHIFT = 150000


def mean(v):
    s, r = divmod(sum(v), len(v))
    assert r == 0
    return s


@cache
def site(residue):
    values = [d*d-22+d%2 for d in range(-8, 8) if d%4 == residue]
    assert len(values) == 4
    return tuple(mean([x**k for x in values]) for k in range(ORDER+1))


@cache
def pair(even, odd, offset):
    return compose(repeat(site(offset), even), repeat(site(offset+1), odd))


def lane(a, b, c, d):
    assert a+b+c+d == 16 and min(a, b, c, d) >= 0
    first = compose(pair(a, b, 0), pair(c, d, 2))
    second = compose(pair(c, d, 0), pair(a, b, 2))
    return tuple(map(mean, zip(first, second)))


@cache
def packed():
    laws = [lane(a, b, c, 16-a-b-c) for a in range(17) for b in range(17-a)
            for c in range(17-a-b)]
    assert len(laws) == comb(19, 3) == 969
    assert all(v[:2] == (1, 0) for v in laws)
    largest = tuple(max(map(abs, column)) for column in zip(*laws))
    moments = compose(repeat(largest, 2), repeat(scaled(largest, 2), 6))
    smallest = 26*min(v[2] for v in laws)
    assert (smallest, moments[2]) == (139776, 199680)
    return moments, smallest


def centered(a, b):
    assert a > 0 and b > 0
    m, smallest = packed()
    offset = b*SHIFT
    radius = ceil(F(a*a, 4*b))+offset
    powers = [1, b*max(SHIFT-smallest, m[2]-SHIFT)]
    for k in range(2, 11):
        raw = sum(comb(k, j)*a**(k-j)*b**j*m[k+j] for j in range(k+1))
        powers.append(raw+radius**k)
    return tuple(powers), offset, a*RADIUS+b*RADIUS**2+offset


def total(linear, curvature):
    types = Counter((len(g), sum(kind(3*j%512) for j in g)) for _, g in segments())
    x, dx, rx = centered(linear[0], curvature[0])
    y, dy, ry = centered(linear[1], curvature[1])
    bias = norm = 0
    for (n, w), count in types.items():
        budget = compose(repeat(x, n-w), repeat(y, w))[10]
        budget += EPSILON*((n-w)*rx+w*ry)**10
        norm += count*root_up(budget, 10)
        bias += count*((n-w)*dx+w*dy)
    return bias, norm


def low_risk(linear, curvature, allowance, cutoff):
    bias, norm = total(linear, curvature)
    assert allowance > bias and cutoff > 0
    single = (packed()[0][ORDER]+EPSILON*RADIUS**ORDER)/cutoff**ORDER
    return F(norm, allowance-bias)**10, 1024*single

"""Rational bounds under erasures, with exact convolution on the independent digit grid."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"sharedtail"))
from interior import interior, lanes, prior, SLOPES
from layout import BITS, layout, product_bound, q, Q

PPB = 10**9
CUT = 150000
VAR = 3**2*80*416*1513//4
BAD = F(12*9**2, Q)
ROWS = tuple(range(66, 96))
SIZES = tuple(len(interior(r)) for r in ROWS)
GAP = 3997000-1500000-CUT


def check_layout():
    assert q == 2**32-99 and Q == q**4 and prior.START == F(251, 250)
    assert 2*30**2 < q and lanes(14) == [3]*10 and SLOPES[3] == 3
    assert Counter(SIZES) == {22: 19, 23: 11}
    assert len(set().union(*(interior(r) for r in ROWS))) == sum(SIZES) == 671
    product_bound()
    for r in ROWS:
        table = layout(r, True)
        for j in interior(r):
            for t in range(8):
                actual = [v for h, v in table[t].items() if
                          0 <= r*256+h-16768-11*j < 11]
                assert sorted(actual) == sorted(BITS)
    print("interior sizes", sorted(Counter(SIZES).items()), "millibits per image", 16*sum(BITS))


def majorant(x):
    return (x**4-6*VAR*x**2+3*VAR**2)**2


def envelope(x):
    return (x**4+6*VAR*x**2+3*VAR**2)**2


def combine(x, y):
    return [sum(comb(k, i)*x[i]*y[k-i] for i in range(k+1)) for k in range(9)]


def grid():
    moments = [F(1)]+[F(0)]*8
    for w, count in ((3, 80*32), (6, 80*96)):
        atom = [sum((w*(d*d-F(43, 2)))**k for d in range(-8, 8))/16 for k in range(9)]
        while count:
            if count % 2:
                moments = combine(moments, atom)
            atom = combine(atom, atom)
            count //= 2
    assert moments[1] == 0 and moments[2] == VAR
    assert moments[8] == 17298326473145719548137563479216480
    assert CUT**2 >= 6*VAR
    return (moments[8]-12*VAR*moments[6]+42*VAR**2*moments[4]
            -36*VAR**3*moments[2]+9*VAR**4)


L = envelope(3*80*224*1200)
M = envelope(3*80*224*43)
DEN = majorant(CUT)
BASE = F(q, q-99*1280)*grid()
HASH = F(L, q**256)


def mass(millibits):
    return F(1, 1 << max(0, millibits//1000))


@cache
def gamma(kept):
    total = 16*sum(BITS)*kept
    worst = max(BITS)
    red = comb(12, 2)*9**4*mass(total-worst*1024)
    for a in range(3, 7):
        rows, cols = 2**a, 2**(12-a)
        exposed = 2*(rows+cols-1)
        red += comb(12, a)*rows*cols*mass(total-worst*exposed)
    return 128*(BAD+F(110, Q)+(Q-1)*mass(total)+12*red)


def price(cost):
    return ceil(PPB*prior.START*cost)


def single(kept):
    return price(BAD+(BASE+HASH+(M+L)*gamma(kept))/DEN)


def rows_needed(distance):
    assert 0 < distance <= sum(SIZES)
    s = 0
    for h, n in enumerate(sorted(SIZES, reverse=True), 1):
        s += n
        if s >= distance:
            return h
    raise AssertionError("unreachable support")


def many(kept, h, power):
    assert 0 < h <= len(SIZES) and power >= 0
    assert all(0 < a <= b for a, b in zip(kept, SIZES, strict=True))
    cutoff = F(1, 2**power)
    small = (M+L)*sum(map(gamma, SIZES))
    large = sum(map(gamma, kept))/cutoff
    return price(BAD+large+(BASE+HASH+small+3*L*cutoff**h)/DEN)


def dense(d, power=5):
    count = sum(SIZES)-2*d
    size, extra = divmod(count, len(SIZES))
    largest = sorted(range(len(SIZES)), key=SIZES.__getitem__, reverse=True)[:extra]
    kept = [size+int(i in largest) for i in range(len(SIZES))]
    h = rows_needed(sum(SIZES)-d+1)
    return h, many(kept, h, power)


def report():
    check_layout()
    print("variance", VAR, "grid polynomial mean", grid(), "denominator", DEN)
    print("zero score", -3*80*4816, "residual threshold", GAP)
    print("reference upper ppb", price(BASE/DEN))
    assert price(BASE/DEN+F(12, Q)+F(1, q**2048)) == 17
    print("one row: retained images, reached joint upper ppb")
    for n in range(16, 24):
        print(n, single(n))
    assert single(17) == 281 and all(single(n) == 17 for n in range(18, 24))
    print("30 rows: kept each, minimum supporting rows, cutoff exponent, reached joint upper ppb")
    for n, h, power in ((13, 24, 5), (14, 8, 13), (15, 4, 26), (16, 3, 35), (17, 2, 52)):
        print(n, h, power, many([n]*30, h, power))
    print("dense: d, supporting rows, reached joint upper ppb")
    for d in (20, 70, 100, 120, 125, 130, 135, 140, 141):
        print(d, *dense(d))
    assert dense(140) == (24, 20)
    assert dense(141)[1] > 68
    print("rank-independent residual threshold", GAP, "additional ppb", price(BASE/DEN)+26)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

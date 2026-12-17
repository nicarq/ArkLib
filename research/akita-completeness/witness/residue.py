"""Per-source characteristic function bounds via an orbit of the outer filter."""
import json
import sys
from fractions import Fraction as F
from math import ceil, isqrt, prod

from history import (HERE, ALPHA, DELTA, D, B, W, QUANT, levels, sample_source,
                     checks, negashift, require, upper_sqrt)

sys.path.insert(0, str(HERE.parent))
from tables import SCALE, build, direct_check

K = 8
HALF = B//2
MU = F(B*B+2,12)
NONPARITY = HALF**2 - MU - F(1,2)
ERROR = ceil(QUANT*2*DELTA)
TABLE, EPS = build(D)
COS = [min(SCALE,abs(x)+EPS) for x in TABLE[0][::2*D//B]]
WEIGHTS = [[COS[(a*k)%B] for a in range(HALF)] for k in range(1,HALF)]
DEN = (SCALE*D)**W


def shell(v):
    freq = [0]*HALF
    for a in v:
        freq[a%HALF] += 1
    require(sum(freq)==D,"shell dimension")
    return [min(QUANT,(QUANT * sum(map(int.__mul__,row,freq))**W+DEN-1)//DEN) for row in WEIGHTS]


def orbit(v):
    if not any(v):
        return [QUANT]*(HALF-1)
    mu = shell(v)
    gram = [0]*(HALF-1)
    for j in range(K):
        y = negashift(v,j)
        mult = (K-j)*(1 if j == 0 else 2)
        minus = shell([a-b for a,b in zip(v,y,strict=True)])
        plus = shell([a+b for a,b in zip(v,y,strict=True)])
        for i in range(HALF-1):
            gram[i] += mult*(minus[i]+plus[i])
    scale = 2*K*K*ALPHA.numerator
    return [min(QUANT, a + ERROR + 1 + isqrt(
        (ALPHA.denominator-ALPHA.numerator)*b*QUANT//scale)) for a,b in zip(mu,gram,strict=True)]


def response_bounds(blocks):
    rates = []
    for ring in zip(*blocks,strict=True):
        per_challenge = [orbit(v) for v in ring]
        rates.append(F(max(prod(col) for col in zip(*per_challenge,strict=True)),QUANT**len(blocks)))
    return rates


def selected_digits(level,rates,p):
    require(0<p<=1 and len(rates)==level.positions, "selection or shape")
    eps = max(rates)
    weight = level.n*7//4
    unselected = MU + F(1,2) + NONPARITY*eps
    low = min(F(HALF**2),unselected/p)
    packed_low = low*weight
    packed_high = (upper_sqrt(2*level.cap) + upper_sqrt(packed_low))**2 / B**2
    return dict(worst_nonparity_fourier_upper=str(F(ceil(eps*QUANT),QUANT)),
                fresh_low_per_scalar_upper=str(F(ceil(unselected*QUANT),QUANT)),
                selected_low_per_scalar_upper=str(F(ceil(low*QUANT),QUANT)),
                conditional_packed_low_upper=ceil(packed_low),
                conditional_packed_high_upper=ceil(packed_high),
                conditional_packed_digits_upper=ceil(packed_low+packed_high))


def run():
    require(__debug__, "no Python optimization")
    direct_check(D,TABLE,EPS)
    require(len(COS)==B and EPS<=4, "trig")
    ll = levels()
    out = {}
    for level,h,t in zip(ll[:2],[16,33],[F(27,26),F(46,45)],strict=True):
        blocks,info = checks(level,sample_source(level,h),t)
        rates = response_bounds(blocks)
        out[level.name] = selected_digits(level,rates,F(info['probability_lower']))
    return out


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))

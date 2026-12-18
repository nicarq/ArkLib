"""Outward rational bounds for L4 exhaustion under independent ideal attempts."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, isqrt
from pathlib import Path
import json
import sys
from encoding import ALPHA, LAMBDA, encoding

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'extension'))
from bounds import B as ATTEMPTS, S, geometry, sampler

LIMIT = S // 31
DELTA = F(91, 100000)
GATE = F(9927, 10000)
K = 1 + (1/LAMBDA - 1)/ALPHA
DIAG = 2 * F(31*30, 128*127) / (ALPHA*LAMBDA**2)
KURT = 23


def prerequisites():
    assert geometry() == [5904, 1972]
    assert sampler()['failure_bits'] >= 79
    assert ATTEMPTS == 4096 and S == 776026197 and S-31*LIMIT == 4
    r = json.loads((ROOT/'results/bounds.json').read_text())['128']['rational']
    assert F(r['alpha']) >= ALPHA
    assert 64 * F(r['one_frequency']) / ALPHA <= DELTA
    assert (1-DELTA)**8 * (1-F(1, 2**79)) >= GATE
    assert F(3*31*30, 128*127) <= LAMBDA
    assert 3 <= K and 2 <= DIAG and K*(1+DIAG/2) < KURT
    schedule = (ROOT/'refs/schedule-catalog.tsv').read_text().splitlines()[93].split('\t')
    assert schedule[:2] == ['fp32_dense', 'final=30:1;precommitted='] and schedule[5] == '73231'
    cuts = list(combinations(range(8), 4))
    assert len(cuts) == 70
    for i, j in combinations(range(8), 2):
        assert sum((i in cut) != (j in cut) for cut in cuts) == 40


def lower_root(x):
    assert x >= 0
    return F(isqrt(int(x * 2**96)), 2**48)


def energy_pass(energy, diag=None, cross=None):
    gap = S - 31*energy
    options = {'mean': max(F(0), F(gap, S)), 'orbit': F(1, 512) if gap >= 0 else F(0)}
    if diag is not None or cross is not None:
        assert diag >= 0 and cross >= 0
        v = LAMBDA**2 * (DIAG * diag + 2 * cross)
        if v == 0:
            options['constant'] = F(int(gap >= 0))
        else:
            if gap > 0:
                options['cantelli'] = gap**2 / (v + gap**2)
            ell = lower_root(8 * LAMBDA**2 * cross / (7 * KURT))
            options['cut'] = max(0, ell + gap)**2 / (4*(v + gap**2))
    winner = max(options, key=options.get)
    assert 0 <= options[winner] <= 1
    return winner, options[winner]


def price(energy, diag=None, cross=None):
    method, p = energy_pass(energy, diag, cross)
    passed = int(10**12 * GATE * max(0, p-encoding(energy)))
    loss = F(10**12 - passed, 10**12)**ATTEMPTS
    return dict(energy=energy, method=method, pass_lower_1e12=passed,
                exhaustion_upper_ppb=ceil(loss*10**9))


def envelope():
    err = F(149, 10**6)
    assert encoding(LIMIT) <= err
    rate = ATTEMPTS * GATE * (1-512*err) * F(31, S)
    assert rate >= F(150, 10**6)
    s = F(36, 10000)
    center = 25_029_000
    assert 31*center <= S * (1-err-s*s/GATE)
    assert ATTEMPTS * GATE * F(31, S)/(1-s) >= F(163, 10**6)
    worst = (1-GATE*(F(1, 512)-err))**ATTEMPTS
    assert worst < F(648, 10**6)
    assert price(LIMIT)['exhaustion_upper_ppb'] < 646_000
    return dict(limit=LIMIT, coarse_ppb=ceil(worst*10**9),
                orbit_slope_per_million=int(rate*10**6), second_center=center)


def high_region():
    ratio, shift = F(1, 4), F(15, 1000)
    v = LAMBDA**2 * (DIAG*ratio + 2)
    ell = lower_root(8 * LAMBDA**2 / (7 * KURT))
    assert ell > shift
    p = (ell-shift)**2 / (4*(v+shift**2))
    cost = GATE * (p-encoding(26_000_000))
    assert 0 < cost < 1
    assert (1-cost)**ATTEMPTS < F(303, 10**6)
    return dict(pass_lower_ppm=int(10**6*cost), exhaustion_upper_ppb=ceil((1-cost)**ATTEMPTS*10**9))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('assertions required')
    prerequisites()
    print("inner-law fourth moment per million", ceil(10**6*K*(1+DIAG/2)))
    print("universal", envelope())
    print("correlated", high_region())
    for e in [24_900_000, 24_980_000, 25_000_000, LIMIT, LIMIT+1]:
        print(price(e))

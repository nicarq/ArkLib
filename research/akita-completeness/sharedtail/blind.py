"""Frequency bound without reading any designated output in the sufficient test."""
from fractions import Fraction as F
from functools import cache
from math import ceil

from trial_score import K, PPB, s
from score_tail import DENSITY, EXCEPTION, SCALE, exponential, groups, up_pow
from mixture import grid, half_grid, prior

PRICE_LIMIT = K/(prior.ALPHA+prior.BETA*s.RATIO)
STEP = 10000
SCALES = tuple(a*10**6 for a in (22, 28, 35, 44, 55, 69, 86, 108, 135, 169, 211, 264, 330, 413, 516, 645, 806, 1008, 1260, 1575, 1969))


@cache
def histogram(band, half):
    cutoff = 9000 if half else 7616
    counts = half_grid() if half else grid()
    prices = prior.rates(band)
    freq = {}
    for x, n in enumerate(counts):
        if n:
            value = prices[min(cutoff, x)]
            freq[value] = freq.get(value, 0)+n
    mass = sum(freq.values())
    assert mass == 16**(64 if half else 128)
    mean = -(-sum(p*n for p, n in freq.items())//mass)
    bins = {}
    for p, n in freq.items():
        delta = -((mean-p)//STEP)*STEP
        assert p-mean <= delta < p-mean+STEP
        bins[delta] = bins.get(delta, 0)+n
    return bins, mass, mean


@cache
def cell(band, half, scale):
    bins, mass, _ = histogram(band, half)
    bases = (exponential(STEP, scale), exponential(-STEP, scale))
    value = sum(n*up_pow(bases[d < 0], abs(d)//STEP) for d, n in bins.items())
    return -(-value//mass)


@cache
def moment(half, choices, scale):
    def mgf(option):
        product = SCALE
        for band in option:
            rate = cell(band, half, scale)
            product = -(-product*up_pow(rate, 8)//SCALE)
        return product
    return max(SCALE, max(map(mgf, choices)))


@cache
def threshold(half, choices, risk):
    best = None
    for scale in SCALES:
        mgf = moment(half, choices, scale)
        def accepts(a):
            return mgf*exponential(-a, scale)*PPB <= risk*SCALE**2
        lo, hi = 0, 80*scale
        if not accepts(hi):
            continue
        while hi-lo > 1:
            mid = (hi+lo)//2
            if accepts(mid):
                hi = mid
            else:
                lo = mid
        assert accepts(hi)
        if best is None or hi < best[0]:
            best = hi, scale
    assert best is not None
    return best


def report():
    assert s.RATIO == prior.TRANSFER/s.TRIAL
    cut = 1056*F(sum(grid()[7617:]), 16**128)+128*F(sum(half_grid()[9001:]), 16**64)
    print("threshold, rounded down", PRICE_LIMIT//1, "cutoff ppb", ceil(PPB*cut*DENSITY))
    for i in range(4):
        print("band", i, "whole and doubled half means", *(histogram(i, h)[2] for h in (False, True)))
    print("reference ppb, allowed budget, total scale, joint miss upper ppb")
    for risk in (5, 50, 500, 950, 5000, 10000, 100000, 1000000, 10000000,
                 50000000, 100000000, 250000000, 500000000, 750000000):
        pairs = [threshold(g.kind == "half", g.options, risk) for g in groups()]
        gap, total = map(sum, zip(*pairs))
        price = (PRICE_LIMIT-gap)//1
        assert price+gap < PRICE_LIMIT
        print(risk, price, total, ceil(DENSITY*(risk+PPB*cut)+PPB*EXCEPTION), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

"""Exponential comparison of the separately controlled image groups with integer rounding."""
from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from trial_score import PPB, R, SLOPES, s
from mixture import parts, prior

DENSITY = prior.START*prior.DENSITY
EXCEPTION = F(1, 2**75)
SCALE = 2**120
POWER = 32


def up_pow(a, n):
    value = SCALE
    while n:
        if n % 2:
            value = -(-value*a//SCALE)
        a = -(-a*a//SCALE)
        n //= 2
    return value


def exponential(num, den):
    base = den*(1 << POWER)
    assert den > 0 and num < base
    return up_pow(-(-SCALE*base//(base-num)), 1 << POWER)


@cache
def atom(multiplier, sigma):
    return -(-sum(exponential(multiplier*(2*d*d-43), 2*sigma)
                  for d in range(-8, 8))//16)


def sigma_of(part):
    times = 2 if part.kind == "half" else 1
    var = 8*416*1513*times*max(sum(SLOPES[i]**2 for i in choice)
                               for choice in part.options)//4
    return 1+isqrt(var)


@cache
def bound(part, theta):
    half = part.kind == "half"
    sigma = sigma_of(part)
    def mgf(choice):
        value = SCALE
        for band in choice:
            for weight, n in ((1, 32), (2, 96)):
                unit = atom(theta*weight*SLOPES[band]*(1+half), sigma)
                value = -(-value*up_pow(unit, 8*n//(1+half))//SCALE)
        return value
    return max(SCALE, max(map(mgf, part.options)))


def groups():
    active = tuple(g for g in parts() if g.kind != "residual")
    assert sum(len(g.options[0]) for g in active if g.kind == "whole") == 132
    assert sum(g.kind == "half" for g in active) == 8
    assert len(active) == 31
    return active


@cache
def weighted(theta):
    return F(sum(sigma_of(g)*bound(g, theta) for g in groups()), SCALE)


def report():
    sigma = sum(map(sigma_of, groups()))
    assert DENSITY == F(251, 250)*F(2**32-99, 2**32-99-99*1280)
    assert 140*DENSITY*F(1, 16**512) < EXCEPTION/2
    print("sum of group scales ppb", sigma)
    print("gap ppb, residual threshold ppb, exponent, upper bound in parts per billion")
    for gap in [100000, 200000, 300000, 400000, 500000, 600000, 750000,
                800000, 900000, 1000000, 1100000, 1200000, 1250000, 1300000, 1500000]:
        value, exponent = min((DENSITY*weighted(t)*exponential(-t*gap, sigma)/(SCALE*sigma)
                               + EXCEPTION, t) for t in range(1, 9))
        print(gap, R-gap, exponent, min(PPB, ceil(PPB*value)))
    reserve = 4*sigma
    floor_loss = weighted(-4)*F(exponential(-16, 1), 4*SCALE)
    basis = PPB*(s.T**4096+EXCEPTION)+DENSITY*(reserve+floor_loss)
    print("floor ppb", reserve, "lower tail ppb", ceil(floor_loss))
    print("fixed ppb", ceil(basis), "remaining ppb", 4000000-ceil(basis))
    print("unshifted residual at full mass ppb", 4000000-ceil(basis)+reserve)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

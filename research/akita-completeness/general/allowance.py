"""Exact cost of the degree-twelve comparison for L3 on the direct fp32 schedule."""
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "collective"))
import mixture as ref

PPB = 10**9
Q = 2**32 - 99
TRANSFER = ref.prior.START
DENSITY = F(Q, Q - 99*128)
CORRECTION = (-1330, -1007, 4092, 816, -1418, -98, 100)


def product(a, b):
    result = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


def monic(*roots):
    coeff = (1,)
    for r in roots:
        coeff = product(coeff, (-r, 1))
    return coeff


CUBIC = monic(F(-19, 200), F(1, 10), F(43, 200))
SQUARE = product(CUBIC, CUBIC)
ERROR = product(CORRECTION, CORRECTION)


def evaluate(coeff, x):
    result = 0
    for a in reversed(coeff):
        result = result*x + a
    return result


def scaled(coeff, x):
    return sum(a*x**k*400**(12-k) for k, a in enumerate(coeff))


def mean(coeff, moments):
    assert len(coeff) <= len(moments)
    return sum(a*moments[i] for i, a in enumerate(coeff))


def double(moments):
    return tuple(sum(comb(k, j)*moments[j]*moments[k-j] for j in range(k+1))
                 for k in range(len(moments)))


@cache
def normalized_moments():
    grid = ref.grid()
    count = sum(grid)
    moments = tuple(F(sum(n*(j-4816)**k for j, n in enumerate(grid)), count*400**k)
                    for k in range(13))
    assert moments[:3] == (1, 0, F(157352, 400**2))
    return moments


def image_moments(coeff, degree, distribution):
    terms, power = [], (1,)
    for _ in range(degree+1):
        terms.append(mean(power, distribution))
        power = product(power, coeff)
    return double(double(double(terms)))


@cache
def polynomials(band):
    a = list(ref.COEFFICIENTS[band])
    a[0] -= 1000*ref.plane("residual", band)[0]
    d, e = a[3:]
    gap = product(monic(1, 1, 5), (d+7*e, e))
    b = tuple(v-u for v, u in zip(a, gap, strict=True))
    assert b[3:] == (0, 0)
    ratios = []
    for energy in range(14337):
        x = energy-4816
        delta = scaled(gap, x)
        loss = scaled(ERROR, x)
        assert loss == (scaled(CORRECTION, x)//400**6)**2
        if delta > 0:
            assert x > 2000 and loss > 0
            ratios.append((F(delta, loss), energy))
    factor, pivot = max(ratios)
    return tuple(a), b[:3], factor, pivot


@cache
def moments(band, distribution):
    a, b, coefficient, _ = polynomials(band)
    return (image_moments(a, 2, distribution), image_moments(b, 6, distribution),
            8*coefficient*mean(ERROR, distribution))


def base(first, second):
    return ref.P + ref.C*(first + F(4, 3)*second)


def score(group, weight, placement):
    h = ref.H/weight
    if group.kind != "residual":
        z = ref.group(group.kind, placement)
        return base(h*z[1], h**2*z[2]) + F(5, 2)*h**8*z[8]
    band, = placement
    return image_score(band, weight, normalized_moments())


def image_score(band, weight, distribution):
    h = ref.H/weight
    v, u, loss = moments(band, distribution)
    t = h/1000
    high = mean(SQUARE, [a*t**i for i, a in enumerate(u)])
    assert high >= 0 and loss >= 0
    price = base(v[1]*t, v[2]*t**2) + F(9, 5)*high + 7*t*loss
    assert price >= ref.P + F(9, 5)*SQUARE[0]
    return price


def norm(band, weight):
    a, b, coefficient, _ = polynomials(band)
    scale = 8*ref.H/(1000*weight)
    v, u = scale*mass_at(a, 672), scale*mass_at(b, 672)
    return base(v, v**2) + F(9, 5)*mass_at(SQUARE, u) + 7*scale*coefficient*mass_at(ERROR, 672)


def mass_at(coeff, x):
    return evaluate(tuple(map(abs, coeff)), x)


def report():
    assert ref.GAP == 204361600000 and ref.inventory() <= ref.BUDGET
    assert ref.P >= ref.C/5 and 0 < ref.C <= F(13, 2000)
    assert TRANSFER == F(251, 250) and ref.prior.TRANSFER == F(200, 199)
    assert ref.prior.BETA == F(37, 25000)
    assert F(224*1200, 400) == 672
    for i in range(4):
        _, _, factor, pivot = polynomials(i)
        print("band", i, "tight energy", pivot, "correction", factor)
    known = residual = spectral = 0
    count = repeated = 0
    for group, weight in ref.weights().items():
        price = weight*max(score(group, weight, lanes) for lanes in group.options)
        if group.kind != "residual":
            known += price
            continue
        count += 1
        residual += price
        spectral = max(spectral, *(norm(i, weight) for i, in group.options))
        if group.block == 14:
            assert group.options == ((3,),)
            repeated += 1
    assert (count, repeated) == (160, 10)
    fixed = ref.THRESHOLD**4096 + F(1, 2**76) + TRANSFER*ref.prior.DENSITY*known
    comparable = TRANSFER*DENSITY*residual
    reference = ceil(PPB*(fixed+comparable))
    print("known groups, rank reserve and retry ppb", ceil(PPB*fixed))
    print("160 image reference ppb", ceil(PPB*comparable))
    print("joint reference ppb", reference)
    room = 4_000_000-reference
    assert room > 0
    print("remaining ppb", room)
    rate = 7*ref.BETA*PPB/ref.GAP
    raw = 7*TRANSFER*ref.prior.TRANSFER*ref.SCALE/ref.GAP
    print("moment ppb per billion", ceil(PPB*rate))
    print("raw coefficient", raw)
    print("raw sufficient ppb", int(room/raw))
    print("spectral ceiling power of two", ceil(spectral).bit_length())
    print("power of two bias sufficient for 1 ppb", ceil(spectral*TRANSFER*PPB).bit_length())
    scale = 1 << ((ceil(spectral).bit_length()+128+3)//4)
    assert spectral*2**128 <= scale**4
    eps = 8*F(29*256, Q)**7 + F(23, Q**4)
    repeated_cost = 10*TRANSFER*scale*8*eps
    assert repeated_cost < F(1, 10**15)
    print("block 14 transfer correction below 10^-15")
    assert reference == 3941497 and room == 58503


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

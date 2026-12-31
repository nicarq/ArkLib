import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up, mag, up

assert __debug__
_PLUS, _MINUS, _BOTH = 1, 32, 1024
_TOTAL = 224 * MASS
_DIGITS = range(-8, 8)


@lru_cache(maxsize=8192)
def _pairs(a, b, d, p, m, k):
    if k < 0 or k > a + b + 2*d + p + m:
        return {}
    if p:
        base = a, b, d, p-1, m
        branches = ((0, _PLUS), (1, _BOTH))
    elif m:
        base = a, b, d, 0, m-1
        branches = ((0, _MINUS), (1, _BOTH))
    elif a:
        base = a-1, b, d, 0, 0
        branches = ((0, 0), (1, _PLUS))
    elif b:
        base = 0, b-1, d, 0, 0
        branches = ((0, 0), (1, _MINUS))
    elif d:
        base = 0, 0, d-1, 0, 0
        branches = ((0, 0), (1, _PLUS), (1, _MINUS), (2, _BOTH))
    else:
        return {0: 1}
    counts = {}
    for cost, shift in branches:
        for key, ways in _pairs(*base, k-cost).items():
            j = key + shift
            counts[j] = counts.get(j, 0) + ways
    return counts


def _shapes():
    layouts = Counter()
    for n, k, fixed, _ in CYL:
        for i in range(128):
            def status(j):
                t = (i-j) % 128
                return 2 if t < n else int(t in fixed)

            g = sum(status(j) == 2 for j in (*range(16), *range(64, 80)))
            pairs = Counter((status(j), status(64 + 16*(4-j//16) + j%16))
                            for j in range(16, 64))
            forced = pairs[1, 0]*_PLUS + pairs[0, 1]*_MINUS + pairs[1, 1]*_BOTH
            active = pairs[2, 0], pairs[0, 2], pairs[2, 2], pairs[1, 2], pairs[2, 1]
            layouts[g, forced, active, k] += 1 + (i % 4 != 0)
    counts = Counter()
    for (g, forced, active, k), weight in layouts.items():
        for r in range(min(k, g)+1):
            mult = weight * comb(g, r)
            for code, ways in _pairs(*active, k-r).items():
                counts[forced + code] += mult * ways
    _pairs.cache_clear()
    assert sum(counts.values()) == _TOTAL
    shapes = {}
    for code, count in counts.items():
        d, rest = divmod(code, _BOTH)
        b, a = divmod(rest, _MINUS)
        s = 31 - a - b - 2*d
        assert s >= 0
        shapes[s, a, b, d] = count
    return shapes


def _middle(y):
    return ((y + 136)//16 % 16 - 8)**2


def _low(y):
    return ((y+8) % 16 - 8)**2


def _reversal(shapes):
    radix = 2**400
    mod = radix**128 - 1
    mass = _TOTAL * 512**31
    assert mass < radix
    laws = [sum(radix**(sign*value(x, y) % 128) for x in _DIGITS for y in _DIGITS
                for sign in (-1, 1))
            for value in (lambda x, y: x, lambda x, y: x+y,
                          lambda x, y: y-x, lambda x, y: 2*x)]
    factors = [_powers(z, mod) for z in (*laws[:3], 512*laws[3])]

    def cyclic(x):
        return (x & mod) + (x >> mod.bit_length())

    total = 0
    for (s, a, b, d), count in shapes.items():
        left = cyclic(factors[0][s] * factors[1][a])
        right = cyclic(factors[2][b] * factors[3][d])
        total += count * cyclic(left * right)
    law = [total // radix**i % radix for i in range(128)]
    assert sum(law) == mass
    for price in (_low, _middle, lambda y: _low(y)+_middle(y)):
        peak = [max(price(y)+price(y+2*z) for y in range(256)) for z in range(128)]
        yield Q(sum(p*v for p, v in zip(peak, law, strict=True)), 2*mass)


def _powers(x, mod):
    result = [1]
    for _ in range(31):
        result.append(result[-1]*x % mod)
    return result


def _absolute(shapes, h):
    def mag(v):
        lo, hi = cos_range(h*v, 256)
        return max(-lo, hi)

    single = sum(mag(x) for x in _DIGITS) * 16
    plus = sum(mag(x+y) for x in _DIGITS for y in _DIGITS)
    minus = sum(mag(y-x) for x in _DIGITS for y in _DIGITS)
    both = sum(mag(x+y)*mag(y-x) for x in _DIGITS for y in _DIGITS) * 256
    powers = [[v**i for i in range(32)] for v in (single, plus, minus, both)]
    total = sum(count * powers[0][s] * powers[1][a] * powers[2][b] * powers[3][d]
                for (s, a, b, d), count in shapes.items())
    return up(P*total, _TOTAL*(256*P)**31)


def _bound(price, errors):
    coeff = {}
    upper = {}
    modulus = {}
    for h in range(1, 129):
        denom = 256 if h == 128 else 128
        lo = sum(price(y)*cos_range(h*y, 256)[0] for y in range(256))
        hi = sum(price(y)*cos_range(h*y, 256)[1] for y in range(256))
        sl = sum(price(y)*cos_range(64-h*y, 256)[0] for y in range(256))
        sh = sum(price(y)*cos_range(64-h*y, 256)[1] for y in range(256))
        modulus[h] = up(mag((lo, hi), (sl, sh)), denom)
        coeff[h] = up(max(-lo, hi), denom)
        upper[h] = up(hi, denom)
    assert sum(price(y) for y in range(256)) == 256*43//2
    near = [h for h in coeff if min(h, 128-h) in range(1, 8)]
    if price == _middle:
        assert upper[1] + sum(coeff[h] for h in near if h != 1) < 0
    else:
        near = []
    for h in near:
        for v in range(17):
            j = min(h, 128-h)
            assert 1 <= j <= 7 and (j+1)*v <= 128
    cost = Q(43, 2)
    common = Q(43, 2)
    for h, c in coeff.items():
        correction = Q(c*errors[h], P**2)
        common += Q(modulus[h]*errors[h], P**2)
        if h not in near:
            cost += correction
    return common, cost


def _check():
    shapes = _shapes()
    pair = tuple(_reversal(shapes))
    assert len(shapes) == 3128
    assert pair[0] == 43 and pair[2] == pair[0]+pair[1]
    assert Q(4797299745, 10**8) < pair[1] < Q(4797299746, 10**8)
    print(len(shapes), [float(x) for x in pair])
    errors = {h: _absolute(shapes, h) for h in range(1, 65)}
    errors.update({128-h: errors[h] for h in range(1, 64)})
    errors[128] = up(P, 2**25)
    for price in (_low, _middle):
        common, actual = _bound(price, errors)
        density = Q(2**32, 2**32-99)**128
        first = (Q(43, 2) + (actual-Q(43, 2))*density) / (1-Q(47198061, 10**10))
        assert common < (Q(41875208, 10**6) if price == _middle else Q(21500020, 10**6))
        assert actual < Q(21500020, 10**6)
        assert first < Q(21601977, 10**6)
        print(price.__name__, float(common), float(actual), float(first))
    density = Q(2**32, 2**32-99)**2048
    for excess, tilt, bits in ((1, 10, 19), (4, 12, 90), (7, 12, 168)):
        moment = 1 + Q(4, 100000*85) * (Q(exp_up(Q(tilt)), P)-1)
        tail = density * (moment * Q(exp_up(Q(-tilt*excess, 85)), P))**128
        assert tail < Q(1, 2**bits)
        print(43+excess, bits)
    assert Q(50) / (1-Q(47198061, 10**10)) < Q(50238, 1000)
    root = Q(1, 2**128) / (1-Q(32792826, 10**10))
    assert root + Q(1, 2**168) < Q(1, 2**127)


if __name__ == "__main__":
    _check()

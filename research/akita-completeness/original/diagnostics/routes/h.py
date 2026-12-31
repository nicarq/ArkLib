from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, product
from math import ceil, isqrt, prod

from b import _GRID, _Q, _ROWS, _laws, _majorant

assert __debug__
_UNIT = 10**12
_COSTS = (89, 546, 552, 555, 55, 24, 1234, 86)
_SCALE = 1 << 96
_BASE = 864
_TABLE = _majorant(11)


def _up(a, b):
    return -(-a // b)


@cache
def _exp(num, den):
    n = 1 << 32
    assert num < n * den
    value = _up(_SCALE * n * den, n * den - num)
    for _ in range(32):
        value = _up(value * value, _SCALE)
    return value


def _opening(weights, extra):
    if not weights:
        return ((extra, 1),)
    return tuple(Counter(
        extra + sum(a * b * b for a, b in zip(weights, digits, strict=True))
        for digits in product(range(-8, 8), repeat=4)
    ).items())


_EMPTY = _opening((), 0)
_REGULAR = _opening((56,) * 4, 0)
_SPECIAL = tuple(_opening((56, 56, 56, 28), 28 * d) for d in (64, 1, 0))
_CONSTANT = tuple(_opening((), 224 * d) for d in (64, 1, 0))


def _fixed():
    bins = Counter()
    for e, mass in enumerate(_laws(128)):
        bins[min(8100, 50 * _up(e, 50))] += mass
    return tuple(bins.items())


_BINS = _fixed()


@cache
def _moment(n, base, rate, joint, opening):
    total = 0
    for e, mass in _BINS:
        y = sum(m * _exp(rate * _TABLE[base + n * e + x], 8 * 50 * 10**9)
                for x, m in opening)
        total += mass * (y if joint else y**8)
    if joint:
        total = total**8
    divisor = 16**(1024 if joint else 128) * sum(m for _, m in opening)**8 * _SCALE**7
    density = _GRID**(128 + (4 if len(opening) > 1 else 0))
    return _up(total * density.numerator, divisor * density.denominator)


def _mixed(n, base, rate, joint, openings):
    a, b, c = (_moment(n, base, rate, joint, x) for x in openings)
    return isqrt(isqrt(isqrt(a * b * c**6))) + 1


def _tile(z, joint):
    rows = [i // 10 for i in range(300) if (30 + i) % 64 == z]
    n = sum(r in (12, 13) or 16 <= r < 29 for r in rows)
    others = len(rows) - n
    marginal = sum(230 <= i < 290 and i % 10 < 4 for i in range(300) if (30 + i) % 64 == z)
    count = n - marginal if joint else marginal
    if not count:
        return _SCALE, 0
    rate = {(2, 3, True): (12, 12), (2, 3, False): (24, 144), (2, 2, True): (36, 72),
            (3, 2, False): (48, 288), (3, 1, True): (144, 288)}[n, others, z < 30][joint]
    assert _BASE % (rate * n) == 0
    prices = dict(zip(_ROWS, _COSTS, strict=True))
    credits = sorted((prices[r] for r in rows if r in prices), reverse=True)
    total = 0
    for k, credit in enumerate(accumulate(credits, initial=0)):
        base = (others - k) * 14336 + 9300 * k + 224 * (10 <= z < 34)
        if z < 30:
            value = (_moment(n, base, rate, joint, _REGULAR)
                     + _mixed(n, base, rate, joint, _SPECIAL)
                     + _mixed(n, base, rate, joint, _CONSTANT))
        else:
            value = _moment(n, base, rate, joint, _EMPTY)
        total += _up(value * _exp(rate * credit, 1000), _SCALE)
    return total, count * _BASE // (n * rate)


def _tail(size, cap):
    return _GRID**size * F(sum(_laws(size)[cap + 1:]), 16**size)


def _check():
    loss = (F(1, 2**130) + F(30 * 16 * (8 * 9 + 9), _Q**4)
            + 150 * 8 * _tail(128, 8100)
            + 24 * 3 * 8 * _tail(128, 9300)
            + 8 * 12 * 2 * 8 * _tail(64, 4650))
    tiles = [_tile(z, joint) for z in range(64) for joint in (True, False)]
    weight = sum(w for _, w in tiles)
    numerator = prod(v**w for v, w in tiles)
    denominator = _SCALE**weight
    assert weight == 1218 and ceil(loss * _UNIT) == 43
    print("weight", weight, "loss in trillionths", ceil(loss * _UNIT))
    for cutoff in (700, 750, 800, 850, 900, 950, 975, 1000):
        exponent = _BASE * (64 * cutoff + 4 * sum(_COSTS))
        steps = 4096
        decay = _exp(-exponent, 1000 * steps)**steps
        bound = numerator * decay * _UNIT**weight
        divisor = denominator * _SCALE**steps
        lo, hi = 0, _UNIT
        assert hi**weight * divisor >= bound
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**weight * divisor >= bound:
                hi = mid
            else:
                lo = mid
        fresh = loss + F(hi, _UNIT)
        reached = ceil(fresh * _UNIT / F(992, 1000))
        if cutoff == 975:
            assert reached == 52446
        print(cutoff, hi, ceil(fresh * _UNIT), reached)


if __name__ == "__main__":
    _check()

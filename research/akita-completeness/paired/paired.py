from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import product
from math import isqrt

import numpy as np

RADIX = 16
Q = RADIX**8
GAP = 99
FIELD = Q - GAP
SIGMA = 983270775
STRIDE = RADIX**4
SIZE = 128
SCALE = 2**20
WRAPS = {(a, b, c) for a, b in product(range(2), repeat=2)
         for c in range(max(a, b), min(a, b)+2)}


@cache
def base_hits(radix, order, u, v, w):
    x = np.arange(radix, dtype=np.int16)
    diff = x - (x+u) % radix - (x+v) % radix + (x+w) % radix
    for _ in range(order):
        diff = np.stack([diff - np.roll(diff, i, axis=-1) for i in range(radix)])
    return tuple(map(int, (diff == 0).reshape(-1, radix).sum(axis=0)))


@lru_cache(maxsize=65536)
def cube_hits(radix, order, depth, u, v, w):
    hits = base_hits(radix, order, u % radix, v % radix, w % radix)
    if depth == 1:
        return sum(hits)
    return sum(n * cube_hits(radix, order, depth-1, (u+x)//radix,
                             (v+x)//radix, (w+x)//radix)
               for x, n in enumerate(hits) if n)


def ceil_root(x, order):
    for _ in range(order):
        x = 1 + isqrt(x-1) if x else 0
    return x


def wrap_options(a, b, high, carry):
    offsets = (0, a, b, a+b)
    breaks = sorted({0, high, *((-x-j) % high for x in offsets for j in (0, carry))})
    for left, right in zip(breaks, breaks[1:]):
        ranges = [range((left+x)//high, (left+x+carry)//high + 1) for x in offsets]
        options = []
        for r, s, t, u in product(*ranges):
            diffs = (s-r, t-r, u-r)
            if diffs in WRAPS:
                options.append(diffs)
        yield right-left, options


def primary(order, depth, h, k):
    low = RADIX**depth
    high = Q//low
    carry = (order+3)*(low + GAP-1)//low
    assert carry < high
    roots = {}
    scale, rem = divmod(SCALE**(2**order), low**(order+1))
    assert rem == 0
    total = 0
    for n, options in wrap_options(h//low, k//low, high, carry):
        for a, b, c in options:
            if (a, b, c) not in roots:
                hits = cube_hits(RADIX, order, depth, (h+GAP*a) % low,
                                 (k+GAP*b) % low, (h+k+GAP*c) % low)
                roots[a, b, c] = ceil_root(scale*hits, order)
        total += n * sum(roots[triple] for triple in options)**2
    bound = F(total, high*SCALE**2)**(2**(order-1))
    return min(1, bound * F(Q, FIELD)**(order+1))


def estimate(order, depth):
    assert SIGMA**2 % FIELD == FIELD-1
    diagonal = SIZE**4 - (SIZE*(SIZE-1))**2
    total, error, mass = F(0), 0, diagonal
    for u, v in product(range(1, SIZE), repeat=2):
        weight = 4*(SIZE-u)*(SIZE-v)
        total += weight * primary(order, depth, SIGMA*u % FIELD, SIGMA*STRIDE*v % FIELD)
        error += weight * (2**order * (u*(STRIDE+1)+v*STRIDE))**2
        mass += weight
    assert mass == SIZE**4
    cross = F(17, 16)*total + 17*F(error, FIELD**2)
    return (diagonal + cross) / mass


def report():
    for order, depth, words, choices, bits in ((2, 6, 512, 280, 138), (3, 5, 1024, 14, 148)):
        bound = estimate(order, depth)
        print("groups", order+2, "digits", depth, "positive differences", (SIZE-1)**2)
        print("moment upper", bound)
        assert bound**(words//2) * choices * 2**(bits * 2**(order+1)) < 1
        print(words, "words,", choices, "choices, mean absolute bias below 2^-"+str(bits))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

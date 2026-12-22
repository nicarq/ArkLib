from collections import Counter
from functools import cache
from math import comb, isqrt

from colex import MASS, PARTS

SCALE = 2**74
PERIOD = 1024
TILT = 2000
GRID = 256
PENALTY = 42
ANGLES = tuple(range(PERIOD // 4 + 1))
MAGNITUDES = tuple(range(17))
TOTAL = 32 + 2 * 48


def ceildiv(a, b):
    return -(-a // b)


def power(x, n):
    assert x >= 0 and n >= 0
    y = SCALE
    while n:
        if n % 2:
            y = ceildiv(x * y, SCALE)
        n //= 2
        if n:
            x = ceildiv(x * x, SCALE)
    return y


def upper_root(a, b):
    assert a >= 0 and b > 0
    return isqrt((a - 1) // b) + 1 if a else 0


@cache
def cosine(i):
    if i < 0 or i >= PERIOD:
        return cosine(i % PERIOD)
    if i > PERIOD // 2:
        return cosine(PERIOD - i)
    if i > PERIOD // 4:
        lo, hi = cosine(PERIOD // 2 - i)
        return -hi, -lo
    if i == 0:
        return SCALE, SCALE
    if i == PERIOD // 4:
        return 0, 0
    a, b = cosine(2 * i)
    lo = isqrt((SCALE + a) * SCALE // 2)
    hi = upper_root((SCALE + b) * SCALE, 2)
    assert 0 <= lo <= hi <= SCALE
    return lo, hi


@cache
def frequencies(t):
    a, b = TILT + t, TILT
    return tuple(
        ((a ** (4 * j) + b ** (4 * j)) * SCALE, 2 * (a * b) ** (2 * j))
        for j in MAGNITUDES
    )


def factors(t, k):
    result = []
    for j, (p, q) in enumerate(frequencies(t)):
        _, u = cosine(2 * k * j)
        result.append(upper_root((p + q * u) * SCALE, 2 * q))
    assert result[0] == SCALE
    return result


def kernel(t, k):
    a, b = TILT + t, TILT
    x, y = cosine(k)
    u, v = cosine(33 * k)
    r = (a**66 + b**66) * SCALE
    s = 2 * (a * b) ** 33
    p = (a * a + b * b) * SCALE
    h = 2 * a * b
    m = a**64
    return upper_root((r + s * v) * SCALE**2, (p - h * y) * m) + upper_root(
        (r - s * u) * SCALE**2, (p + h * x) * m
    )


def pair_law():
    d = range(-8, 8)
    singles = Counter(abs(x) for x in d)
    pairs = Counter(tuple(sorted((abs(x + y), abs(x - y)))) for x in d for y in d)
    assert sum(singles.values()) == 16 and sum(pairs.values()) == 256
    return tuple(singles.items()), tuple(pairs.items())


SINGLES, PAIRS = pair_law()


@cache
def weights(rate):
    base = GRID + rate
    values = [SCALE]
    for _ in range(2 * GRID):
        values.append(ceildiv(values[-1] * GRID, base))
    return values


def lower_loss(deviation, rate):
    table = weights(rate)
    scores = [table[d * GRID // SCALE] for d in deviation]
    one = sum(scores[i] * n for i, n in SINGLES)
    two = sum(scores[i] * scores[j] * n for (i, j), n in PAIRS)
    mass = (one**32 * two**48) << PENALTY
    denominator = (16 * SCALE) ** TOTAL
    if mass >= denominator:
        return 0
    base = (GRID + rate) * SCALE // GRID
    assert base * GRID == (GRID + rate) * SCALE
    lo, hi = 0, 2 * GRID * TOTAL
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if power(base, mid) * mass <= denominator * SCALE:
            lo = mid
        else:
            hi = mid
    assert power(base, lo) * mass <= denominator * SCALE
    return lo * SCALE // GRID


def ratio(g, peak, gap, loss):
    e = 14336 * g
    count = 0
    price = 0
    for n, k, _ in PARTS[:10]:
        c = comb(n, k)
        count += c
        d = max(0, loss - (128 - n) * gap)
        base = ceildiv(max(0, n * SCALE + e - d) * 126 * SCALE, n * (126 * SCALE + e))
        forced = power(SCALE + peak, 31 - k)
        price += c * ceildiv(power(base, k) * forced, SCALE)
    price += (MASS - count) * power(SCALE + peak, 31)
    return min(SCALE, ceildiv(price, MASS))


def mode(t, k):
    r = factors(t, k)
    peak = max(r) - SCALE
    g = max([0] + [ceildiv(z - SCALE, j * j) for j, z in enumerate(r) if j])
    assert g * 14336 * 10 <= 3 * 126 * SCALE
    dev = [SCALE + j * j * g - z for j, z in enumerate(r)]
    assert min(dev) >= 0 and max(dev) <= 2 * SCALE
    gap = SCALE - min(r)
    loss = max(lower_loss(dev, rate) for rate in (2, 3, 4))
    discount = ratio(g, peak, gap, loss)
    count = 1 if k == 0 or 4 * k == PERIOD else 2
    return count * kernel(t, k), g, peak, discount, loss

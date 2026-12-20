from bisect import bisect_left
from fractions import Fraction as F
from itertools import accumulate
from math import ceil, factorial, isqrt

Q = 2**32 - 99
UNIT = 2**112
GRID = 2**38
ENERGY = F(378251, 1000)
ERROR = 32 * Q
CAPS = (6100, 18000000)


def sqrt_up(x):
    numerator = x.numerator * GRID**2
    return F(isqrt(numerator // x.denominator) + 1, GRID)


def mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v) // UNIT, (x * v + y * u) // UNIT


def norm(x, y):
    return isqrt(x * x + y * y)


def mach(n):
    return sum(F((-1) ** k, n ** (2 * k + 1) * (2 * k + 1)) for k in range(40))


def roots():
    pi = 16 * mach(5) - 4 * mach(239)
    x = 2 * pi / Q
    assert 16 * F(1, 5**81) + 4 * F(1, 239**81) < F(1, UNIT)
    assert 0 < x < F(2, 10**9)
    assert UNIT * x**6 < 1
    trig = [
        sum((-1) ** (k // 2) * x**k / factorial(k) for k in range(i, 6, 2))
        for i in (0, 1)
    ]
    base = tuple(round(t * UNIT) for t in trig)
    tables = []
    for _ in range(4):
        vals = [(UNIT, 0), base]
        for j in range(2, 257):
            vals.append(mul(vals[-1], base))
        base = vals.pop()
        tables.append(vals)
    return tables


POWERS = roots()


def root(u):
    u %= Q
    a, b, c, d = POWERS
    return mul(mul(a[u & 255], b[(u >> 8) & 255]), mul(c[(u >> 16) & 255], d[u >> 24]))


def distance(u):
    x, y = root(u)
    return norm(UNIT - x, y)


def coefficient(d, u):
    h = 16**d
    w = root(h * u)
    x, y = 0, 0
    for j in reversed(range(16)):
        x, y = mul((x, y), w)
        x += UNIT * (2 * (j - 8) ** 2 - 43)
    g = max(0, norm(x, y) - 30000 * ERROR)
    left = max(0, distance(99 * u) - ERROR)
    right = max(0, norm(UNIT - w[0], w[1]) - ERROR)
    den = (distance(u) + ERROR + 1) * (distance(16 * h * u) + ERROR + 1)
    return max(0, (GRID * g * left * right // (2 * UNIT * den) - GRID * 99 * 43) // Q)


def choices(d):
    p = 16 ** (d + 1)
    indices = set()
    for k in range(1, min(15000, p // 2 + 1)):
        if k % 16 == 0:
            continue
        center = (k * Q + p // 2) // p
        divisor = k * min(k % 16, 16 - k % 16)
        span = min(
            Q // (2 * p), ((12000 if p <= 256 else 5000) + divisor - 1) // divisor
        )
        indices.update(range(max(1, center - span), min(Q // 2, center + span) + 1))
    return indices


def lower(d):
    out = [coefficient(d, u) for u in sorted(choices(d))]
    return sorted([v for v in out if v] * 2, reverse=True)


def prefix_sums(a, k):
    size = len(a)
    total = list(accumulate(a, initial=0))
    square = list(accumulate((x * x for x in a), initial=0))
    reverse = list(reversed(a))

    def count(threshold, detail=False):
        left = n = s = b = 0
        for x in a:
            if a[0] * x < threshold:
                break
            left = bisect_left(reverse, (threshold + x - 1) // x, left)
            length = size - left
            n += length
            if detail:
                s += x * total[length]
                b += x * x * square[length]
            elif n >= k:
                break
        return n, s, b

    lo = 0
    hi = a[0] ** 2 + 1
    assert size**2 >= k
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if count(mid)[0] >= k:
            lo = mid
        else:
            hi = mid
    n, s, b = count(hi, True)
    assert n < k and count(lo)[0] >= k
    return s + (k - n) * lo, b + (k - n) * lo**2


def ceiling(a, k, pair):
    if pair:
        s, b = prefix_sums(a, k)
    else:
        s, b = sum(a[:k]), sum(x * x for x in a[:k])
    power = 2 if pair else 1
    sq = F(sum(x * x for x in a), GRID**2) ** power
    head = F(s * s, k * GRID ** (2 * power))
    tail = sq - F(b, GRID ** (2 * power))
    assert head >= 0 and tail >= 0 and ENERGY**power >= sq
    return sqrt_up(head + tail) + sqrt_up(ENERGY**power - sq)


def table():
    for d in range(8):
        a = lower(d)
        for cap in CAPS:
            x = ceiling(a, cap, False)
            y = ceiling(a, cap, True)
            z = ceiling(a, cap * 2 // 3, True)
            print(
                d,
                cap,
                len(a),
                *(ceil(1000 * t) for t in (x * x, x * y, z * z)),
                flush=True,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    table()

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, ceil, floor, comb

if not __debug__:
    raise RuntimeError("Assertions required")

R = 10**14
PPM = 10**6
MODES = (
    (1, 0, 72, 77),
    (2, 0, 280, 334),
    (1, 1, 140, 167),
    (3, 0, 590, 924),
    (2, 1, 331, 513),
    (4, 0, 957, 0),
    (3, 1, 618, 0),
    (2, 2, 478, 0),
    (5, 0, 590, 0),
)


def atan_inverse(n):
    p = sum(Q((-1) ** i, n ** (2 * i + 1) * (2 * i + 1)) for i in range(30))
    return p, p + Q(1, n**61 * 61)


def cosine_table():
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    lo, hi = 16 * a - 4 * d, 16 * b - 4 * c
    pi = Q(3141592653589793238, 10**18)
    assert pi <= lo <= hi <= pi + Q(1, 10**18)
    values = []
    for i in range(129):
        x = pi * i / 128
        s = sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(18))
        e = x**36 / factorial(36) + Q(1, 10**18)
        v = round(s * R)
        assert abs(s * R - v) + e * R < 1
        values.append(v)
    return values + values[1:-1][::-1]


C = cosine_table()


def up(n, d):
    return -(-n // d)


@cache
def exp_minus(n, d=PPM):
    if n <= 0:
        return R, R
    if n > 40 * d:
        assert 2**20 < Q(2718, 1000) ** 20 and Q(2718, 1000) ** 40 > R
        assert sum(Q(1, factorial(i)) for i in range(10)) > Q(2718, 1000)
        return 0, 1
    x = Q(n, d * 64)
    lo = sum((-x) ** i / factorial(i) for i in range(16))
    hi = lo + x**16 / factorial(16)
    l = floor(lo * R)
    h = ceil(hi * R)
    for _ in range(6):
        l = l * l // R
        h = up(h * h, R)
    assert 0 <= l <= h <= R
    return l, h


def layers():
    r = 2**98
    parts = []
    for k in range(31, 0, -1):
        if not r:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= r)
        parts.append((n, k, comb(n, k)))
        r -= comb(n, k)
    assert r == 0 and len(parts) == 30
    for h in range(1, 7):
        count = sum(comb(n - h, k - h) for n, k, m in parts if k >= h)
        assert Q(count, 2**98) <= Q(246, 1000) ** h
    for t in sorted({0, 121} | {121 - n for n, k, m in parts if n < 121}):
        for v in [0, 5]:
            if t == v == 0:
                continue
            tot = Q()
            for n, k, m in parts:
                z = max(0, t - max(121 - n, 0)) + (v if n == 126 else 0)
                x = Q(245 * t + 190 * v, 1000) - Q(k * z, n)
                if x <= 0:
                    tot += m * exp_minus(-x.numerator, x.denominator)[1] / Q(R)
                else:
                    tot += m * Q(R, exp_minus(x.numerator, x.denominator)[0])
            assert tot <= 2**98
    assert Q(2 * (2 * 245 + 5 * 55), 245 * 224) < Q(28, 1000)


def rates():
    for k, l, a, b in MODES:
        for x, y in product(range(-16, 17), repeat=2):
            loss = (
                2 * R
                - abs(C[(k * x + l * y) % 256])
                - abs(C[(k * y - l * x) % 256])
                - 2
            )
            if x or y:
                assert a * (x * x + y * y) * R <= 245000 * loss, (k, l, x, y)
        if k + l < 4:
            for t in range(1, 16 * (k + l) + 1):
                assert C[t] - 1 >= exp_minus(b * t * t, 246000 * (k * k + l * l))[1], (
                    k,
                    l,
                    t,
                )
        else:
            assert b == 0


def product_bounds(c, d):
    p = c * d
    e = 2 * R + 1
    return (p - e) // R, up(p + e, R)


def wave(k, l, x, y):
    a, b = product_bounds(C[(k * x) % 256], C[(l * y) % 256])
    c, d = product_bounds(C[(l * x) % 256], C[(k * y) % 256])
    return (a + c) // 2, up(b + d, 2)


def carried(x):
    low = (x + 8) % 16 - 8
    middle = ((x - low) // 16 + 8) % 16 - 8
    return middle * middle

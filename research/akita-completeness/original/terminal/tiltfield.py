from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from periodicrow import cl, of, params, pp, slope

assert __debug__
unit = 10**12
power = 10**30
grid = 10000
radius = 240


def up(a):
    return F(ceil(a * unit), unit)


def fixed(a):
    return ceil(unit * a)


def root(x):
    return F(isqrt((x * unit**2) // 1) + 1, unit)


@cache
def expcoef():
    x = F(1, grid)
    assert 0 < x < 1
    y = 1 + x + x * x / 2 + x**3 / 6 + x**4
    f = [power]
    z = fixed(y)
    for _ in range(grid):
        f.append((f[-1] * z + unit - 1) // unit)
    a = [power]
    b = [power]
    p = fixed(1 + F(1, grid) + F(1, 2 * grid**2) + F(1, 6 * grid**3))
    bottom = power
    for _ in range(grid):
        bottom = bottom * (p - 1) // unit
    for _ in range(501):
        a.append((a[-1] * f[-1] + power - 1) // power)
        b.append((b[-1] * power + bottom - 1) // bottom)
    return f, a, b


def exponential(x):
    f, a, b = expcoef()
    m, n = divmod(-(-x * grid // unit), grid)
    assert m < 500
    c = a[m] if m >= 0 else b[min(-m, 500)]
    return (c * f[n] + power - 1) // power


@cache
def rates():
    values = [(p, z + 81 * slope(j)) for j, (p, z) in enumerate(pp.rates[1:])]
    values.append((F(".2625"), pp.rates[-1][1]))
    return values


@cache
def angles():
    old = of.err
    try:
        of.err = cl.angular
        params.cache_clear()
        of.params.cache_clear()
        return tuple((z + 6 * slope(i), m, r) for i, (z, m, r) in enumerate(params()))
    finally:
        of.err = old
        params.cache_clear()
        of.params.cache_clear()


def polynomial(z, a, b, c):
    return fixed(z), fixed(a), fixed(b), fixed(c)


def value(row, y):
    z, a, b, c = row
    return z + y * (a + y * (b + c * y))


def product(j, x):
    return (j * x + unit - 1) // unit


@cache
def integral(coeff, q, Y, angular):
    assert 0 < q * Y < 4 * radius
    e = fixed(q)
    cut = isqrt(Y * unit**2)
    assert isinstance(q, F) and isinstance(Y, int)
    caps = []
    for j in range(33 if angular else 64):
        y = j * j
        a = min(value(row, y) for row in coeff) - j * cut
        caps.append(min(caps[-1], a) if caps else a)
    z = fixed(q * Y)
    acc = 0
    for lo in range(radius):
        hi = lo + 1
        pn = isqrt(lo * (e - 1) // unit)
        bound = caps[min(pn, len(caps) - 1)]
        top = isqrt((lo + hi) * z * unit // 2) + 1
        slope1 = isqrt(z * unit // (8 * (lo + hi))) + 1
        left = bound + top - slope1 + 1
        right = bound + top + slope1
        if not angular or hi * e <= 1024 * unit:
            lower = lo * e
            h = hi * e
            for a, b, c, d in coeff:
                s = a + product(lower, b + product(lower, c + product(lower, d)))
                t = a + product(h, b + product(h, c + product(h, d)))
                if s + t < left + right:
                    left, right = s, t
        acc += exponential(left - lo * unit) + exponential(right - hi * unit)
    j = min(isqrt(radius * (e - 1) // unit), len(caps) - 1)
    tail = exponential(caps[j] + isqrt(radius * z * unit) + 1 - radius * unit)
    total = F(acc, 2 * power) + F(tail, power) / (1 - root(q * Y / (4 * radius)))
    return pp.lg(total)


def simple(t, q, Y, k, g, n):
    coeff = tuple(polynomial(z * (1 - g * n / 12), a * k / 2, 0, 0) for a, z in rates())
    return integral(coeff, 4 * t * q, Y, False)


def angular(t, q, Y, b, d, comp, N, upper):
    table = []
    for z, m, r in angles():
        a2 = m / 2 + t * m * m * comp
        a4 = r * b + t * 8 * r * m * (N * root(d) + comp * b)
        a6 = 16 * t * upper * r * r * d
        table.append(polynomial(z, a2, a4, a6))
    return integral(tuple(table), 4 * t * q, Y, True)

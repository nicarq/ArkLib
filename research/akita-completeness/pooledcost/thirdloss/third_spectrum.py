from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial

from rowbounds import Q
from sparse_orders import (
    MAXIMUM,
    SCALE,
    coset,
    exponent,
    lane_power,
    multiply,
    penalty,
    weighted,
)
from three_profiles import MANDATORY, UNITS

ORDERS = (16, 8, 4)


@cache
def sine(j):
    r = min(j % 16, 16 - j % 16)
    x = F(31415926 * r, 16 * 10**7)
    v = sum((-1) ** k * x ** (2 * k + 1) / factorial(2 * k + 1) for k in range(6))
    return v, v + x**13 / factorial(13) + F(1, 10**7)


def highest():
    def arctan(k, n):
        return sum(F((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(n))

    assert F(31415926, 10**7) < 16 * arctan(5, 12) - 4 * arctan(239, 11)
    assert 16 * arctan(5, 13) - 4 * arctan(239, 12) < F(31415927, 10**7)
    root = F(916515, 10**5)
    assert root**2 < 84
    sums = [
        sum(1 / (root * sine(j)[0]) for j in range(i, 16, 2 * i)) for i in (1, 2, 4)
    ]
    assert all(10000 * x <= b for x, b in zip(sums, (19963, 8065, 3087), strict=True))
    factor = F(777, 1000)
    assert sum(sums) * max(x / k for x, k in zip(sums, (8, 4, 2), strict=True)) < factor
    return factor


@cache
def linear(n):
    def value(j):
        return (
            F(ceil(10**6 * sine(j * n)[1] / (n * sine(j)[0])), 10**6)
            if j * n % 16
            else F()
        )

    return (F(1), *(value(j) for j in range(1, 16)))


@cache
def independent(t):
    low, top = (sum(x**t for x in linear(k)) for k in (8, 5))
    return exponent(F(5, 4) ** (16 * t) * low**112 * max(low, top) ** 16)


@cache
def options(h, k, t, other):
    p = lane_power(k, t, 0, 2)
    out = [(1, p)]
    if t:
        base = exponent(coset(h, k))
        price = {16: 144 + 11 * other, 8: 27, 4: 11 * other}[k]
        charge = min(price, penalty(k, t))
        if k == 16:
            out.append((F(2) ** (base + price), p))
            if not other:
                charge = min(charge, independent(t))
        out.append((F(2) ** (base + charge) / SCALE**t, weighted(k, t, 2)))
    return tuple(out)


@cache
def both(h, t, eight):
    cost = 37 + 16 * eight
    first = exponent(coset(h, 16))
    out = [F()] * (MAXIMUM + 1)
    for v in range(0, 128, 8):
        a = lane_power(16, t, v, 2)
        b = lane_power(16, t, v + 8, 2)
        rate = F(2) ** (first + min(cost + v + 6, 155))
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            assert x >= y
            out[i] += rate * (x - y)
    return tuple(out)


@cache
def product(a, b):
    return multiply(a, b, MAXIMUM)


def count(a, b, c, d):
    return sum(multiply(product(a, b), c, d))


def spectrum(length, h, m):
    assert m <= MAXIMUM
    n = 16 * length
    total = labels = 0
    for t in range(m + 1):
        for u in range(m + 1 - t):
            for v in range(m + 1 - t - u):
                l = t + u + v
                if not l:
                    continue
                d = m - l
                assignments = comb(n, t) * comb(n - t, u) * comb(n - t - u, v)
                choices = [
                    options(h, k, j, l > j)
                    for k, j in zip(ORDERS, (t, u, v), strict=True)
                ]
                basis = [x[0][1] for x in choices]
                mass = count(*basis, d)
                labels += assignments * mass
                for i, group in enumerate(choices):
                    for x, y in group[1:]:
                        p = basis.copy()
                        p[i] = y
                        mass = min(mass, x * count(*p, d))
                if t and u + v:
                    mass = min(mass, count(both(h, t, v == 0), *basis[1:], d))
                total += mass * assignments
    assert labels == sum(comb(128 * n, i) * 14**i for i in range(1, m + 1))
    return total


def main():
    for j in range(11):
        assert len({x // 11 for x in range(8 * j, 8 * j + 8)}) <= 2
        assert sum(x % 11 == 10 for x in range(8 * j, 8 * j + 8)) <= 1
    assert F(5, 4) ** 32 < 2**11 and F(5, 4) ** 64 < 2**21
    r = highest()
    for length, h, j in MANDATORY:
        m = 4 * j
        short = spectrum(length, h, m - 1)
        full = spectrum(length, h, m)
        cost = F(2**32, Q) ** 2048 * (short + r**m * full)
        print(length, h, j, exponent(cost), ceil(cost * UNITS))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

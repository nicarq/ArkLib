from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial

from five_inputs import book, t
from five_moments import LOW, errors, floor_polynomials, floor_power, floor_product

ORDERS = (1, *t.ORDERS)


@cache
def include_bias(x, d):
    target = 2**134 * x**d + book.UNIT**d
    v = ceil(book.UNIT * ((x / book.UNIT) ** d + 2.0**-134) ** (1 / d))
    while 2**134 * v**d < target:
        v += 1
    while 2**134 * (v - 1) ** d >= target:
        v -= 1
    assert 2**134 * (v - 1) ** d < target <= 2**134 * v**d
    return v


@cache
def phase(late_count, m, s, j):
    assert late_count in (5, 6) and 1 <= j <= m <= 4 and m * s <= 64
    late = book.phase(m, m, 1, s, late_count, False, j)
    low = book.phase(m, 4 * m, 1, s, 4, False, j)
    return tuple(
        book.up(x * include_bias(y, m * s), book.UNIT)
        for x, y in zip(late, low, strict=True)
    )


@cache
def cell(late_count, m, s, omitted):
    raw = book.transform(False)
    multiply = floor_product if omitted else book.times
    rows = []
    for j in range(5):
        if j > m:
            rows.append(book.ZERO)
            continue
        f = book.ONE
        for _ in range(4 - j):
            f = multiply(f, raw[0])
        if j:
            weights = phase(late_count, m, s, j)
            if omitted:
                labels = (1, 3) if m == 1 else (1,)
                g = tuple(
                    sum(weights[k] * raw[k][r] for k in labels) // book.UNIT
                    for r in range(5)
                )
            else:
                g = book.inner(weights, raw)
            for _ in range(j):
                f = multiply(f, g)
        rows.append(tuple(comb(4, j) * x for x in f))
    twice = tuple(tuple(x * 2**r for r, x in enumerate(row)) for row in rows)
    if omitted:
        return floor_polynomials(floor_power(rows, 8), floor_power(twice, 24))[m]
    return book.bimult(book.power(rows, 8), book.power(twice, 24))[m]


@cache
def kernel(late_count, m, s, signed):
    full = cell(late_count, m, s, False)
    drop = cell(late_count, m, s, True) if signed and m in (1, 3) else book.ZERO
    assert all(x >= y for x, y in zip(full, drop, strict=True))
    return tuple(
        F(2**r * factorial(r) * (x - y), book.UNIT)
        for r, (x, y) in enumerate(zip(full, drop, strict=True))
    )


@cache
def moments(late_count, p, signed):
    rates = {s: t.root(t.DENSITY / p, s, 10**8) for s in ORDERS}
    y = list(kernel(late_count, 0, 1, signed))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(
                rates[s] * kernel(late_count, m, s, signed)[r]
                for s in ORDERS
                if s * m <= 64
            )
    values = tuple(
        t.up(
            sum(comb(r, j) * LOW[j] * y[r - j] for j in range(r + 1))
            + errors()[r] * rates[2],
            t.SCALE if signed else 1000,
        )
        for r in range(1, 5)
    )
    return values, t.up(y[4]), t.up(LOW[4] + errors()[4] * rates[2])

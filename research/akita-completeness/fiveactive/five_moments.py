from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from five_inputs import book, pair, t

MASS = 56000
LOW = (1, 0, 314704, 8241600, 2 * 74125360508 + 6 * 157352**2)


@cache
def phase(kind, m, a, b, p, j):
    early = 7 * a if kind == "pairs" else 3 * a + 2 * b
    late_weights = book.phase(m, a, 1, p, 5, False, j)
    early_weights = book.phase(m, early, 1, p, 7, False, j)
    return tuple(
        book.up(x * y, book.UNIT)
        for x, y in zip(late_weights, early_weights, strict=True)
    )


@cache
def group(kind, m, a, b, p, weight):
    raw = book.transform(False)
    out = []
    for j in range(5):
        if j > a:
            out.append(book.ZERO)
            continue
        v = book.ONE
        for _ in range(4 - j):
            v = book.times(v, raw[0])
        if j:
            f = book.inner(phase(kind, m, a, b, p, j), raw)
            for _ in range(j):
                v = book.times(v, f)
        out.append(tuple(comb(4, j) * x * weight**r for r, x in enumerate(v)))
    return tuple(out)


@cache
def cell(kind, m, a, b, p):
    return book.bimult(
        book.power(group(kind, m, a, b, p, 1), 8),
        book.power(group(kind, m, a, b, p, 2), 24),
    )


@cache
def kernel(kind, m, p):
    out = book.ZERO
    for i in range(m + 1):
        a, b = max(i, m - i), min(i, m - i)
        v = cell(kind, m, a, b, p)
        out = book.plus(out, book.times(v[a], v[b]))
    return tuple(F(factorial(r) * x, book.UNIT) for r, x in enumerate(out))


@cache
def errors():
    return tuple(
        sum(comb(r, j) * pair(j, 2) * MASS ** (r - j) for j in range(1, r + 1))
        for r in range(5)
    )


@cache
def factors(p):
    return {k: t.root(t.DENSITY / p, k, 10**8) for k in t.ORDERS}


@cache
def bound(kind, p):
    rates = factors(p)
    y = list(kernel(kind, 0, 2))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(
                rates[k] * kernel(kind, m, k)[r] for k in t.ORDERS if k * m <= 64
            )
    values = tuple(
        t.up(
            sum(comb(r, j) * LOW[j] * y[r - j] for j in range(r + 1))
            + errors()[r] * rates[2],
            1000,
        )
        for r in range(1, 5)
    )
    return values, t.up(y[4]), t.up(LOW[4] + errors()[4] * rates[2])


def floor_product(x, y):
    return tuple(
        sum(x[k] * y[r - k] for k in range(r + 1)) // book.UNIT for r in range(5)
    )


def floor_polynomials(x, y):
    rows = [book.ZERO] * 5
    for a, row in enumerate(x):
        for b, other in enumerate(y[: 5 - a]):
            rows[a + b] = book.plus(rows[a + b], floor_product(row, other))
    return tuple(rows)


def floor_power(v, n):
    result = (book.ONE, book.ZERO, book.ZERO, book.ZERO, book.ZERO)
    for _ in range(n):
        result = floor_polynomials(result, v)
    return result


@cache
def dropped_cell(kind, m, a, b, p):
    labels = (1, 3) if m == 1 else (1,)
    raw = book.transform(False)
    rows = []
    for j in range(5):
        if j > a:
            rows.append(book.ZERO)
            continue
        v = book.ONE
        for _ in range(4 - j):
            v = floor_product(v, raw[0])
        if j:
            z = phase(kind, m, a, b, p, j)
            y = tuple(
                sum(z[k] * raw[k][r] for k in labels) // book.UNIT for r in range(5)
            )
            for _ in range(j):
                v = floor_product(v, y)
        rows.append(tuple(comb(4, j) * x for x in v))
    twice = tuple(tuple(x * 2**r for r, x in enumerate(row)) for row in rows)
    return floor_polynomials(floor_power(rows, 8), floor_power(twice, 24))


@cache
def upper_kernel(kind, m, p):
    total = kernel(kind, m, p)
    if m not in (1, 3):
        return total
    out = book.ZERO
    for i in range(m + 1):
        a, b = max(i, m - i), min(i, m - i)
        v = dropped_cell(kind, m, a, b, p)
        out = book.plus(out, floor_product(v[a], v[b]))
    result = tuple(total[r] - F(factorial(r) * x, book.UNIT) for r, x in enumerate(out))
    assert min(result) >= 0
    return result


@cache
def signed(kind, p):
    rates = factors(p)
    y = list(kernel(kind, 0, 2))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(
                rates[k] * upper_kernel(kind, m, k)[r] for k in t.ORDERS if k * m <= 64
            )
    second = t.up(y[2] + LOW[2] + errors()[2] * rates[2])
    fourth = t.up(
        y[4] + 6 * LOW[2] * y[2] + 4 * LOW[3] * y[1] + LOW[4] + errors()[4] * rates[2]
    )
    return second, fourth, t.up(y[4])

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from charged_profiles import book, include_bias, t
from five_inputs import pair
from middlepartial.low_projection import c as source

U = book.UNIT
ZERO = (0,) * 7
ONE = (U,) + (0,) * 6
ORDERS = (1, *t.ORDERS)
LARGE = 64


@cache
def middle_transform():
    out = [[0] * 7 for _ in range(65)]
    for r in range(7):
        values = [
            (2 * ((((2 * i + 8) // 16 + 8) % 16) - 8) ** 2 - 43) ** r
            for i in range(128)
        ]
        other = [
            (2 * ((((2 * i + 9) // 16 + 8) % 16) - 8) ** 2 - 43) ** r
            for i in range(128)
        ]
        assert values == other == values[::-1] and sum(values) >= 0
        for k in range(65):
            divisor = 128 * 2**r * factorial(r)
            if k == 0:
                v = book.up(sum(values) * U, divisor)
            elif k % 16 and r:
                v = book.up(2 * U * book.raw_fourier(values, k), divisor * book.GRID)
            else:
                v = 0
            out[k][r] = v
            if k in (1, 3) and r:
                upper = 0
                for i, x in enumerate(values):
                    lo, hi = book.cos_bound(2 * k * (2 * i + 1))
                    upper += x * (hi if x >= 0 else lo)
                assert upper < 0
    assert all(
        row[:5] == list(base)
        for row, base in zip(out, book.transform(False), strict=True)
    )
    assert 896 * sum(row[1] for row in out) < 56000 * U
    return tuple(map(tuple, out))


@cache
def shift_law(load):
    if load % 2 == 0:
        return book.kernel(load // 2)
    terms = [
        book.kernel_point((book.GRID + a) // 2, book.up(book.GRID + b, 2), load)
        for a, b in book.COSS
    ]
    weights = []
    for k in range(128):
        total = 0
        for j, (lo, hi) in enumerate(terms):
            u = book.COSS[j * k % 128][1]
            total += u * (hi if u >= 0 else lo)
        weights.append(book.up(total * U, book.EXP * book.GRID * 128))
    assert min(weights) >= 0 and U <= sum(weights) <= U + 10**8
    return weights


@cache
def grouped(m, load):
    w = shift_law(load)
    v = book.vectors(m)
    f = [w[i] + (w[-i] if 0 < i < 64 else 0) for i in range(65)]
    pairs = [
        (i + j, i - j, f[i] * f[j] * (1 + (i != j)))
        for i in range(65)
        for j in range(i + 1)
    ]
    out = []
    for a, b in zip(v, book.vectors(2 * m), strict=True):
        assert a[1:] == a[:0:-1]
        one = min(U, book.up(sum(x * y for x, y in zip(w, a, strict=True)), U))
        half = min(U, book.up(sum(x * y for x, y in zip(w, b, strict=True)), U))
        both = min(U, book.up(sum(x * a[i % 128] * a[j] for i, j, x in pairs), U**3))
        out.append((one, half, both))
    return tuple(out)


@cache
def distinct(m, s, blocks):
    result = [0]
    for row in grouped(m, m * s)[1:]:
        a, b, p = (book.gridroot(x, m * m * s) for x in row)
        q = max(a ** (32 - r) * b ** (4 - r) * p ** (44 + r) * U**r for r in range(5))
        result.append(min(U, book.up(q**blocks, U ** (80 * blocks - 1))))
    return tuple(result)


@dataclass(frozen=True)
class Local:
    late: int
    joint_low: bool


@dataclass(frozen=True)
class Marginal:
    late: int
    low: int
    bits: int


@cache
def averaged_bound(a, b, n, bits):
    joint = F(a * b, U * U) ** n
    bias = t.root(F(b, U) ** n, 2, U ** ((n + 1) // 2)) / 2**bits
    return int(t.root(joint + bias, n, U) * U)


@cache
def phase(n, m, s, j, unique):
    def part(load, blocks):
        if not blocks:
            return (U,) * 65
        if unique:
            assert j == 1
            return distinct(m, s * load, blocks)
        return book.phase(m, m * load, 1, s, blocks, False, j)

    if isinstance(n, Marginal):
        late = part(n.late, n.late)
        if not n.low:
            return late
        low = part(n.low, n.low)
        return (0,) + tuple(
            averaged_bound(a, b, m * s, n.bits)
            for a, b in zip(late[1:], low[1:], strict=True)
        )
    if isinstance(n, Local):
        late = part(1, n.late)
        low = part(1 if n.joint_low else 4, 4)
        return (0,) + tuple(
            include_bias(book.up(a * b, U), m * s)
            for a, b in zip(late[1:], low[1:], strict=True)
        )
    late = part(1, 5)
    low = part(1, 4)
    early = part(n, n)
    return (0,) + tuple(
        book.up(a * include_bias(b, m * s) * c, U**2)
        for a, b, c in zip(late[1:], low[1:], early[1:], strict=True)
    )


def multiply(a, b, floor=False):
    def component(i):
        total = sum(a[j] * b[i - j] for j in range(i + 1))
        return total // U if floor else book.up(total, U)

    return tuple(component(i) for i in range(7))


def convolve(x, y, m, floor):
    out = [[0] * 7 for _ in range(m + 1)]
    for i, a in enumerate(x):
        if a == ZERO:
            continue
        for j, b in enumerate(y[: m + 1 - i]):
            if b != ZERO:
                z = multiply(a, b, floor)
                for r in range(i + j, 7):
                    out[i + j][r] += z[r]
    return tuple(map(tuple, out))


def cells(rows, m, floor):
    double = [tuple(x * 2**i for i, x in enumerate(row)) for row in rows]

    def square(x):
        return convolve(x, x, m, floor)

    def eighth(x):
        return square(square(square(x)))

    high = eighth(double)
    low = eighth(rows)
    return convolve(convolve(low, high, m, floor), square(high), m, floor)[m]


@cache
def terms(n, m, s, unique, omit):
    raw = middle_transform()
    rows = []
    limit = min(m, 1 if unique else 4)
    for j in range(limit + 1):
        row = ONE
        for _ in range(4 - j):
            row = multiply(row, raw[0], omit)
        if j:
            f = phase(n, m, s, j, unique)
            labels = ((1, 3) if m == 1 else (1,)) if omit else range(1, 65)
            products = [sum(f[k] * raw[k][r] for k in labels) for r in range(7)]
            char = tuple(x // U if omit else book.up(x, U) for x in products)
            for _ in range(j):
                row = multiply(row, char, omit)
        rows.append(tuple(comb(4, j) * v for v in row))
    return tuple(rows)


@cache
def kernel(n, m, s):
    assert 0 <= m <= 6 and m * s <= LARGE
    simple = terms(n, m, s, False, False)
    full = cells(simple, m, False)
    if m == 0:
        u = full
    else:
        paired = cells(terms(n, m, s, True, False), m, False)
        if m == 1:
            u = paired
        else:
            common = cells(simple[:2], m, True)
            u = tuple(a + b - c for a, b, c in zip(full, paired, common, strict=True))
        if m in (1, 3):
            removed = cells(terms(n, m, s, True, True), m, True)
            u = tuple(a - b for a, b in zip(u, removed, strict=True))
    assert min(u) >= 0
    return tuple(F(x * 2**i * factorial(i), U) for i, x in enumerate(u))


@cache
def low_terms(blocks=2):
    ref = source.low.reference()
    pair_grid = [
        sum(comb(i, k) * ref[k] * ref[i - k] for k in range(i + 1)) for i in range(7)
    ]
    assert all(v >= 0 for v in pair_grid)
    assert pair_grid[:5] == [1, 0, 314704, 8241600, 296808632440]
    error = [
        sum(comb(i, k) * pair(k, blocks) * 56000 ** (i - k) for k in range(1, i + 1))
        for i in range(7)
    ]
    return pair_grid, error


@cache
def load_rates(p):
    return {s: t.root(t.DENSITY / p, s, 10**8) for s in ORDERS}


@cache
def response(n, p):
    rates = load_rates(p)
    y = list(kernel(n, 0, 1))
    for m in range(1, 7):
        for i in range(m, 7):
            y[i] += min(rates[s] * kernel(n, m, s)[i] for s in ORDERS if m * s <= LARGE)
    grid, error = low_terms(1 if isinstance(n, Local) else 2)
    r = [
        sum(comb(i, k) * grid[k] * y[i - k] for k in range(i + 1)) + error[i] * rates[2]
        for i in range(7)
    ]
    return r, y, [a + b * rates[2] for a, b in zip(grid, error, strict=True)]


if __name__ == "__main__":
    for n in range(5):
        for p in (F(1), F(1, 128), F(1, 2**15), F(1, 2**60)):
            r, y, l = response(n, p)
            print(
                "rows, mass exponent, powers 1 through 6, middle and low",
                n,
                p.denominator.bit_length() - 1,
                *(t.root(r[k], k) if r[k] else 0 for k in range(1, 7)),
                t.root(y[6], 6),
                t.root(l[6], 6),
                flush=True,
            )

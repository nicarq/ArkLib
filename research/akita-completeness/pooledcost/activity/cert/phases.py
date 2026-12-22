import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, prod

import curvature as cv
from observations import (
    BASE,
    CHARGES,
    ONE,
    ZERO,
    U,
    band,
    book,
    cells,
    distinct,
    harmonics2,
    multiply,
    parts,
    phase_average,
    rates,
    remainder2,
    rr,
    shifts,
    t,
)


@cache
def marginal_bits(bits, m):
    if bits == -7009:
        return (marginal_bits(-32, m), marginal_bits(-9009, m))
    table = {
        -9009: (65, 65, 62, 58, 55, 53),
        -20: (32, 32, 30, 25, 22, 20),
        -32: (44, 44, 41, 37, 34, 32),
        -44: (56, 55, 53, 49, 46, 44),
        -63: (74, 74, 72, 67, 64, 63),
        -78: (89, 89, 87, 83, 80, 78),
    }
    if bits not in table:
        return bits
    from tilt import sparse

    h = {-9009: 9, -20: 6, -32: 7, -44: 8, -63: 10, -78: 12}[bits]
    b = table[bits][m - 1]
    if h % 2:
        assert 2 ** (2 * b) * sparse(h - 1, 2 * m)[0] * sparse(h + 1, 2 * m)[0] <= 1
    else:
        assert 2**b * sparse(h, 2 * m)[0] <= 1
    return -b


@cache
def orbit(a):
    r = a
    z = []
    for j in range(4):
        z.extend([r, tuple(-x for x in r)])
        r = r[1:] + (-r[0],)
    return min(z)


@cache
def patterns(k, cap):
    return tuple(
        sorted(
            {
                orbit(a)
                for a in product(range(-k, k + 1), repeat=4)
                if 2 <= sum(x != 0 for x in a) <= cap
            }
        )
    )


@cache
def calc(load, d, k, cap):
    labels = patterns(k, cap)
    if not labels:
        return {}
    inp = [len(labels), d, min(10 + load // 20, 15)]
    inp.extend(book.up(x * BASE, U) for x in shifts.shift_law(load))
    inp.extend(book.up(x**d * BASE, U**d) for x in book.digit_phi())
    inp.extend(x for a in labels for x in a)
    out = subprocess.run(
        ["./quartet"],
        input=" ".join(map(str, inp)),
        text=True,
        capture_output=True,
        check=True,
    ).stdout
    result = {}
    for a, row in zip(labels, out.splitlines(), strict=True):
        u, s, v, t = map(int, row.split())
        assert 0 <= min(u, s, v, t) <= max(u, s, v, t) <= BASE
        result[a] = F(
            max(u ** (16 - j) * s**j * v ** (12 + j) * t ** (4 - j) for j in range(5)),
            BASE**32,
        )
    return result


@cache
def factor(load, d, k, cap, a, s):
    if not load:
        return U
    if sum(x != 0 for x in a) == 1:
        return shifts.distinct(d, load * s, load)[-a[0]]
    g = calc(d * load * s, d, k, cap)[a]
    return int(t.root(g, d * d * s, U) * U)


@cache
def cohorts(N, s):
    items = []
    for b in parts(s, s):
        if len(b) > N:
            continue
        mult = (
            factorial(s)
            // prod(factorial(i) for i in b)
            // prod(factorial(b.count(i)) for i in set(b))
        )
        w = prod(range(N - len(b) + 1, N + 1)) * mult
        items.append((b, w))
    assert sum((w for _, w in items)) == N**s
    return items


@cache
def average(vals, m, N):
    s = len(vals)
    if s == 1:
        return vals[0]
    count = sum(
        (w * prod((vals[j - 1] ** (m * j) for j in b)) for b, w in cohorts(N, s))
    )
    return (
        min(U, int(t.root(F(count, N**s * U ** (m * s)), m * s, U) * U)) if count else 0
    )


def check_cohorts():
    for delta in [0, 1, 2]:
        for ordinary in [False, True]:
            for j in range(8):
                costs = [
                    CHARGES[band((3 * i + delta) % 512)]
                    for i in range(64 * j, 64 * j + 64)
                    if not ordinary or band((3 * i + delta) % 512) < 2
                ]
                if costs:
                    assert sum(costs) >= (16 if ordinary else 35) * max(costs)


@cache
def matched_all(load, m):
    p = book.singles(load, m)
    return tuple(
        max(
            book.ceilsqrt(p[book.fold(k + j)] * p[book.fold(k - j)])
            for j in range(1, 65)
        )
        for k in range(65)
    )


@cache
def phase_all(m, load, s, l, j):
    q = load * s
    a, b, c = (book.singles(q, m), book.singles(q, 2 * m), matched_all(q, m))
    out = [0]
    for k in range(1, 65):
        terms = sorted(
            (
                (v, t0)
                for v, t0 in ((a[k], 32), (b[k], 32 * (4 - j)), (c[k], 32 * (j - 1)))
                if t0
            )
        )
        x = U
        for i, (v, t0) in enumerate(terms):
            power = l * (t0 - 4 * (i == 0))
            x = book.up(x * book.gridroot(v, 2 * q * m) ** power, U**power)
        out.append(x)
    return out


@cache
def gridphase(m, s, blocks, j, unique):
    if not blocks:
        return (U,) * 65
    if unique:
        assert j == 1
        return distinct(m, s * blocks, blocks)
    return phase_all(m, m * blocks, s, blocks, j)


@cache
def combined(n, m, s, j, unique, N):
    low = gridphase(m, s, n.low, j, unique)
    late = [gridphase(m, r, n.late, j, unique) for r in range(1, s + 1)]
    return (0,) + tuple(
        phase_average(
            average(tuple(a[k] for a in late), m, N),
            low[k],
            m * s,
            marginal_bits(n.bits, m),
        )
        for k in range(1, 65)
    )


@cache
def list_terms(n, m, s, unique, omit, kind, a, N):
    raw = (
        harmonics2(a)
        if kind == "cos"
        else remainder2(a)
        if kind == "tail"
        else shifts.middle_transform()
    )
    rows = []
    limit = min(m, 1 if unique else 4)
    for j in range(limit + 1):
        row = ONE
        for _ in range(4 - j):
            row = multiply(row, raw[0], omit)
        if j:
            f = combined(n, m, s, j, unique, N)
            labels = ((1, 3) if m == 1 else (1,)) if omit else range(1, 65)
            products = [sum(f[k] * raw[k][r] for k in labels) for r in range(7)]
            char = tuple(x // U if omit else book.up(x, U) for x in products)
            for _ in range(j):
                row = multiply(row, char, omit)
        rows.append(tuple(comb(4, j) * v for v in row))
    return tuple(rows)


@cache
def pblock(n, m, s, kind, a, N):
    simple = list_terms(n, m, s, False, False, kind, a, N)
    u = cells(simple, m, False)
    if m:
        paired = cells(list_terms(n, m, s, True, False, kind, a, N), m, False)
        if m == 1:
            u = paired
        else:
            common = cells(simple[:2], m, True)
            u = tuple((x + y - z for x, y, z in zip(u, paired, common, strict=True)))
        if m in (1, 3) and kind in ("cos", "all"):
            removed = cells(list_terms(n, m, s, True, True, kind, a, N), m, True)
            u = tuple((x - y for x, y in zip(u, removed, strict=True)))
    assert min(u) >= 0
    return tuple((F(x * 2**i * factorial(i), U) for i, x in enumerate(u)))


@cache
def choices(m):
    return tuple([1, 2, 3, 4, 5, 6, 7, 8][: max(3, 9 - m)])


@cache
def restricted(n, m, s, unique, kind, a, N, kmax):
    raw = (
        harmonics2(a)
        if kind == "cos"
        else remainder2(a)
        if kind == "tail"
        else shifts.middle_transform()
    )
    rows = []
    limit = min(m, 1 if unique else 4)
    for j in range(limit + 1):
        row = ONE
        for _ in range(4 - j):
            row = multiply(row, raw[0], True)
        if j:
            f = combined(n, m, s, j, unique, N)
            products = [
                sum(f[k] * raw[k][r] for k in range(1, kmax + 1)) for r in range(7)
            ]
            char = tuple(x // U for x in products)
            for _ in range(j):
                row = multiply(row, char, True)
        rows.append(tuple(comb(4, j) * v for v in row))
    return tuple(rows)


def subset_cells(rows, m):
    t = {(0, True): ONE}
    for w in [1] * 8 + [2] * 24:
        g = {}
        for (i, b), x in t.items():
            for j, y in enumerate(rows[: m + 1 - i]):
                idx = (i + j, b and j < 2)
                v = tuple((z * w**r for r, z in enumerate(y)))
                g[idx] = tuple(
                    (z + h for z, h in zip(g.get(idx, ZERO), multiply(x, v, True)))
                )
        t = g
    return t


@cache
def lowergrid(n, m, s, kind, a, N, kmax):
    assert m not in (0, 1, 3)
    simple = restricted(n, m, s, False, kind, a, N, kmax)
    rep = subset_cells(simple, m)[m, False]
    unique = restricted(n, m, s, True, kind, a, N, kmax)
    clean = cells(unique, m, True)
    return tuple(
        (
            F((x + y) * 2**i * factorial(i), U)
            for i, (x, y) in enumerate(zip(rep, clean))
        )
    )


@cache
def charge(m, s, kmax):
    v = max(
        cv.bound((1,) * (m - i) + (2,) * i, s) for i in range(m + 1 if kmax == 2 else 1)
    )
    return rr(v, s)


@cache
def part_co(n, m, s, kind, a, N):
    z = pblock(n, m, s, kind, a, N)
    if m in (0, 1, 3) or kind == "tail":
        return z
    one = lowergrid(n, m, s, kind, a, N, 1)
    both = lowergrid(n, m, s, kind, a, N, 2)
    f, g = (charge(m, s, 1), charge(m, s, 2))
    assert 0 <= f <= g <= 1
    assert all((0 <= i <= j <= k for i, j, k in zip(one, both, z)))
    return tuple((k - (1 - g) * j - (g - f) * i for i, j, k in zip(one, both, z)))


@cache
def merged(n, k, d, m, s, N):
    cap = min(4, m - d + 1)
    result = Counter()
    for label in product(range(-k, k + 1), repeat=4):
        r = sum(x != 0 for x in label)
        if not 1 <= r <= cap:
            continue
        b = orbit(label)
        u = average(
            tuple(factor(n.late, d, k, cap, b, j) for j in range(1, s + 1)), d, N
        )
        v = factor(n.low, d, k, cap, b, s)
        x = phase_average(u, v, d * s, marginal_bits(n.bits, m))
        result[r, sum(abs(x) == 2 for x in label)] += x
    return result


@cache
def coeffs(a):
    old = {0: F(1)}
    data = {(j, r): F() for j in (0, 1, 2) for r in range(7)}
    for r in range(7):
        for j in (0, 1, 2):
            data[j, r] = abs(old.get(j, 0)) / F(factorial(r))
        q = defaultdict(F)
        for i, x in old.items():
            for k, y in enumerate(a, 1):
                q[i + k] += x * y / 2
                q[i - k] += x * y / 2
        old = q
    return tuple(tuple(data[j, r] for r in range(7)) for j in range(3))


@cache
def scalarrow(a, r, b):
    v = coeffs(a)
    z = (F(1),) + (F(),) * 6
    for n, kind in zip((4 - r, r - b, b), (0, 1, 2)):
        for _ in range(n):
            z = tuple(
                sum(z[i - j] * v[kind][j] for j in range(i + 1)) for i in range(7)
            )
    return tuple(ceil(x * U) for x in z)


def fold4(g, h, td, tm):
    out = {}
    for (d, m, b), x in g.items():
        for (dd, mm, bb), y in h.items():
            if d + dd <= td and m + mm <= tm and (m + mm - d - dd <= tm - td):
                key = (d + dd, m + mm, b + bb)
                z = out.get(key, ZERO)
                out[key] = tuple((i + j for i, j in zip(z, multiply(x, y))))
    return out


@cache
def revised(n, e, m, s, kind, a, N):
    z = pblock(n, m, s, kind, a, N)
    if not e:
        return z
    if m in (0, 1, 3) or kind == "tail" or e == 1:
        return part_co(n, m, s, kind, a, N)
    one = lowergrid(n, m, s, kind, a, N, 1)
    both = lowergrid(n, m, s, kind, a, N, 2)
    f, g = [t.root(charge(m, e * s, k) ** (e * s), s, 10**5) for k in (1, 2)]
    assert 0 <= f <= g <= 1
    return tuple((k - (1 - g) * j - (g - f) * i for i, j, k in zip(one, both, z)))


@cache
def mergedE(n, e, a, d, m, s, N):
    g = {(0, 0, 0): scalarrow(a, 0, 0)}
    for (r, b), x in merged(n, 2, d, m, s, N).items():
        g[1, r, b] = tuple(book.up(x * y, U) for y in scalarrow(a, r, b))
    h = {key: tuple((x * 2**j for j, x in enumerate(row))) for key, row in g.items()}
    for _ in range(3):
        g = fold4(g, g, d, m)
        h = fold4(h, h, d, m)
    z = fold4(fold4(g, h, d, m), fold4(h, h, d, m), d, m)
    out = [F()] * 7
    for b in range(m + 1):
        cost = rr(cv.bound((1,) * (m - b) + (2,) * b, e * s), s) if e else F(1)
        for j, x in enumerate(z.get((d, m, b), ZERO)):
            out[j] += F(x * 2**j * factorial(j), U) * cost
    return tuple(out)


@cache
def totalE(n, e, r, kind, a, p, N):
    z = pblock(n, 0, 1, kind, a, N)[r]
    for m in range(1, r + 1):
        h = min(rates(p, s) * revised(n, e, m, s, kind, a, N)[r] for s in choices(m))
        if m in (2, 4, 5, 6) and kind == "cos":
            outside = min(
                rates(p, s)
                * (
                    pblock(n, m, s, kind, a, N)[r]
                    - lowergrid(n, m, s, kind, a, N, 2)[r]
                )
                for s in choices(m)
            )
            inside = sum(
                min(rates(p, s) * mergedE(n, e, a, d, m, s, N)[r] for s in (1, 2, 3))
                for d in range((m + 3) // 4, m + 1)
            )
            h = min(h, outside + inside)
        z += h
    return z

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import factorial

from observations import (
    CHARGES,
    ONE,
    TAU,
    WEIGHT,
    ZERO,
    Q,
    U,
    atom,
    band,
    book,
    carried,
    dense_e1,
    full,
    histogram,
    lcoeff,
    multiply,
    raw_moments,
    rr,
    shifts,
    sin,
    t,
)


@cache
def scalar(kind, j):
    assert kind in ("E", "H")
    if kind == "H":
        bill = (
            min(
                F(factorial(2 * r) * 54560**r, 2**r * factorial(r))
                * max(
                    (
                        F(h * h - j * j, (256 * h - 136) ** (2 * r))
                        for h in range(j + 1, 9)
                    ),
                    default=F(0),
                )
                for r in range(1, 31)
            )
            if j > 0
            else F(83776 + 3 * 54560, 126976)
        )
    if kind == "E":
        bill = F(2**32, 16 * Q) * sum(max(0, d * d - j * j) for d in range(-8, 8)) + F(
            11 * 64, Q**4
        )
    return bill


@cache
def big(kind, a=0):
    f = [max(0, 224 * i * i - a) ** 6 for i in range(9)]
    slope = [F(f[i + 1] - f[i], 2 * i + 1) for i in range(8)]
    assert slope == sorted(slope)
    return rr(
        TAU
        * sum(
            (
                (v - (slope[i - 1] if i else 0)) * scalar(kind, i)
                for i, v in enumerate(slope)
            )
        )
    )


@cache
def hinge_t(b, centre):
    v = TAU * F(
        sum((z * max(0, i - centre) ** 6 for i, z in enumerate(histogram()))), 2**512
    )
    bias = rr(TAU * (14336 - centre) ** 6 * v, 2) / 2**b
    return v + bias


@cache
def rawcurve(kind, centre):
    return big(kind, centre) ** 6


@cache
def rawc(center):
    t = [[0] * 7 for k in range(65)]
    for r in range(7):
        y = [
            (2 * (((2 * i + 8) // 16 + 8) % 16 - 8) ** 2 - center) ** r
            for i in range(128)
        ]
        assert y == y[::-1]
        for k in range(65):
            if (not r or k % 16 == 0) and k:
                continue
            div = 128 * book.GRID * factorial(r) * 2**r
            lo, hi = tuple(
                map(
                    sum,
                    zip(
                        *(
                            tuple(z * c for c in book.cos_bound(2 * k * (2 * i + 1)))
                            for i, z in enumerate(y)
                        )
                    ),
                )
            )
            if k <= 16:
                assert hi <= 0 if k % 2 else lo >= 0, (r, k)
            t[k][r] = book.up(max(-lo, hi) * U * (2 if k else 1), div)
    return tuple(map(tuple, t))


@cache
def rates8(h, m, r):
    w = shifts.shift_law(h * r)
    u = [book.up(book.raw_fourier([1] * 8, j) * U, 8 * book.GRID) for j in range(128)]
    u = [min(U, x) ** m for x in u]

    def rate(k):
        v = min(
            F(1), F(sum((a * u[i * k % 128] for i, a in enumerate(w))), U ** (m + 1))
        )
        b = 101 + 23 * max(h - 32, 0) // h
        return int(t.root(v**b, r * m, U) * U)

    return [0] + [rate(k) for k in range(1, 65)]


def times(x, y, bound, down):
    out = defaultdict(lambda: ZERO)
    for (i, j, k), row in x.items():
        for (i2, j2, k2), val in y.items():
            if i + i2 > bound:
                continue
            key = (i + i2, max(j, j2), k ^ k2)
            u = multiply(row, val, down)
            out[key] = tuple((a + b for a, b in zip(out[key], u)))
    return dict(out)


@cache
def contributions(h, m, r, center):
    raw = rawc(center)
    rate = rates8(h, m, r)

    def evens(limit, select):
        rows = {}
        for w in (1, 2):
            site = {(0, 0, 0): tuple((x * w**i for i, x in enumerate(raw[0])))}
            for j in (0, 1) if select else (0,):
                labels = [k for k in range(1, limit + 1) if not select or j == k % 2]
                vals = [sum(raw[k][d] * rate[k] for k in labels) for d in range(7)]
                site[1, 1, j] = tuple(
                    (
                        (v // U if select else book.up(v, U)) * w**i
                        for i, v in enumerate(vals)
                    )
                )

            def sq(a):
                return times(a, a, r, select)

            lane = sq(sq(sq(site)))
            lane = {(i, i, k): v for (i, j, k), v in lane.items()}

            def sq2(a):
                return times(a, a, m, select)

            four = sq2(sq2(lane))
            rows[w] = four
        a = times(rows[1], rows[2], m, select)
        b = times(rows[2], rows[2], m, select)
        res = times(a, b, m, select)
        return res.get((m, r, 1 if select else 0), ZERO)

    total = evens(64, False)
    removed = evens(16 // m, True)
    return tuple(
        (F((x - y) * factorial(j), U) for j, (x, y) in enumerate(zip(total, removed)))
    )


@cache
def keep(h, center=0):
    c0 = rawc(center)[0]
    row = ONE
    for w in [1] * 32 + [2] * 96:
        row = multiply(row, tuple((v * w**j for j, v in enumerate(c0))))
    z = [F(x * factorial(j), U) for j, x in enumerate(row)]
    for m in range(1, 7):
        for r in range(1, m + 1):
            for j, x in enumerate(contributions(h, m, r, center)):
                z[j] += x
    return [v * TAU for v in z]


@cache
def de1(p):
    assert dense_e1.base.DENSITY == TAU
    v = next((v for m, v in dense_e1.projections(500) if m == 6))
    return min(103000, rr((v + F(103000**6, 2**63)) / p))


@cache
def carry_cost(h, p):
    a = rr(keep(h, 0)[6] / p)
    b = rr(keep(h, 43)[6] / p)
    return (min(F(103000), 8 * a, 8 * (4816 + b)), min(F(9520), b))


@cache
def dense_shift():
    v = F(sum((z * (i - 4816) ** 6 for i, z in enumerate(histogram()))), 2**512)
    return TAU * (v + F(11, Q**4) * (224 * 1200) ** 6)


@cache
def shapes2(defects):
    take = Counter()
    for j in range(512):
        v = 171 * (j - 2) % 512
        sh = list(full.shape(v))
        for r in defects:
            if r % 16 != v // 32:
                continue
            assert sh[5] > 0
            sh[5] -= 1
            sh[4] += 1
        take[tuple(sh)] += CHARGES[band(j)]
    return take


@cache
def carry_total(d, p):
    if d == 104:
        return tuple(7 * x + y for x, y in zip(carry_cost(29, p), carry_cost(8, p)))
    if d == 103:
        return tuple(7 * x + v for x, v in zip(carry_cost(34, p), (103000, 9520)))
    if d == 101:
        return tuple(7 * x + v for x, v in zip(carry_cost(37, p), (103000, 9520)))
    if d < 0:
        return tuple(8 * x for x in carry_cost(-d, p))
    floor_h = 10 if d == 102 else 13 if d > 36 else 8
    if d == 102:
        d = 40
    hvals = (44, 40, 35, 30, 25, 21, 18, 15, 12, 10, 9, 8)
    costs = {s: carry_cost(s, p) for s in hvals if 44 - s <= d + 4}
    states = []
    for index in range(2):
        z = [0] * (d + 1)
        for i in range(8):
            z = [
                max(
                    costs[max(h for h in costs if h <= max(floor_h, 44 - e))][index]
                    + z[d - e]
                    for e in range(d + 1)
                )
                for d in range(len(z))
            ]
        states.append(z[-1])
    return tuple(states)


@cache
def proxy(h):
    eps = max(atom(h, k) for k in [2, 4, 8, 16])
    assert sum(lcoeff("all", 1)) <= 64
    assert F(1, 2) + sum(F(1, 2) / sin(256 * k)[0] for k in range(1, 16)) <= 20
    y = F(sum((z * (i - 4816) ** 6 for i, z in enumerate(histogram()))), 2**512)
    z = next((v for m, v in dense_e1.projections(500) if m == 6))
    a = TAU * (y + eps * (224 * 64) ** 6)
    b = z + TAU * eps * (224 * 20) ** 12
    return (a, b)


@cache
def maxhigh(b, d, p):
    td = min(
        [103000] + [rr(v / p, r) for r, u, v in raw_moments(61) if r >= 6 and r <= 26]
    )
    e, h = [min(103000, 8 * rr(rawcurve(k, 0) / p)) for k in ("E", "H")]
    dense = de1(p)
    ms, ma = carry_total(d, p)
    x, y = proxy(
        -d if d < 0 else 10 if d == 102 else 8 if d == 104 else 13 if d > 36 else 44 - d
    )
    if d in (101, 103):
        x, y = 9520**6, 103000**6
    v = [min(103000, rr(y / p)), 0, h, e, e, min(dense, e), td, 1792, 103000, 0]
    return (tuple(v), ma, ms, rr(x / p))


def edge_terms(terms):
    cur = carried.ORIGIN - 600 + carried.SLOPE * sum((off for off, cap, e in terms))
    extras = sum((e for off, cap, e in terms))
    items = sorted(
        [(F(e, cap - off), cap - off) for off, cap, e in terms if cap > off],
        reverse=True,
    )
    return (cur, extras, items)


def edge_cost(vals, offset):
    current, extras, items = vals
    current += offset
    slack = max(0, -current / carried.SLOPE)
    for cost, qty in items:
        a = min(slack, qty)
        extras -= a * cost
        slack -= a
    return max(0, current) + carried.SLOPE * extras


@cache
def splitheight(d, p, omits):
    v, ma, ms, ll = maxhigh(61, d, p)
    ranks = shapes2(omits)
    extra = 8 if d < 0 else int(d >= 20) + int(40 <= d <= 44 or d == 102)
    data = []
    for sh, wt in ranks.items():
        s = (
            ms
            + (26 + 8) * v[6]
            + sum((u * r for u, r in zip(sh[1:], v[1:])))
            + extra * max(0, v[0] - v[6])
        )
        assert sh[0] == 8
        z = F(248456, 100000) * carried.SCALE * s + F(290403, 100000)
        ct = 26 + sh[6] + 8 - extra
        vals = []
        for t0 in (4550, 4816, 5100, 5400, 5700, 6200, 6600, 7000, 7400):
            tx = rr(hinge_t(61, t0) / p)
            hx = rr(rawcurve("H", 0) / p)
            dx = rr(dense_shift() / p)
            base = sh[7] * 224 + sh[8] * 14336
            prev = ct * t0 + extra * 4816
            rem = ct * tx + extra * ll
            terms = [
                (base, base, 0),
                (8 * 4816, 8 * 14336, ma),
                (sh[5] * 4816, sh[5] * 14336, sh[5] * dx),
                (prev, (ct + extra) * 14336, rem),
                (0, 8 * 14336, 8 * hx),
                (
                    (sh[3] + sh[4]) * 4816,
                    (sh[3] + sh[4]) * 14336,
                    (sh[3] + sh[4]) * rr(rawcurve("E", 4816) / p),
                ),
            ]
            vals.append(edge_terms(terms))
        data.append((wt, z, vals))
    return data


@cache
def exposures(omits):
    data = []
    groups = Counter()
    for j in range(512):
        q = 171 * (j - 2) % 512
        groups[q // 32, tuple(full.shape(q))] += CHARGES[band(j)]
    for (t0, shape), w in groups.items():
        e = tuple(i for i in range(65) if i % 16 == t0)
        k = tuple(i for i in range(65) if i % 4 == (576 + 32 * t0) // 128 % 4)
        assert len(e) == shape[3] + shape[4] and len(k) + 11 == shape[6] + 26
        sh = list(shape)
        for r in omits:
            if r % 16 == t0:
                assert sh[5] > 0
                sh[5] -= 1
                sh[4] += 1
        data.append((w, tuple(sh), e, k))
    assert sum((w for w, *rest in data)) == WEIGHT
    return data


@cache
def allowance_at(d, p, omits):
    v = maxhigh(61, d, p)[0]
    scale = F(248456, 100000) * carried.SCALE
    eunit = v[3] * scale
    tunit = v[6] * scale
    data = splitheight(d, p, omits)
    index = {
        s: (z, min([F(508)] + [edge_cost(q, 0) for q in vals]))
        for s, (wt, z, vals) in zip(shapes2(omits), data)
    }
    costs = [F()] * 65
    start = F()
    target = F()
    for w, s, e, k in exposures(omits):
        z, h = index[s]
        maxval = z + h
        target += w * maxval**6
        total = len(e) * eunit + len(k) * tunit
        base = maxval - total
        assert base >= 0
        start += w * base**6
        slope = w * (maxval**6 - base**6) / total
        for i in e:
            costs[i] += eunit * slope
        for i in k:
            costs[i] += tunit * slope
    assert start + sum(costs) == target
    a = [start]
    for y in sorted(costs, reverse=True):
        a.append(a[-1] + y)
    return tuple(rr(h / WEIGHT) for h in a)

from fractions import Fraction as F
from math import ceil
from functools import cache
from dataclasses import dataclass
from collections import Counter
from baseline import M, bands, capture, env, guide, rates, state, S
from grid import below_counts, DENSITY, TV, GRID, WORDS

DY = 2**62
RHO = DY + DY // 2**23
EPS = DY // 2**60
assert F(RHO, DY) >= DENSITY and F(EPS, DY) >= TV and RHO % WORDS == 0
R = RHO // WORDS
P = 2**30


def split(parts=4):
    pos = sorted(
        set((1 << i) + j * (1 << i) // parts for i in range(30) for j in range(parts))
    )
    knots = sorted({0, P, *pos, *(P - x for x in pos)})
    return tuple(zip(knots, knots[1:]))


def knot(masses, total, pair):
    passed = 0
    for i in reversed(range(len(masses))):
        passed += masses[i]
        if passed * 2 * P >= total * sum(pair):
            return i
    raise ArithmeticError


def tick(g, u):
    k, r = divmod(u + 49, 50)
    return 50 * g[k] + r * (g[k + 1] - g[k])


@cache
def gridat(e):
    return tuple(tick(guide, 50 * e + u) for u, _ in GRID)


@cache
def grid_knots(intervals):
    return tuple(knot([m for _, m in GRID], WORDS, pair) for pair in intervals)


@cache
def single(e, intervals):
    ticks = gridat(e)
    t = v = 0
    rows = [None] * len(GRID)
    for i in reversed(range(len(GRID))):
        z = ticks[i]
        rows[i] = (R * (t - v * z) + EPS * (ticks[-1] - z), z * (DY // P))
        v += GRID[i][1]
        t += z * GRID[i][1]
    return tuple(
        b + s * p
        for idx, pair in zip(grid_knots(intervals), intervals)
        for b, s in [rows[idx]]
        for p in pair
    )


@cache
def pooled(ref, intervals, bins):
    grids = list(map(gridat, ref))
    starts = [g[0] for g in grids]
    lo, hi = sum(starts), sum(g[-1] for g in grids)
    width = max(1, (hi - lo + bins - 1) // bins)
    columns = [list(zip(g, (m for _, m in GRID))) for g in grids]
    counts, den = below_counts(columns, bins + len(grids) + 1, width, starts)
    assert sum(counts) == den
    assert sum(i * m for i, m in enumerate(counts)) * width * WORDS == den * sum(
        sum((x - g[0]) * m for x, (_, m) in zip(g, GRID)) for g in grids
    )
    rows = [None] * len(counts)
    x = w = 0
    for i in reversed(range(len(counts))):
        z = lo + width * i
        rows[i] = (
            (RHO * (x - z * w) + den - 1) // den + EPS * max(0, hi - z),
            z * (DY // P),
        )
        x += z * counts[i]
        w += counts[i]
    return tuple(
        b + s * p
        for pair in intervals
        for idx in [knot(counts, den, pair)]
        for b, s in [rows[idx]]
        for p in pair
    )


@dataclass(frozen=True)
class Row:
    band: int
    weight: int
    image: int
    y: int
    rad: int
    u: int
    r: int

    def base(self):
        return self.image + self.y + 224 * (self.band in (1, 2))


def from_capture(n, d):
    w, a, s, l, m = capture(n, d)
    return tuple(
        Row(
            bands[j],
            w[j],
            s[j],
            l[j] + m[j],
            env.root_upper(l[j - 2]) + 16 * env.root_upper(m[j - 1]),
            u,
            r,
        )
        for j, (u, r) in enumerate(state(n))
    )


def test_rows(x, y, u, r):
    def row(i):
        k = 4 if i == 1 else 5
        return Row(i, k * rates[i][x], k * x, y, 17 * env.root_upper(y), u, r)

    return tuple(row(i) for i in bands)


def moment(r):
    a = F(14 * r, 10**5)
    return F(189, 155) * (F(1774, 1000) * a + 11), F(189, 155) ** 2 * (a * a + 121)


def profile_bounds(u, r):
    k, _ = moment(r)
    old = 14 + F(2424 * u, M)
    d = max(0, F(1286 * u, M) - 104)
    a = env.K * 10**12 * ((old + d) / (480 * old)) ** 3
    return a, min(k, old) / 1000


@cache
def penalty(row, profile):
    ea = (row.base() + 49) // 50
    eb = (row.base() + 28672 + 49) // 50
    k, s2 = moment(row.r)
    if profile == "hybrid":
        if row.u > 694488 or row.r > 4425000:
            return penalty(row, 1200)
        return penalty(row, "inverse" if row.r <= 865000 else "combined")
    if profile == "inverse":
        ub = row.u
        a, s = profile_bounds(ub, row.r)
        m = a * s**4
        coeff = F(50 * row.weight, M * env.DEN) * a

        def price(z):
            return coeff.numerator * max(0, z) ** 4 // coeff.denominator
    elif profile in ("signed", "exact", "combined"):
        ub, kb, sb, a, b, t = env.REFINED
        if profile == "signed":
            assert row.u <= ub and k <= kb and s2 <= sb**2
            k, s2 = F(kb), F(sb**2)
        else:
            ub = row.u
        m = a * (k**4 + 3 * t**4) / 1000**4 + b * (s2 + t * t) / M
        extra = F()
        if profile == "combined":
            upper = a * F(kb**4 + 3 * t**4, 1000**4) + b * F(sb**2 + t**2, M)
            extra = max(0, upper - m)
            m += extra
        coeff = F(50 * row.weight * extra, M) / (1000 * k) ** 4

        def price(z):
            addition = coeff.numerator * max(0, z) ** 4 // coeff.denominator
            return (
                env.polynomial(max(-t * 1000, z), a, b, t * 1000)
                * 50
                * row.weight
                // (M * env.DEN)
                + addition
            )
    else:
        assert isinstance(profile, int) and profile > 0
        ub = row.u
        m = F(profile)
        coeff = F(50 * row.weight * profile, M) / (1000 * k) ** 4

        def price(z):
            return coeff.numerator * max(0, z) ** 4 // coeff.denominator

    penalties = [0]
    for e in range(ea + 1, eb + 1):
        h = 50 * e - 49 - row.base()
        assert 0 < h <= 28672
        z = env.lower(e, row.base(), ub, row.rad)
        fees = price(z)
        assert fees >= penalties[-1]
        if fees >= (gridat(eb)[-1] if row.band < 2 else 50 * guide[eb]):
            break
        penalties.append(fees)
    return m, ea, tuple(penalties)


@cache
def upper(row, profile, intervals):
    m, ea, fees = penalty(row, profile)
    ps = tuple(t * (DY // P) for pair in intervals for t in pair)
    ref = single(ea, intervals) if row.band < 2 else (0,) * len(ps)
    out = list(ref) if row.band < 2 else [50 * guide[ea] * p for p in ps]
    for q, bill in enumerate(fees[1:], 1):
        charge = bill * DY
        bid = single(ea + q, intervals) if row.band < 2 else None
        first = gridat(ea + q)[-1] if bid is not None else 50 * guide[ea + q]
        for t in reversed(range(len(ps))):
            if t % 2 and ps[t] * first <= charge:
                break
            v = (bid[t] if bid is not None else ps[t] * first) - charge
            if v > out[t]:
                out[t] = v
    return m, ea, tuple(y - x for y, x in zip(out, ref))


def quote(rows, profile, parts=1, bins=256):
    intervals = split(parts)
    ps = tuple(t * (DY // P) for pair in intervals for t in pair)
    V = sum(r.weight for r in rows)
    assert 3 * V <= 5 * S and list(r.band for r in rows) == bands
    assert len(rows) == 512
    budget = 0
    total = [-30 * V * p for p in ps]
    for row, n in Counter(rows).items():
        m, ea, bids = upper(row, profile, intervals)
        budget += n * row.weight * m
        total = [a + n * b for a, b in zip(total, bids)]
    for i in range(0, 240, 8):
        ref = tuple((r.base() + 49) // 50 for r in rows[i : i + 8])
        sub = pooled(ref, intervals, bins)
        total = [a + b for a, b in zip(total, sub)]
    cost = F(max(0, max(total)), 50 * DY)
    return (min(cost, S - F(3, 5) * V) * M + budget) / V, budget / V


if __name__ == "__main__":
    for n in [6, 17, 56]:
        for d in range(4):
            rows = from_capture(n, d)
            inverse = quote(rows, "inverse")
            assert inverse == quote(rows, "hybrid")
            assert inverse[0] < F(147, 1000)
            print(
                n,
                d,
                [
                    (p, *(ceil(x * 1000) for x in quote(rows, p)))
                    for p in ("signed", "combined", "inverse")
                ],
                flush=True,
            )

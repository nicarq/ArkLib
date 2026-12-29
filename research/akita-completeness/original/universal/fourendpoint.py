from collections import Counter
from contextlib import contextmanager
from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise
from math import comb, factorial, log2, prod
from pathlib import Path

import bandclasses as bands
import coupled as c
import highcharge as high
import prefixweighted as weighted

assert __debug__
BASE = Path(__file__).resolve().parents[1]

m = 17
s = 10
tau = F(11, 5)
floor = F(198, 1000)
split = F(111, 100)
slope = F(731, 20)
tangent = F(78, 100)
unit = F(4992, 10)
point = c.Q0**4
theta = (80 * c.U[1] + 160 * c.U[0]) / unit
budgets = ((16, 5), (144, 16))
bonus = 3400
cuts = weighted.regions()
prices = tuple(c.price(n) for n in (9, 10))


def endpoint_grid(index):
    from critical import audit_geometry

    audit_geometry()
    maximum, smaller = budgets[index]
    triples = [
        (tuple(k for k in range(0, 16, 4) if k != 4 * j), F(1, 28)) for j in range(4)
    ]
    triples += [(tuple(range(4 * j + 1, 4 * j + 4)), F(6, 28)) for j in range(4)]
    assert sum(w for _, w in triples) == 1
    for t in range(16):
        assert sum(w * F(28, 3) for b, w in triples if t in b) == 1 + (t % 4 != 0)
    assert all((3072 + j) % 512 == j for j in range(240))
    assert theta * unit == sum(c.U[j < 80] for j in range(240))

    scale = c.SCALE
    forward = c.root(c.STEP, 1, 3 * s)
    backward = c.root(1 / c.STEP, 1, 3 * s)
    assert F(forward, scale) ** (3 * s) >= c.STEP
    assert F(backward, scale) ** (3 * s) >= 1 / c.STEP

    @cache
    def p(i):
        a = forward if i >= 0 else backward
        v = scale
        i = abs(i)
        while i:
            if i & 1:
                v = c.up(v * a, scale)
            a = c.up(a * a, scale)
            i //= 2
        return v

    def grid_bound(center, weights, offset):
        n = len(weights)
        assert sum(weights) * 64 + offset == 3 * 14336

        def step(k):
            out = p(k * (offset - 3 * center))
            for weight in weights:
                out *= sum(p(k * weight * d * d) for d in range(-8, 8))
            return c.up(out, 8**k * 16**n * scale**n)

        row = [step(k) for k in range(41)]
        f = [scale] + [0] * 40
        for _ in range(8):
            f = [
                c.up(sum(comb(k, j) * row[j] * f[k - j] for j in range(k + 1)), scale)
                for k in range(41)
            ]
        assert f[0] == scale
        z = sum(
            comb(40, j) * theta**j * (1 - theta) ** (40 - j) * f[j] for j in range(41)
        )
        return z * c.RHO**n / scale

    caps = [0, 14336, 28672, 40500, 50350, 59220, 67160, 74120, 80250]
    steps = [b - a for a, b in pairwise(caps)]
    assert steps == sorted(steps, reverse=True)
    cases = [
        ((6000, 5800)[index], [28] * 24, 0, 0),
        ((6065, 5860)[index], [28] * 24, 0, 2),
        ((6300, 6060)[index], [12] * 8 + [24] * 24, 0, 2),
        ((6710, 6560)[index], [42] * 16, 0, 2),
        ((8060, 7930)[index], [28] * 24, 0, 1),
        ((8060, 7930)[index], [42] * 16, 0, 1),
        ((8090, 7940)[index], [84] * 8, 0, 1),
        ((9820, 9650)[index], [168] * 4, 0, 1),
        ((9820, 9650)[index], [84, 168, 168, 168], 84 * 64, 1),
    ]
    for center, weights, offset, nminors in cases:
        axes = len(weights) // 4
        degree = 1 + 8 * axes
        regular = (
            factorial(axes) * max(1, nminors) * grid_bound(center, weights, offset)
        )
        if nminors:
            h = 1 - theta + theta * F(p(3 * (14336 - center)), scale)
            singular = h**40 * F(degree, point) ** nminors
        else:
            h = (
                1
                - theta
                + theta * sum(F(p(3 * (x - center)), 8 * scale) for x in steps)
            )
            singular = h**40 * F(8 * degree, point)
        print(
            "opening",
            center,
            axes,
            nminors,
            float(regular),
            float(singular),
            flush=True,
        )
        assert regular + singular < maximum

    for x in range(-16, 17):
        for j in range(8):
            x, digit = divmod(x + 8, 16)
            assert abs(digit - 8) <= [8, 1, 0, 0, 0, 0, 0, 0][j]
        assert x == 0
    assert (
        sum(p(3 * (x - (9820, 9650)[index])) for x in [14336, 224] + [0] * 6)
        <= 8 * scale
    )
    assert smaller**20 >= maximum**11


def check_columns():
    assert m + s == c.POWER and 4 * s == 40 and tau * s == 22
    assert sum(c.U[j < 80] for j in range(512)) == unit
    for a in (F(m), F(4 * m), tau * m):
        x = a * (slope - 1) / (slope * (a - 1))
        y = tangent * (1 + slope * (x - 1))
        assert x**a.numerator >= y**a.denominator
    for i, n in enumerate(c.TYPES):
        files = (BASE / "universal/single.txt", BASE / f"l3/direct{n + 2}.txt")
        for flag, name in enumerate(files):
            N = c.B + (n - 2 - flag) * c.A + c.H
            prior = 0
            for row, line in enumerate(name.read_text().splitlines()):
                v, p = map(int, line.split())
                assert v == 50 * row and p >= prior
                prior = p
                j = max(v - 49, 0) - N - bonus * flag
                value = F(c.LOW[j], c.EXP) if j >= 0 else F(c.EXP, c.HIGH[-j])
                assert (F(p, 10**9) / c.U[i]) ** 27 <= max(
                    floor**m * c.EXP / c.HIGH[14336], prices[i] * value
                )
            assert prior == 512 * 10**9


@cache
def cutoff(u):
    x = 150

    def works(i):
        z = F(i, 100)
        return z * ((1 - u * z) / (1 - u)) ** 3 >= F(5, 4)

    assert works(x)
    while works(x + 1):
        x += 1
    v = F(x, 100) + (1 if u >= F(67, 1000) else F(3, 5))
    assert split < v < 1 / u
    return v


def spread(n, delta):
    assert (n - 1) * delta * split < 1
    return prod(
        (1 - j * delta) * ((1 - j * delta * split) / (1 - j * delta)) ** m
        for j in range(1, n)
    )


def two(weights):
    d = F(6, 5)
    delta = max(weights)
    a = (1 - delta * d) / (1 - delta)
    assert a >= floor
    ans = a**m
    for q in weights:
        for x in (d, 1 + (1 - floor) * (1 - q) / q):
            ans = min(ans, 2 * q * (x * ((1 - x * q) / (1 - q))) ** m)
    return (1 - delta) * ans


def vertex_bound(u, v):
    w = 1 - u - v
    lines = [
        (-1, 0, -split),
        (1, 0, cutoff(u)),
        (0, 1, cutoff(v)),
        (-1, 1, 0),
        (-split * u, u - 1, -split),
        (u, v, 1),
    ]
    faces = lines + [(u, v, 1 - floor * w)]
    vals = []
    for (a, b, e), (c0, d, h) in combinations(faces, 2):
        det = a * d - b * c0
        if not det:
            continue
        x = F(d * e - b * h, det)
        y = F(a * h - c0 * e, det)
        if all(i * x + j * y <= k for i, j, k in lines):
            assert y > 0 and 0 <= 1 - u * x - v * y <= w
            vals.append(x * y * max(floor, (1 - u * x - v * y) / w) ** 2)
    assert vals
    return min(vals)


@cache
def lower(weights):
    delta = max(weights)
    ans = spread(4, delta)
    for u in weights:
        w = 1 - u
        for x in (split, cutoff(u)):
            ans = min(
                ans,
                4 * u * w**3 * spread(3, delta / w) * (x * ((1 - u * x) / w) ** 3) ** m,
            )
        for v in weights:
            h = w - v
            bound = two(tuple(x / h for x in weights))
            ans = min(ans, 12 * u * v * h**2 * bound * vertex_bound(u, v) ** m)
    result = F(int(ans * 10**8), 10**8)
    assert result > 0
    return result


def groups():
    for cols in bands.groups(cuts):
        den = sum(c.U[j < 80] for j in cols)
        weights = tuple(sorted({c.U[j < 80] / den for j in cols}))
        yield cols, den, weights


@cache
def single_column(z):
    chosen = cuts[z]
    assert len({i % 10 for i in chosen}) == len(chosen)
    opening = sum(i < 160 and i % 10 >= 4 for i in chosen)
    first = sum(i < 160 and i % 10 < 4 for i in chosen)
    early = tuple(i for i in chosen if 160 <= i < 230)
    late = sum(1 << (i % 10) for i in chosen if i >= 230)
    assert early and late.bit_count() <= 1
    return opening, len(chosen) - opening - first, first, early, late


def signature(o, r, p, early, late):
    if late:
        free = sum(i % 10 >= 4 and not (1 << (i % 10)) & late for i in early)
        if free == len(early) and not p:
            free = r
    else:
        touch = Counter(i % 10 for i in set(early))
        free = sum(touch[i % 10] == 1 for i in early)
    return o + free, r - free, p


def profile(z):
    return signature(*single_column(z))


def coefficients():
    total = [F(0)] * 5
    keys = set()
    for cols, den, weights in groups():
        used = {i for j in cols for i in cuts[j // 8]}
        if any(i < 140 and i % 10 < 4 for i in used):
            assert max(Counter(i % 10 for i in used if 160 <= i < 230).values()) <= 1
        mass = den / (unit * lower(weights))
        poly = Counter({(0, 0, 0, 0, (), 0): F(1)})
        for j in cols:
            o, r, b, early, late = single_column(j // 8)
            price = c.U[j < 80] * prices[j < 80] / den
            for (k, x, y, z, u, v), a in list(poly.items()):
                if k < 4:
                    poly[k + 1, x + o, y + r, z + b, u + early, v | late] += a * price
        for (k, x, y, z, u, v), a in poly.items():
            key = (k, *signature(x, y, z, u, v))
            if k:
                keys.add(key)
            cost = weighted.estimate(*key) if k else F(1)
            total[k] += (
                comb(4, k) * factorial(k) * a * floor ** (m * (4 - k)) * mass * cost
            )
    for k in range(1, 5):
        shifts = [high.offsets(*key) for key in sorted(keys) if key[0] == k]
        print(
            "base",
            k,
            len(shifts),
            tuple(map(max, zip(*shifts, strict=True))),
            flush=True,
        )
    return total


@contextmanager
def tilted():
    original = c.plane

    @cache
    def scaled(q):
        return c.root(F(original(tau * q), c.SCALE), tau.numerator, tau.denominator)

    def reset(plane):
        c.plane = plane
        for fn in (
            weighted.moments,
            weighted.estimate,
            weighted.adjusted,
            weighted.terms,
            weighted.density,
            c.estimate,
        ):
            fn.cache_clear()

    reset(scaled)
    try:
        yield
    finally:
        reset(original)


def integrate(mom, power, grade, start):
    assert 0 < start < c.CAP[1] and grade <= 192 and not grade % 2

    def ceil(j):
        val = power * j
        return c.up(val.numerator, val.denominator)

    bound = F(mom[0], c.SCALE)
    term, lo, hi = F(1), F(1), F(1)
    for i in range(1, grade + 1):
        term *= power * c.LOWER_RATE * start / i
        lo += term
        hi *= power * c.RATE / i
        bound += hi * F(mom[i], c.SCALE)
    ratio = F(c.HIGH[ceil(start)], c.EXP) / lo
    assert ratio >= 1
    logs = [(log2(a), i) for i, a in enumerate(mom) if a and i % 2 == 0]
    total = 0
    for l in range(start + 1, c.CAP[1] + 1, 16):
        a = log2(l)
        right = min(l + 15, c.CAP[1])
        i = min(logs, key=lambda h: h[0] - h[1] * a)[1]
        upper_value = c.HIGH[ceil(right)]
        lower_value = c.LOW[power * (l - 1) // 1]
        total += c.up(mom[i], l**i) * (upper_value - lower_value)
    return F(c.rounded(bound * ratio + F(total, c.SCALE * c.EXP)), c.PRICE)


def singleton(p):
    mom = weighted.moments(1, *p)
    degree = 94 if p[2] else 132
    z = integrate(mom, tau, degree, 9040)

    def shift(q):
        y = integrate(mom, tau * F(q, q - 1), degree, 9040)
        ratio = y ** (q - 1) * F(mom[0], c.SCALE) / z**q
        v = max(0, int(log2(ratio) / q / log2(float(c.STEP))))
        while F(c.LOW[v], c.EXP) ** q < ratio:
            v += 1
        return v

    print("singleton", p, round(log2(z), 5), tuple(map(shift, high.ORDERS)), flush=True)
    return z


def individual():
    with tilted():
        single = {p: singleton(p) for p in sorted({profile(z) for z in range(64)})}
    val = F(0)
    for cols, den, weights in groups():
        for j in cols:
            x = prices[j < 80] / cutoff(c.U[j < 80] / den) ** m
            factor = F(c.root(x, tau.numerator, tau.denominator), c.SCALE)
            assert factor**tau.denominator >= x**tau.numerator
            val += (den / unit) * factor * single[profile(j // 8)]
    return val


def fees():
    return (
        c.caps()
        + F(49, 100000 * 2**136)
        + F(1, 2**168)
        + F(1, 2**1490)
        + F(2, 2**147)
        + F(1, 2**146)
    ) * 2**136


def verify_total(core, single, loss, index):
    maximum, lesser = budgets[index]
    values = [
        x * (maximum + 1) * 2**136 * (4 if k else 1) / tangent
        for k, x in enumerate(core)
    ]
    values.append(single * lesser * 2**136 * 4 / tangent)
    limits = (
        (20, 217, 1330, 1147, 34540, 4808),
        (166, 1847, 11337, 9782, 294604, 15386),
    )[index]
    print("charges", index, [float(x) for x in values], flush=True)
    for x, t in zip(values, limits, strict=True):
        assert x * 10**6 < t
    rows = (
        (((1024,) * 5, 56), ((2100, 1500, 1350, 1110, 1250), 395)),
        (((1024,) * 5, 347), ((1770, 1270, 1180, 1040, 1160), 677)),
    )
    for thresholds, ceiling in rows[index]:
        total = loss + values[0]
        for x, k, h in zip(values[1:], (1, 2, 3, 4, tau), thresholds, strict=True):
            a = F(k * (h - c.H))
            assert a >= 0
            price = F(c.HIGH[c.up(a.numerator, a.denominator)], c.EXP)
            total += x * price
        print("integrated", index, thresholds, float(total), flush=True)
        assert total * 1000 < ceiling


def main():
    for index in range(2):
        endpoint_grid(index)
    check_columns()
    high.verify_chords()
    print("class bounds", [int(10**8 * lower(w)) for _, _, w in groups()], flush=True)
    print(
        "cutoffs",
        [
            (float(x), float(cutoff(x)))
            for x in sorted({q for _, _, w in groups() for q in w})
        ],
        flush=True,
    )
    single = individual()
    core = coefficients()
    loss = fees()
    print("fees", float(loss), flush=True)
    assert loss < F(13345, 10**6)
    for index in range(2):
        verify_total(core, single, loss, index)


if __name__ == "__main__":
    main()

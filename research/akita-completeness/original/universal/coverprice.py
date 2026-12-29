import json
import sys
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise
from math import comb, factorial, log2
from pathlib import Path

from centeredlow import price as low_price
from rawface import eta, q
from setscharge import BUDGET, MAX_PLANE, OPTIONS, layer, price_tile
from spectralbase import chosen
from spectralbill import (
    ONE,
    TABLE,
    UNIT,
    C,
    counts,
    log_upper,
    power,
    quantile,
    scale,
    up,
)
from vectorprice import chain, parts

assert __debug__

TWO = [
    int(line.split()[1])
    for line in (
        Path(sys.modules["spectralbill"].__file__).resolve().parents[1]
        / "l3"
        / "two.txt"
    )
    .read_text()
    .splitlines()
]
assert TWO == sorted(TWO) and TWO[-1] == 512 * UNIT
X = tuple(range(174, 184))
Y = tuple(range(184, 192)) + tuple(range(120, 128))
Z = tuple(range(194, 204)) + tuple(range(130, 140))
DELETED = frozenset(X + Y + Z)
CUT = 175
COVER = "cover"
RATES = (17, 31, 16)
FEES = (11 * UNIT // 10, 12 * UNIT // 100)

soft = [c + up(102 * (c + 10**6), 2**16) for c in C]


def check_correction():
    from certificate import PROB, K, P, exp_up
    from table import tilts

    knots = [
        1,
        *range(1000, 20000, 1000),
        *range(20000, 45000, 500),
        *range(45000, 56000, 250),
        *range(56000, 82000, 500),
        *range(82000, 151000, 1000),
    ]
    for l, r in pairwise(knots):
        high = 0
        for t, i in zip((496, 529), tilts((l + r) // 2), strict=True):
            qtilt = Q(10000 - i, 10000)
            beta = PROB * ((qtilt**16 + qtilt**-16) / 2 - 1) / 256
            high += 65536 * 5 * K * qtilt**t * exp_up(beta * r) / P**2
        assert high * UNIT <= 102 * (C[min(len(C) - 1, l // 50)] + 10**6)
    assert soft == sorted(soft) and soft[-1] >= 512 * UNIT


def check_low():
    u, i = low_price(1, 0, 10, 0, 154)
    assert u < 25 * (11348 - 4816) ** 2
    print("one-cell threshold", u, "power", i, flush=True)


def group(z):
    return 0 if 12 <= z < 22 else 1 if 22 <= z < 30 else 2 if 32 <= z < 42 else -1


def histogram():
    a = [1]
    for _ in range(40):
        b = [0] * (len(a) + 64)
        for i, h in enumerate(a):
            for x in range(-8, 8):
                b[i + x * x] += h
        a = b
    assert sum(a) == 2**160
    mode = a.index(max(a))
    score = [
        0 if i <= mode else (a[mode] ** 4 // v**4).bit_length() - 1 if v else 640
        for i, v in enumerate(a)
    ]
    mass = [0] * (1 + max(score))
    high = [0] * len(mass)
    for i, (u, h) in enumerate(zip(score, a, strict=True)):
        mass[u] += h
        if h:
            high[u] = max(high[u], i)
    costs = [1]
    for _ in range(8):
        b = [0] * (4 * (CUT + 64))
        for i, h in enumerate(mass):
            if h:
                for j in range(min(len(costs), len(b) - i)):
                    b[i + j] += h * costs[j]
        costs = b
    outside = 1 << 1280
    for u, h in enumerate(costs):
        outside -= h
        if outside << CUT <= 1 << 1280:
            assert outside >= 0
            return u, high[: u + 1]
    raise AssertionError


@cache
def cover():
    limit, high = histogram()
    z, segments = chain((i, 28 * y) for i, y in enumerate(high))
    denom = 5
    unit = 10000
    options = [(0, up(z, denom * 50))]
    cost = 0
    x = denom * (50 * options[-1][1] + 1)
    for gain, t in segments:
        while x <= z + gain:
            y = cost + (x - z) * t * unit // gain
            if y > limit * unit:
                break
            options.append((y, up(x, denom * 50)))
            x += denom * 50
        z += gain
        cost += t * unit
        if cost > limit * unit:
            break
    assert options == sorted(options)
    return limit * unit, tuple(options)


@cache
def penalty(n, t):
    mass = counts(n)
    mode = mass.index(max(mass))
    p = []
    for i, h in enumerate(mass):
        slope, r = (23, 2) if t == RATES[2] else (65, 3)
        x = max(Q(50 * i - 4816 * n, 10000), -Q(slope, 200 * r))
        z = Q(slope, 100) * x + r * x * x
        if i > mode:
            z = max(z, Q(round((512 * n - log2(h) - 10) * 10**7), t * 10**7))
        p.append(round(UNIT * z))
    raw = sum(v * power(Q(t * x, UNIT)) for v, x in zip(mass, p, strict=True))
    raw += ONE << (512 * n - 6)
    h = max(0, log_upper(raw, ONE << (512 * n)))
    off = up(h * UNIT, t * scale)
    floor = (42 if n == 1 else 90) - 6
    good = [x - off for x in p]
    bad = [max(x, floor * UNIT // t) - off for x in p]
    assert sum(v * power(Q(t * x, UNIT)) for v, x in zip(mass, good, strict=True)) + (
        power(Q(-t * off, UNIT)) << (512 * n - 6)
    ) <= ONE << (512 * n)
    return good, bad


@cache
def response(tid, weight, y, clip=False):
    a = (TABLE, soft, TWO)[tid]
    return max(
        a[min(y + i, len(a) - 1)] - weight * max(0, 50 * i - 49 - 19264) ** 2
        for i in range(up(2 * 14336 + 2 * 11347 if clip else 4 * 14336, 50) + 1)
    )


@cache
def price(g, covered, y, clip):
    if g < 0:
        w = 60 if g == -1 else 25
        u = response(0, w, y)
        return max(response(1, w, y), u - FEES[-1 - g]) if covered else u
    w = 25 if g == 2 else 60
    assert not clip or g == 2
    value = response(0, w, y, clip)
    for n in range(1, min(g, 1) + 2):
        good, bad = penalty(n, RATES[g])
        value = max(
            value,
            max(response(1, w, y + i, clip) - p for i, p in enumerate(good)),
            max(
                response(0 if n == 1 else 2, w, y + i, clip) - p
                for i, p in enumerate(bad)
            ),
        )
    return value


@cache
def table(g, covered, new, clip=False):
    budget, options = cover() if new else (BUDGET, OPTIONS)

    def cost(y):
        return price(g, covered, y, clip)

    @cache
    def curve(y):
        return chain((b, cost(y + i)) for b, i in options)

    @cache
    def pieces(y):
        b, slopes = curve(y)
        keys = []
        active = [(b, 0)]
        for gain, t in slopes:
            prev, s = active[-1]
            active.append((prev + gain, s + t))
            assert 0 < t < 2**32
            keys.append(-((gain << 64) // t))
        return keys, active

    def val(y, num, den):
        if num < 0:
            return cost(y)
        keys, active = pieces(y)
        b, s = active[bisect_right(keys, -((num << 64) // den))]
        return b * den - s * num

    def dual(ys):
        _, slopes = parts(curve(y) for y in ys)
        b = budget
        for gain, t in slopes:
            if b <= t:
                return gain, t
            b -= t
        return 0, 1

    return cost, val, dual


def amount(b, op, caps, tab):
    if op != COVER:
        return price_tile(b, op, caps, tab)
    m = [caps[1 << i] for i in range(8)]
    _, val, dual = tab
    y = [up(x, 50) for x in b]

    def calc(num, den):
        total = num * cover()[0]
        slopes = []
        for i, r in zip(y, m, strict=True):
            values = [val(i + j, num, den) for j in range(1 + r)]
            slope = up(values[-1] - values[0], max(r, 1))
            slopes.append(slope)
            total += max(x - j * slope for j, x in enumerate(values))
        return up(total + layer(slopes, caps), den)

    return min(
        calc(*dual([x + min(k, r) for x, r in zip(y, m, strict=True)]))
        for k in (0, caps[-1] // 8, max(m))
    )


def small(z, counts_raw):
    if group(z) != 2:
        return False
    for j in range(8 * z, 8 * z + 8):
        p = 171 * j % 512
        for v in (p, p + 512):
            if counts_raw[((v - 448) % 1024) // 128] < 10:
                return False
    return True


def base(e, op, hs, counts_raw, full=True):
    omitted = DELETED if full else DELETED.difference(Z)
    fee = 3 * (2 * FEES[0] + 4 * FEES[1]) + sum(
        Q(150 * UNIT, t) for t in RATES[: (3 if full else 2)]
    )
    total = fee
    for z in range(64):
        image = [i for i in range((z - 30) % 64, 300, 64) if i not in omitted]
        b = [
            224 * (80 <= j < 272)
            + MAX_PLANE * (z < 30 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in image)
            for j in range(8 * z, 8 * z + 8)
        ]
        g = group(z) if z < 30 or full and group(z) >= 0 else -2
        covered = g < 0 and any(e[3312 + 8 * chosen(z) + i] for i in range(8))
        caps = [(x + 49 * i.bit_count()) // 50 for i, x in enumerate(hs[z])]
        tab = table(g, covered, op.get(z) == COVER, full and small(z, counts_raw))
        total += amount(b, op.get(z), caps, tab)
    return total / (512 * UNIT)


def verify():
    check_correction()
    check_low()
    assert len(DELETED) == 46 and set(X).isdisjoint(Y)
    for g, l in enumerate([X, Y, Z]):
        raw = [i for i in l if i >= 160]
        op = [i for i in l if i < 160]
        assert len({j % 10 for j in raw}) == len(raw)
        assert len({j % 10 for j in op}) == len(op)
        assert len({j // 10 for j in raw if j % 10 < 4}) == 1
        for z in range(64):
            assert sum((i + 30) % 64 == z for i in l) == (1 + min(1, g)) * (
                group(z) == g
            )
    retained = [chosen(z) for z in range(64) if group(z) not in (0, 1)]
    sizes = [sum(i // 10 == r for i in retained) for r in (16, 17, 19, 20, 21, 22)]
    assert sizes == [10, 4, 8, 10, 10, 4]
    for i in retained:
        assert i // 10 < 19 or (30 + i) % 64 >= 30
    for shift in range(2):
        weights = [0] * 16
        for i in range(12):
            if i < 4:
                slots = [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3, (4 * i + 5) % 16]
            else:
                k = [(i - 4 + j) % 8 for j in range(5)]
                slots = [4 * (v // 2) + 2 + v % 2 for v in k]
            assert len(set(slots)) == 5
            for t in slots:
                u = t % 4
                j = t - u + (u - 1 + shift) % 3 + 1 if u else t
                weights[j] += 5 if i < 4 else 1
        assert weights == [5, 10, 10, 10] * 4
    for n in [1, 2]:
        assert quantile(n) == [0, 10941, 18352][n]
    assert eta ** (20 * 128) < Q(1001, 1000)
    d = 1024
    assert 9 * ((8 * q**64 * 33 ** (2 * (d + 128))) + 12 * q**64) * 2**17000 < q**d
    assert 33**2 < q
    losses = {}
    losses["rank"] = Q(1, 2**17000) + Q(1, 2**320)
    losses["retained"] = Q(1001, 1000) * sum(comb(8 * b, 4) for b in sizes) / 2**168
    losses["primary"] = Q(1001, 1000) * (
        368 * Q(1, 2**160) + 3 * Q(1, 2**150) + 2 * Q(1, 2**151) + 160 * Q(1, 2**154)
    )
    losses["high"] = 64 * 255 * Q(1, 2**161)
    losses["earlier"] = Q(1, 2**146) + 120 * (
        Q(65**2, q**8) + 2 * 256 * factorial(8) * eta**32 / 2**178
    )
    losses["opening"] = 30 * (
        Q(144 * 81**2, q**8) + 24 * factorial(10) * eta**40 / 2**CUT
    )
    assert sum(losses.values()) * 2**136 < Q(8927, 10**6)
    for g in range(3):
        for n in range(1, min(g, 1) + 2):
            penalty(n, RATES[g])
        for y in (20, 280, 380, 515):
            tab = table(g, False, True)
            b, options = cover()
            assert b > 0
            for a, c in [(0, 1), (581, 1000), tab[2]([y] * 8)]:
                assert tab[1](y, a, c) == max(
                    tab[0](y + t) * c - x * a for x, t in options
                )
    print(
        "removed",
        len(DELETED),
        "opening charge",
        cover()[0],
        "cost",
        float(sum(losses.values()) * 2**136),
        flush=True,
    )


def replay(filename, flags):
    values = []
    eligible = 0
    for data, s in zip(
        Path(filename).read_text().splitlines(),
        Path(flags).read_text().splitlines(),
        strict=True,
    ):
        path, e, op, _, hs = json.loads(data)
        op = {int(k): v for k, v in op.items()}
        x = Path(path).read_bytes()
        assert len(s) == 30 and set(s) <= set("012") and len(x) == 3908608
        nn = [
            any(x[128 * (15808 + 128 * u) : 128 * (15808 + 128 * u + 128)])
            for u in range(109)
        ]
        counts_raw = [sum(nn[a::8]) for a in range(8)]
        eligible += int(min(counts_raw) >= 10)
        for z, i in enumerate(s):
            if i == "1":
                op[z] = COVER
            if i == "2":
                op[z] = [0] * 8
        row = tuple(base(e, op, hs, counts_raw, b) for b in (False, True))
        assert max(row) <= Q(370, 1000)
        if not values:
            for b in (False, True):
                erased = DELETED if b else DELETED.difference(Z)
                test = e.copy()
                for i in erased:
                    test[3312 + 8 * i : 3320 + 8 * i] = [14336] * 8
                test[:3312] = [14336] * 3312
                assert row[int(b)] == base(test, op, hs, counts_raw, b)
            assert base(e, op, hs, [0] * 8) >= row[1]
        values.append(row)
    print("count", len(values), "ten in every residue", eligible)
    for n, x in zip((26, 46), zip(*values, strict=True), strict=True):
        print(n, max(x), float(max(x)))


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(*sys.argv[1:])

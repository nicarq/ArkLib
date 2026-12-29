from fractions import Fraction as Q
from functools import cache
from math import log2

import bandclasses as b
import coupled as c
import prefixweighted as prefix

assert __debug__
ORDERS = (5, 9, 14)
QUADRATIC = Q(266, 1000)
WITNESS = 1300
EXTRA = 1700
FACTOR = 1 << 2500

SLOPE = 58
TANGENT = Q(78, 100)
LARGE = Q(113, 100)


def tangent_ratio(a, b, lo, s):
    x = max(lo, -s * a / ((s - 1) * b))
    return (a + b * x) / x**s


def marginal(q, y):
    a = 1 + SLOPE * (q * y - 1)
    b = SLOPE * (1 - q)
    return max(tangent_ratio(a, b, c.FLOOR, s) for s in (27, 81))


def steep():
    assert LARGE <= Q(23, 20) * Q(SLOPE - 1, SLOPE)
    for s in (27, 108):
        assert TANGENT * tangent_ratio(Q(1 - SLOPE), Q(SLOPE), Q(0), s) <= 1
    for n in c.TYPES:
        price = c.price(n)
        for sigma, table in enumerate(
            (c.ROOT / "single.txt", c.ROOT.parent / "l3" / f"direct{n + 2}.txt")
        ):
            cap = max(
                c.B + c.CAP[1] + b.I_CAP[d - sigma] + (n - 2 - d) * c.A
                for d in range(1, 4 - int(n == 10))
            )
            assert cap == (67713, 61413, 71753, 60753)[2 * (n - 9) + sigma]
            weights = {
                c.U[n - 9] / sum(c.U[j < 80] for j in cols)
                for cols in b.groups(b.regions())
                if any(9 + int(j < 80) == n for j in cols)
            }
            print(n, sigma, len(weights))
            for line in table.read_text().splitlines():
                v, p = map(int, line.split())
                y = Q(p, 10**9) / c.U[n - 9]
                if y < LARGE:
                    continue
                factor = max(
                    TANGENT
                    * (1 - Q(3, 20) * q / (1 - q)) ** 81
                    * marginal(q, y)
                    / (4 * q)
                    for q in weights
                )
                exponent = v - 49 - c.B - (n - 2 - sigma) * c.A - c.H
                assert exponent >= 0
                extra = c.LOW[max(0, v - 49 - cap - EXTRA - WITNESS)]
                assert price * c.LOW[exponent] * extra >= c.EXP**2 * factor


@cache
def parameters(k, q):
    grade, start = ((0, 0), (102, 8000), (120, 12000), (86, 11600), (74, 12800))[k]
    assert grade % 2 == 0 and 0 < start < c.CAP[k]
    p = Q(q, q - 1)
    lo = c.LOWER_RATE * p
    hi = c.RATE * p
    lower = Q(1)
    term = Q(1)
    upper = Q(1)
    terms = [FACTOR]
    for i in range(1, grade + 1):
        term *= lo * start / i
        lower += term
        upper *= hi / i
        terms.append(c.up(upper.numerator * FACTOR, upper.denominator))
    rho = Q(c.HIGH[c.up(q * start, q - 1)], c.EXP) / lower
    assert rho >= 1
    return start, terms, rho


def layers(mom, q, start, cap):
    logs = [(log2(x), i) for i, x in enumerate(mom) if x and i % 2 == 0]
    total = 0
    for left in range(start + 1, cap + 1, 16):
        right = min(left + 15, cap)
        y = log2(left)
        i = min(logs, key=lambda pair: pair[0] - pair[1] * y)[1]
        upper = c.HIGH[c.up(q * right, q - 1)]
        lower = c.LOW[q * (left - 1) // (q - 1)]
        total += c.up(mom[i], left**i) * (upper - lower)
    return Q(total, c.SCALE * c.EXP)


@cache
def offsets(k, opening, raw, first):
    mom = prefix.moments(k, opening, raw, first)
    prior = Q(mom[0], c.SCALE)
    z = prefix.estimate(k, opening, raw, first)

    def charge(q):
        start, terms, rho = parameters(k, q)
        poly = sum(mom[i] * a for i, a in enumerate(terms))
        bound = rho * Q(poly, c.SCALE * FACTOR) + layers(mom, q, start, c.CAP[k])
        claim = Q(c.rounded(bound), c.PRICE) ** (q - 1) * prior
        delta = claim / z**q
        shift = max(0, int(log2(delta) / log2(float(c.STEP)) / q))
        while c.LOW[shift] ** q * delta.denominator < delta.numerator * c.EXP**q:
            shift += 1
        return shift

    return tuple(charge(q) for q in ORDERS)


def chord(j):
    def square(h):
        return (256 * h - 136) ** 2 if h else 0

    slope = Q(2 * j + 1, square(j + 1) - square(j))
    intercept = j * j - square(j) * slope
    assert all(i * i <= intercept + slope * square(i) for i in range(9))
    return intercept, slope


def gram_price(n, total, largest, squares, q):
    assert n > 0 and total >= 0 and largest >= 0 and squares >= 0
    if total == 0:
        return Q(0)
    assert largest > 0
    best = Q(28672 * n)
    for j in range(8):
        a, d = chord(j)
        s = 2 * QUADRATIC * q * c.RATE * d * largest
        if s >= 1:
            continue
        w = Q(min(squares, largest * total), largest)
        fee = sum(s**i / Q(i + 1) for i in range(1, 16)) + s**16 / (17 * (1 - s))
        best = min(best, 448 * n * a + d * QUADRATIC * (total + fee * w))
    return best


def verify_chords():
    for x in range(-2184, 1912):
        h = (x + 136) // 256
        assert abs(h) <= 8
        assert h == 0 or x**2 >= (256 * abs(h) - 136) ** 2
    for j in range(8):
        chord(j)
    assert gram_price(1, 0, 0, 0, 5) == 0
    assert gram_price(1, 56000000, 600000, 22000000000000, 9) < 700
    assert gram_price(4, 224000000, 1500000, 85000000000000, 9) < 3000


def totals(first):
    keys = set()

    def collect(k, o, x, p):
        keys.add((k, o, x, p))
        return prefix.estimate(k, o, x, p)

    if first:
        values = prefix.totals(collect, TANGENT)
    else:
        values = b.totals(lambda k, h: collect(k, h[0], h[1], 0), TANGENT)
    for k in range(1, 5):
        data = [offsets(*key) for key in sorted(keys) if key[0] == k]
        worst = tuple(map(max, zip(*data, strict=True)))
        print(
            "products",
            126 if first else 118,
            "columns",
            k,
            "profiles",
            len(data),
            "largest shifts",
            worst,
            flush=True,
        )
    return values


def check():
    verify_chords()
    steep()
    b.cap()
    loss = (
        c.caps()
        + Q(512, 2**157)
        + Q(49, 100000 * 2**136)
        + Q(1, 2**168)
        + Q(1, 2**1490)
        + Q(2, 2**147)
    )
    factor = (1 + len(ORDERS)) * (1 + 4 * Q(c.EXP, c.LOW[WITNESS]))
    for first in (False, True):
        values = totals(first)
        lines = (
            (
                ((0, 1024, 1024, 1024, 1024), Q(17, 1000)),
                ((0, 2400, 1600, 1400, 1260), Q(304, 1000)),
            )
            if first
            else (
                ((0, 1024, 1024, 1024, 1024), Q(131, 10000)),
                ((0, 2600, 1800, 1500, 1390), Q(263, 1000)),
            )
        )
        for row, limit in lines:
            score = 2**136 * (loss + factor * c.joint_cost(values, row))
            print(row, float(score), flush=True)
            assert score < limit


if __name__ == "__main__":
    check()

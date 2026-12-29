import itertools
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from math import exp, factorial, log, log1p

import shortproduct as short
from shortproduct import ceildiv as up

assert __debug__
q = 2**32 - 99
Q = q**4
rho = F(2**32, q)
unit = short.UNIT
scale = short.S
width = 32
sub = 64
rawcaps = (14336, 28672, 40500, 50350, 59220, 67160, 74120, 80250)
orders = (30, 42, 25)
counts = (13, 7, 10)
raw_center = 6000
ordinary = (
    (6000, 6, 2),
    (6250, 8, 2),
    (6900, 4, 2),
    (10800, 1, 1),
)


class Pricing:
    def __init__(self, rate, centers, den, caps, bits, population):
        self.rate = rate
        self.base = F(short.STEP + rate, short.STEP)
        self.step = log1p(rate / short.STEP)
        self.lo, self.hi = short.powers(rate)
        self.centers = centers
        self.den = den
        self.caps = caps
        self.lower_goal = 16 * 2**bits
        for n, d in zip(population, den, strict=True):
            self.lower_goal *= F(1 + d, d) ** n
        self.goal = self.ceillog(self.lower_goal)
        self.fractional = [scale]
        l = scale
        r = 2 * scale
        while r > l + 1:
            m = (l + r) // 2
            if F(m, scale) ** sub >= self.base:
                r = m
            else:
                l = m
        assert F(r, scale) ** sub >= self.base
        for _ in range(sub - 1):
            self.fractional.append(up(self.fractional[-1] * r, scale))
        self.logs = [{} for _ in range(2)]
        self.bins = [
            sorted((v, p) for v, p in short.angular(i, False) if v <= caps[i])
            for i in (0, 1)
        ]
        self.values = [[p for v, p in row] for row in self.bins]
        self.pad = up(unit * rate * width**2, 32 * short.STEP)
        self.row = cache(self.row)
        self.envelope = cache(self.envelope)
        self.hull = cache(self.hull)

    def bound(self, j, upper):
        assert j >= 0
        a = self.hi if upper else self.lo
        if j < len(a):
            return a[j]
        b = self.bound(j // 2, upper) * self.bound(j - j // 2, upper)
        return up(b, scale) if upper else b // scale

    def ceillog(self, x):
        j = max(0, int((log(x.numerator) - log(x.denominator)) / self.step))
        while self.bound(j, False) * x.denominator < x.numerator * scale:
            j += 1
        return j

    def lowlog(self, i, z):
        v = self.logs[i].get(z)
        if v is not None:
            return v
        d = self.den[i]
        assert abs(z) < len(self.lo)
        w = self.lo[z] if z >= 0 else scale * scale // self.hi[-z]
        b = int(sub * log1p(exp(z * self.step) / d) / self.step)
        while b > 0:
            j, k = divmod(b, sub)
            if self.hi[j] * self.fractional[k] * d <= scale * (d * scale + w):
                break
            b -= 1
        v = b * (unit // sub)
        self.logs[i][z] = v
        return v

    def row(self, i, h):
        return tuple(self.lowlog(i, v - h) for v, p in self.bins[i])

    def envelope(self, i, a, h):
        return max(
            p * a - w for p, w in zip(self.values[i], self.row(i, h), strict=True)
        )

    def hull(self, i, a, h):
        points = [
            (y, self.envelope(i, a, y))
            for y in range(
                (h // width) * width, up(h + 14336, width) * width + 1, width
            )
        ]
        hull = []
        for y, k in points:
            while len(hull) >= 2:
                (x0, y0), (x1, y1) = hull[-2:]
                if (y1 - y0) * (y - x1) < (k - y1) * (x1 - x0):
                    break
                hull.pop()
            hull.append((y, k))
        assert all(u <= v for (_, u), (_, v) in itertools.pairwise(hull))
        xs = [x for x, _ in hull]

        def segment(x3):
            j = min(bisect_right(xs, x3 // 3), len(xs) - 1)
            (x0, y0), (x1, y1) = hull[j - 1], hull[j]
            assert 3 * x0 <= x3 <= 3 * x1
            return y0 * (3 * x1 - x3) + y1 * (x3 - 3 * x0), 3 * (x1 - x0)

        gap = 0
        for x, y in points:
            n, d = segment(3 * x)
            gap = max(gap, y - n // d)

        def price(x3, order):
            n, d = segment(3 * h + x3)
            e = up(order * (n + (gap + self.pad) * d), unit * d)
            return self.bound(max(e, 0), True)

        return price


@cache
def distribution(coeff):
    terms = [1]
    for w in coeff:
        nxt = [0] * (len(terms) + w * 64)
        for i, n in enumerate(terms):
            if n:
                for x in range(-8, 8):
                    nxt[i + w * x * x] += n
        terms = nxt
    return tuple((i, n) for i, n in enumerate(terms) if n)


def word_sets(axes):
    if axes == 1:
        return [((168,) * 4, 0), ((84, 168, 168, 168), 84 * 64)]
    if axes == 8:
        return [((12,) * 8 + (24,) * 24, 0)]
    return [((168 // axes,) * (4 * axes), 0)]


def rowcost(pricing, i, a, end, order, center, axes, minors):
    h = pricing.centers[i] + end - center
    evaluate = pricing.hull(i, a, h)

    def regular(weights, offset):
        assert len(weights) == 4 * axes and 64 * sum(weights) + offset == 3 * 14336
        total = sum(n * evaluate(offset + y, order) for y, n in distribution(weights))
        return (
            max(1, minors)
            * factorial(axes)
            * rho ** len(weights)
            * F(total, scale * 16 ** len(weights)) ** 8
        )

    base = max(regular(w, offset) for w, offset in word_sets(axes))

    def cap(energy):
        v = F(1)
        for x in energy:
            v *= F(evaluate(3 * x, order), scale)
        return v

    if minors == 2:
        return pricing.ceillog(base)
    degree = 1 + 8 * axes
    if minors == 0:
        assert axes == 6
        increments = [b - a for a, b in zip((0, *rawcaps[:-1]), rawcaps, strict=True)]
        assert increments == sorted(increments, reverse=True)
        critical = 8 * F(degree, Q) * cap(increments)
    else:
        critical = F(degree, Q) * cap([14336] * 8)
    if axes == 1:
        base = max(base, cap([14336, 224] + [0] * 6))
    return pricing.ceillog(base + critical)


def classcost(p, i, a, end, order):
    fixed = up(8 * order * p.envelope(i, a, p.centers[i] + end), unit)
    values = [rowcost(p, i, a, end, order, *route) for route in ordinary]
    return max(fixed, *values), [fixed, *values]


def slope(end):
    return min(240, max(100, 10 * round(F(60000 - 11 * end, 2000))))


def scan(p):
    assert sum(F(n, q) for n, q in zip(counts, orders, strict=True)) == 1
    assert unit % sub == 0
    end = up(p.goal, 12)
    while end > 0:
        a = slope(end)
        raw = max(
            rowcost(p, 0, a, end, orders[0], raw_center, 6, 0),
            up(8 * orders[0] * p.envelope(0, a, p.centers[0] + end), unit),
        )
        regular, small = classcost(p, 0, a, end, orders[1])
        heavy, large = classcost(p, 1, a, end, orders[2])
        val = 272 * F(p.envelope(0, a, p.centers[0] + end), unit) + sum(
            F(n * y, h)
            for n, y, h in zip(counts, (raw, regular, heavy), orders, strict=True)
        )
        x = F(p.goal + val - a * F(4992, 10), 12)
        low = max(0, up(x.numerator, x.denominator))
        print(end, a, low, small, large, flush=True)
        if low >= end:
            raise ArithmeticError("envelope did not descend")
        end = low
    return end


def main():
    from critical import audit_geometry

    audit_geometry()
    assert sum(counts) == 30 and 16 + 13 == 29
    assert factorial(12) * F(11, 4) ** 12 < 16 * 12**12
    assert min(center for center, _, _ in ordinary) >= raw_center
    assert raw_center == 6000 and 14336 == 224 * 64
    fee = F(17 * 16 * 65**2, Q**2)
    assert fee < F(1, 2**230)
    assert F(49, 100000) + F(1, 2**10) + fee * 2**136 + F(99053, 100000) < F(992, 1000)
    p = Pricing(2500, (51000, 56300), (256, 40), (106000, 110600), 148, (432, 80))
    for d, center, cap in zip(p.den, p.centers, p.caps, strict=True):
        assert p.goal + center + 14336 - 6000 + p.ceillog(F(d)) <= cap
    print(p.goal)
    assert scan(p) == 0


if __name__ == "__main__":
    main()

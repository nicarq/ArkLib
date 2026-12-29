from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, prod

from classes4 import fibers
from e4 import P, bigexp, cosine
from spectrum import spec
from tilted4 import X, masses, rho

from terminal import Q, expup

assert __debug__

base = F(66, 100)
even = F(355, 1000)
depth = 72


@cache
def characteristic(h, clip):
    def term(c):
        t = F(expup(2 * clip * c), Q)
        return (
            1
            - (1 - ((t - 1) / (t + 1)) ** 2) * (1 - F(cosine(int(4 * c * h))[1], P)) / 2
        )

    return prod(term(d) for d in (F(1, 2), 1, 2, 4))


def level(h):
    return 5 if h % 32 == 0 else (h & -h).bit_length() - 1


def signs():
    for e in range(3):
        for i in range(0, 32, 2**e):
            odd = level(i) == e
            following = level(i) == e + 1
            assert characteristic(i, rho) <= (base**odd * even**following) ** 2
            for j in range(0, 32, 2**e):
                n = odd + (level(j) == e)
                m = following + (level(j) == e + 1)
                assert (
                    characteristic(i + j, rho) * characteristic(i - j, rho)
                    <= (base ** (2 * n) * even**m) ** 2
                )


def multiply(a, b):
    c = Counter()
    for (i, x), s in a.items():
        for (j, y), t in b.items():
            if x + y < depth:
                c[i + j, x + y] += s * t
    return c


@cache
def enumerator(k):
    out = [
        (Counter({(0, 0): 1}), Counter({(1, 1 if j % 64 < 16 else 2): 1}))
        for j in range(128)
    ]
    while len(out) > 1:
        h = len(out) // 2
        entries = zip(out[:h], out[h:], strict=True)
        if k <= h:
            out = [(multiply(a, c), multiply(b, d)) for (a, b), (c, d) in entries]
        else:
            out = [
                (multiply(a, c) + multiply(b, d), multiply(a, d) + multiply(b, c))
                for (a, b), (c, d) in entries
            ]
            k -= h
    a, b = out[0]
    return a + b if k else a


@cache
def row(k):
    a = enumerator(k)
    b = enumerator(k - 1)
    assert a >= b
    counts = [0] * depth
    for (n, m), c in (a - b).items():
        rank = max(0, (31 * k + 127) // 128 - n)
        for i in range(rank + 1):
            if m + 2 * i < depth:
                counts[m + 2 * i] += c * comb(rank, i) * 2 ** (31 - rank)
    return counts


@cache
def rows(k, d):
    if d == 1:
        return row(k)
    h = rows(k, d - 1)
    return [
        sum(x * y for x, y in zip(h[: i + 1], row(k)[i::-1], strict=True))
        for i in range(depth)
    ]


@cache
def budget(k, d, rate):
    factor = F(bigexp(rate), Q) * (fibers(k) / 2**129) ** d
    den = factor.denominator
    num = factor.numerator
    value = 0
    left = den
    for j, c in enumerate(rows(k, d)):
        take = min(left, c * num)
        value += take * base**j
        left -= take
        if left == 0:
            break
    return (value + left * base**depth) / den


@cache
def periodic(p0, p1, d):
    def one(a):
        b = (31 - a) // 2
        h = F(p0 - X, X)
        counts = (1 + h) ** 126
        total = counts
        for i in range((b + a - 1) // a):
            total -= comb(126, i) * h**i * (1 - even ** (d * (b - a * i)))
        return base ** (2 * d * a) * total

    return 64 * F(p1, X) ** 2 * max(one(a) for a in range(1, 32, 2))


@cache
def price(step, d, rate):
    single = masses(step, 1)
    double = masses(step, 2)
    assert all(u <= x and v <= y for (u, v), (x, y) in zip(single, double, strict=True))
    cost = 0
    profile = []
    for p0, p1 in double[:3]:
        cost += 128 * F(p1 * p0**127, X**128) * base ** (31 * d) + periodic(p0, p1, d)
        profile.append([p1**r * p0 ** (128 - r) for r in range(129)])
    for k in range(1, 129):
        mass = sum(
            (s - t) * sum(a[r] for a in profile)
            for r, (s, t) in enumerate(zip(spec(128, k), spec(128, k - 1), strict=True))
            if r >= 2 and (r != 2 or k != 64)
        )
        cost += F(mass, X**128) * budget(k, d, rate)
    p0, p1 = double[3]
    small = F(181, 1000)
    cost += 128 * F(p1 * p0**127, X**128) * small ** (31 * d)
    cost += F((p0 + p1) ** 128 - p0**128 - 128 * p1 * p0**127, X**128) * small**d
    z = F(double[4][1], X)
    cost += (1 + z) ** 128 - 1 - 128 * z + 128 * z * F(33, 1000) ** d
    return 512 * cost


if __name__ == "__main__":
    signs()
    for step, d, r, a in [
        (90, 1, 36, 2),
        (90, 2, 98, F(".206")),
        (106, 2, 100, F(".488")),
    ]:
        v = price(step, d, r)
        print(step, d, r, float(v))
        assert v < a

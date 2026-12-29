import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range
from classes4 import fibers
from spectrum import spec

assert __debug__
scale = 10**14
odd = (F(".23"), F(".50"))
even = F("1.28")
parity = F("1.01")


def ex(n):
    y = scale
    for k in range(24, 0, -1):
        y = scale + n * y // (k * 10**6)
    return y


def fourier():
    assert scale > 10**10
    assert 2 * scale < factorial(25)
    trig = [tuple(cos_range(i, 32)[0] * scale // P for i in range(32))]
    assert all(cos_range(i, 32)[1] * scale <= P * (trig[0][i] + 2) for i in range(32))
    digits = range(-16, 16)
    trig = [
        tuple(trig[0][(r * d - offset) % 32] for r in digits)
        for d in range(1, 17)
        for offset in [0, 8]
    ]

    def norm(xs, t):
        return abs(sum(x * y for x, y in zip(xs, t, strict=True))) // scale + 1000

    assert 2520 * 256 + 7200 * 16 < 10**6
    err = F(3, 8) * (F(60 * 256, 10**6) ** 2 + F(200 * 16, 10**6) ** 2)
    for w in (1, 2):
        limits = (odd[w - 1], even - 1, parity - 1)
        for i in range(21 * w + 1):
            s = 60 * i
            mass = sum(ex(s * r * r) - 10 for r in digits)
            for j in range(-18 * w, 18 * w + 1):
                xs = [ex(s * r * r + 200 * j * r) for r in digits]
                values = [norm(xs, t) for t in trig]
                mags = [
                    isqrt(x * x + y * y) + 1
                    for x, y in zip(values[::2], values[1::2], strict=True)
                ]
                arr = (2 * sum(mags[::2]), 2 * sum(mags[1::2]) - mags[-1], mags[-1])
                assert all(
                    F(z, mass) * (1 + err) + 16 * err <= v
                    for z, v in zip(arr, limits, strict=True)
                ), (w, i, j, arr)
    assert (1 + 6 * (parity - 1) ** 2 + (parity - 1) ** 4) ** 32 < F("1.02")
    assert F(1, 8) * 31**2 * 4 <= 481


def product(p, q):
    z = Counter()
    for i, x in p.items():
        for j, y in q.items():
            z[i + j] += x * y
    return z


@cache
def words(n, k):
    return {i: x for i, x in enumerate(spec(n, k)) if x}


@cache
def upper(n, k):
    return Counter(words(n, k + 1)) - Counter(words(n, k))


@cache
def input_counts(k):
    if k == 128:
        return Counter(
            {(i, j): comb(32, i) * comb(96, j) for i in range(33) for j in range(97)}
        )
    h, a = divmod(k, 4)
    r = Counter()
    for i in range(1 << a):
        signs = {
            j
            for j in range(4)
            if sum((i >> u) & 1 for u in range(a) if (3 - u) & j == j) % 2
        }
        factors = [upper(32, h) if j in signs else words(32, h) for j in range(4)]
        last = product(factors[1], product(factors[2], factors[3]))
        for u, v in factors[0].items():
            for d, x in last.items():
                r[u, d] += v * x
    assert sum(r.values()) == 2**k
    return r


@cache
def output_counts(k):
    if k == 0:
        return Counter({0: 1})
    n, a = divmod(128 - k, 16)

    def basis(i):
        return frozenset(j for j in range(8) if i & j == j)

    space = {frozenset()}
    for i in range(n + 1, 8):
        space |= {s ^ basis(i) for s in space}

    def count(v):
        t = Counter()
        for s in space:
            y = s ^ v
            if not any(i in y and 8 - i in y for i in range(1, 4)):
                t[2 * len(y) - len({0, 4} & y)] += 1
        return t

    pair = [count(frozenset()), count(basis(n))]
    r = Counter()
    for b, z in words(16, 16 - a).items():
        t = Counter({0: z})
        for i in range(16):
            t = product(t, pair[int(i < b)])
        r.update(t)
    return r


unit = 10**90


def rounded(x):
    return -(-unit * x.numerator // x.denominator)


def moments(k):
    left = input_counts(k) - input_counts(k - 1)
    right = output_counts(k) - output_counts(k - 1)
    assert sum(left.values()) == 2 ** (k - 1)
    assert sum(right.values()) == sum(output_counts(k).values()) - sum(
        output_counts(k - 1).values()
    )
    x, y = odd
    cols = sorted((rounded(x**i * y**j), n) for (i, j), n in left.items())

    def together(z):
        a = cols.copy()
        b = sorted((rounded(z**m), n) for m, n in right.items())
        v = 0
        while a and b:
            u, p = a.pop()
            w, q = b.pop()
            h = min(p, q)
            v += u * w * h
            if p > h:
                a.append((u, p - h))
            if q > h:
                b.append((w, q - h))
        assert not b
        return F(v, unit**2) * parity**48

    base = F(".638") ** 2 * even
    low = F(".641")
    assert base < 1 and F(".702") ** 5 >= low**4 and F(".916") ** 5 >= low
    d = together(base * F(".702") ** 2)
    a = together(base)
    for r in range(1, 7):
        z = low * F(".916") ** (r - 1)
        avg = F(fibers(k), 2**98) * sum(z**m * n for m, n in right.items())
        value = d ** (r - 1) * a * avg**2
        den = 10**24
        x = int(float(value) ** (1 / r) * den * 1.00001) + 1
        bound = F(x, den)
        assert bound**r >= value
        yield bound


def sign_price():
    from maskpower import P as price
    from tiltfield import rates

    t = F("2.02")
    upper = price.upper
    assert (upper(t) + upper(-t)) * upper(F("-1.345")) < 2
    assert upper(2 * t) * (1 - F(".966")) < 1 + F(".966")
    assert upper(-2 * t) * (1 + F(".965")) < 1 - F(".965")
    assert 31 * (F("1.345") - F(".965") * t / 2) < F("11.5")
    assert all(
        31 * F(".966") / (64 * t) <= p <= F(".2625") and z >= 0 for p, z in rates()
    )
    assert 3 * upper(23) * F(12, 10**13) + F(".0131") < F(".06")
    assert 6 / F("21.75") ** 2 / (F("1.05") ** 2 + 4 + F(".53") ** 2) < F(".049") ** 2
    assert 1 / (8 * F(cos_range(7, 32)[0], P)) < F(".641")


def verify():
    sign_price()
    fourier()
    acc = [
        sum(t) ** r
        for r, t in enumerate(zip(*(moments(k) for k in range(1, 129)), strict=True), 1)
    ]
    print("Support moments", list(map(float, acc)))
    total = sum(comb(6, r) * x for r, x in enumerate(acc, 1))
    assert total < F(12, 10**13)
    print("Pair loss", float(total))


if __name__ == "__main__":
    verify()

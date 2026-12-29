from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

from dense import STARTS, patterns
from polynomial import Q

assert __debug__

CENTRE = 16 * 31
CYLINDERS = [(126, 31, ()), (122, 30, (126,)), (121, 29, (126, 122))]
BITS = 48


def unpack(v, size, den):
    data = v.to_bytes((2 * CENTRE + 1) * size, "little")
    c = [
        int.from_bytes(data[i : i + size], "little") for i in range(0, len(data), size)
    ]
    assert sum(c) == sum(comb(n, k) for n, k, _ in CYLINDERS) << (den - 98)
    assert c == c[::-1]
    return tuple(x >> (den - BITS) for x in c)


@cache
def fixed(values, extra):
    a = [1] + [0] * 31
    for i, v in enumerate(values):
        for j in range(min(i + 1, 31 - len(extra)), 0, -1):
            a[j] += (a[j - 1] << (144 * (16 - v))) + (a[j - 1] << (144 * (16 + v)))
    v = a[31 - len(extra)]
    for z in extra:
        v = (v << (144 * (16 - z))) + (v << (144 * (16 + z)))
    return v


def known(cell, r):
    a = [abs(cell[(r - i) % 128]) for i in range(128)]
    return unpack(
        sum(
            fixed(tuple(sorted(a[:n])), tuple(a[i] for i in force))
            for n, _, force in CYLINDERS
        ),
        18,
        129,
    )


def uniform(v):
    for i in (1, 2, 4, 8):
        v += v << (400 * i)
    return v


def signed(v):
    return v + (v << 400)


def single(v):
    return (signed(uniform(v)) << 3200) * 16


def double(v):
    for i in (2, 4, 8, 16):
        v += v << (400 * i)
    return (v + (v << 800)) * (2 * 256 * 16)


def plus(v):
    a = uniform(uniform(v))
    return a + (a << 800)


def minus(v):
    return uniform(uniform(v)) << 401


def both(v):
    return signed(signed(uniform(uniform(v))))


@cache
def image(groups, k):
    a = [1] + [0] * k
    for g, h in groups:
        prev = a
        a = [0] * (k + 1)
        for j, x in enumerate(prev):
            if not x:
                continue
            if max(g, h) < 2:
                a[j] += x
            if j < k:
                if h == -1:
                    a[j + 1] += single(x)
                elif g == h == 1:
                    a[j + 1] += both(x)
                else:
                    if g >= 1 and h < 2:
                        a[j + 1] += plus(x)
                    if h >= 1 and g < 2:
                        a[j + 1] += minus(x)
            if j + 2 <= k and min(g, h) > 0:
                a[j + 2] += double(x) << 6400
    return a[k]


def grid_key(r):
    keys = []
    for n, _, f in CYLINDERS:

        def typ(j, n=n, f=f):
            i = (r - j) % 128
            return 2 if i in f else int(i < n)

        groups = [(typ(j), -1) for j in (*range(16), *range(64, 80)) if typ(j)]
        groups.extend(
            (typ(16 * d + i), typ(64 + 16 * (4 - d) + i))
            for d in range(1, 4)
            for i in range(16)
        )
        keys.append(tuple(sorted(groups)))
    return tuple(keys)


def mul(a, b):
    def pack(p):
        return int.from_bytes(b"".join(x.to_bytes(13, "little") for x in p), "little")

    c = (pack(a) * pack(b)).to_bytes(13 * (len(a) + len(b) - 1), "little")
    return tuple(
        int.from_bytes(c[i + 6 : i + 13], "little") for i in range(0, len(c), 13)
    )


@cache
def grid5(keys):
    p = unpack(sum(image(k, 31) for k in keys), 50, 98 + 31 * 9)
    q = mul(p, p)
    return mul(mul(q, q), p)


def lower(a):
    top = cur = sum(a[:1024])
    for i in range(len(a) - 1024):
        cur += a[i + 1024] - a[i]
        top = max(top, cur)
    return sum(a) - top


@cache
def count(d, k, s):
    if k == 0:
        return int(s == 0)
    if d < 2 * k or s < 0:
        return 0
    return count(d - 1, k, s) + count(d - 2, k - 1, s - int((d - 2) % 4 == 0))


def envelope(mid):
    h = Counter(map(abs, mid))
    out = [1 << 140] * 993
    for omit in combinations_with_replacement(sorted(h), 2):
        v = h - Counter(omit)
        if sum(v.values()) != 126:
            continue
        z = fixed(tuple(sorted(v.elements())), ())
        raw = z.to_bytes(993 * 18, "little")
        y = [int.from_bytes(raw[i : i + 18], "little") for i in range(0, len(raw), 18)]
        assert sum(y) == comb(126, 31) << 31
        out = list(map(min, out, y))

    return tuple(x >> (129 - BITS) for x in out)


def check_transitions():
    digits = range(-8, 8)
    signs = (-1, 1)

    def coefficient(z):
        return 1 << (400 * z)

    for g, h in product(range(3), repeat=2):
        terms = [0, 0, 0]
        for i, j in product(range(2), repeat=2):
            if not (g // 2 <= i <= g and h // 2 <= j <= h):
                continue
            if i + j == 0:
                terms[0] = 1
            else:
                for u, v in product(digits, repeat=2):
                    for a, b in product(signs if i else (0,), signs if j else (0,)):
                        terms[i + j] += coefficient(
                            16 * (i + j) + a * (u + v) + b * (v - u)
                        ) * 256 ** (i + j - 1)
        for k in range(3):
            assert terms[k] == image(((g, h),), k)
    assert single(1) == 16 * sum(
        coefficient(16 + a * u) for u, a in product(digits, signs)
    )
    for n, k, f in CYLINDERS:
        assert k + len(f) == 31 and (not f or min(f) >= n)
        last = sorted([*range(n - k, n), *f])
        assert sum(comb(t, i + 1) for i, t in enumerate(last)) < 2**98


def check():
    check_transitions()
    assert comb(53, 31) < 2**98
    assert len(STARTS) == 7 and sum(j % 4 == 0 for j in STARTS) == 2
    words = count(36, 7, 2)
    assert words == 520338
    low, mid = patterns()
    assert [sum(x * x for x in row) for row in (low, mid)] == [14336, 12371]
    middle = envelope(mid)
    cost = 0
    for r in range(128):
        pair = mul(known(low, r), middle)
        mass = mul(mul(pair, pair), grid5(grid_key(r)))
        cost += lower(mass)
    grid = Fraction(74 * cost, 2**BITS)
    ratio = Fraction(16 * (2**28 - 99), Q) ** 640
    assert Fraction(12057, 10000) < grid < Fraction(12058, 10000)
    assert ratio > Fraction(9997, 10000)
    assert grid * ratio > Fraction(6, 5)
    budget_ratio = Fraction(words, 2 * 5 * 74 * 128)
    assert budget_ratio > 5
    print(
        "words", words, "grid", grid, "price in units of 2^-128 exceeds", budget_ratio
    )


if __name__ == "__main__":
    check()

import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import CYL, MASS, P, cos_range, exp_up, up
from earlier import G, abs_hat

assert __debug__

A = 629408
X = [2 * ((((i + 8) // 16 + 8) % 16 - 8) ** 2) - 43 for i in range(256)]
COS = [cos_range(16 * j) for j in range(64)]
SLOPE = (0, 3256, 3732, 4248, 4801, 5390, 6012, 6664, 7343, 8046)


def root(a, b, n):
    assert a >= 0 and b > 0 and n >= 1
    if not a:
        return 0
    c = max(0, (a.bit_length() - b.bit_length()) // n)
    hi = int((a / (b << (n * c))) ** (1 / n) * (1 << c)) + 1
    if b * hi**n < a:
        hi += max(1, hi // 10**12)
    for _ in range(7):
        y = ((n - 1) * hi + a // (b * hi ** (n - 1))) // n
        if y >= hi:
            break
        hi = y
    hi += int(b * hi**n < a)
    assert b * hi**n >= a > b * (hi - 1) ** n
    return hi


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


@cache
def spectral(q):
    a = G ** (48 * q)
    lower, upper = [], []
    for h, (l, u) in enumerate(COS):
        d = min(h, 64 - h)
        floor = G ** (min(4 * d * d, 48) * q)
        if q < 10:

            def curve(z):
                v = 1 - Q(SLOPE[q] * (P - z), 20000 * P)
                return a + (1 - a) * v**128

            assert curve(l) >= floor
            y = curve(u)
            z = curve(l)
            lower.append((P * z.numerator) // z.denominator)
        else:
            y = floor
            lower.append((P * y.numerator) // y.denominator)
        upper.append(up(P * y.numerator, y.denominator))
    price = []
    for j in range(64):
        a = b = 0
        for h, x in enumerate(upper):
            l, u = COS[(j * h) % 64]
            z = lower[h]
            b += max(x * u, z * u)
            a += min(x * l, z * l)
        if q >= 10:
            assert a >= 0
        price.append(up(max(0, b), 64 * P))
    return price


@cache
def heat(mr, n, k):
    return [exp_up(Q(mr * k * (u - P), 4 * n * P)) for _, u in COS]


@cache
def thermal(m, r, q, n, k):
    table = heat(m * r, n, k)
    v = spectral(q)
    return [
        min(P, up(sum(x * table[(h * j) % 64] for j, x in enumerate(v)), P))
        for h in range(33)
    ]


@cache
def weight(m, r, t):
    z = [P * sum(a for _, _, _, a in CYL[6:])] * 33
    for n, k, _, c in CYL[:6]:
        assert n >= 32
        a = thermal(m, r, t, n, k)
        b = thermal(m, r, 2 * t, n, k)
        for h in range(33):
            v = max(a[h], b[h]) ** 32 * b[h] ** (n - 32)
            z[h] += c * root(v * P ** (m * r), P**n, m * r)
    return [root(x**m * P**t, (P * MASS) ** m, t) for x in z]


@cache
def combined(ms, r, t):
    z = [P] * 33
    for m in ms:
        z = [up(x * y, P) for x, y in zip(z, weight(m, r, t), strict=True)]
    return z


@cache
def letters(i):
    f = [x**i for x in X]
    assert sum(f) % 256 == 0
    z = [0] * 33
    for h in range(1, 256):
        if h % 16 == 0:
            continue
        a = P * abs_hat(f, h)
        z[min(h % 64, 64 - h % 64)] += up(a.numerator, a.denominator)
    assert z[0] == 0
    return sum(f) // 256, z


def multiply(a, b, degree, count):
    c = Counter()
    for (i, r), x in a.items():
        for (j, s), y in b.items():
            if i + j <= degree and r + s <= count:
                c[i + j, r + s] += x * y * comb(i + j, i)
    return {index: up(x, P) for index, x in c.items() if x}


def raised(a, n, degree, count):
    if not n:
        return {(0, 0): P}
    if n == 1:
        return a
    h = raised(a, n // 2, degree, count)
    v = multiply(h, h, degree, count)
    return multiply(v, a, degree, count) if n % 2 else v


def scale(a, w):
    return {(i, r): v * w**i for (i, r), v in a.items()}


@cache
def onecell(ms, r, t, degree):
    a = {(0, 0): P}
    for i in range(1, degree + 1):
        x, y = letters(i)
        assert x >= 0
        if x:
            a[i, 0] = x * P
        if r:
            a[i, 1] = up(dot(y, combined(ms, r, t)), P)
    v = multiply(
        raised(a, 32, degree, r),
        raised(scale(a, 2), 96, degree, r),
        degree,
        r,
    )
    return tuple(v.get((i, r), 0) for i in range(degree + 1))


def cell_norm(ms, d):
    y = sum(onecell(ms, r, r, d)[d] for r in range(d + 1))
    return root(y * 1001, 1000 * P * 2**d, d)


@cache
def center(ms, t, k):
    out = {}
    for r in range(t + 1):
        s = onecell(ms, r, t, 2 * k)
        if not r:
            assert s[2] == P * A
        for j in range(k + 1):
            v = sum(
                comb(j, l) * (A if r else -A) ** (j - l) * s[2 * l]
                for l in range(j + 1)
            )
            if v:
                out[j, r] = abs(v)
    return out


@cache
def part(ms, n, c, k):
    total = 0
    for t in range(2 * k + 1):
        a = center(ms, t, k)
        b = multiply(
            raised(scale(a, 60), c, k, t),
            raised(scale(a, 25), n - c, k, t),
            k,
            t,
        )
        total += b.get((k, t), 0)
    return root(1001 * total, 1000 * P * 4**k, k)


def parts():
    for a in range(8):
        cells = [(448 + 128 * a + i) % 1024 for i in range(128)]
        for g in [cells] if a != 4 else [cells[:64], cells[64:]]:
            yield a, len(g), sum((3 * p + 1) % 512 < 240 for p in g)


def cohort(ms, k, target):
    assert k > 0 and k % 2 == 0
    total = 0
    for a, n, c in parts():
        counts = ms or (7 + (a < 4), 5 + (1 <= a <= 4))
        total += part(counts, n, c, k)
    prob = Q(total, 10600 * (target**2 - A)) ** k
    bits = (prob.denominator // prob.numerator).bit_length() - 1
    print(ms, k, target, total, bits, float(prob * 2**bits), flush=True)
    return bits, prob


def verify():
    assert sum(c for _, _, c in parts()) == 480
    assert Q(2**32, 2**32 - 99) ** 4096 < Q(1001, 1000)
    for i in range(256):
        assert abs_hat([1] * 16, i) <= G ** min(min(i, 256 - i) ** 2, 192)


if __name__ == "__main__":
    verify()
    for ms in ((7, 5), (), (8, 6), (12,), (14,), (6, 4)):
        for k in (2, 4, 6):
            cohort(ms, k, 1728)
        if ms:
            print(ms, [cell_norm(ms, j) for j in (2, 4, 6, 8)], flush=True)

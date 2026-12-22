from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, isqrt, prod

from geometry import BLOCKS, Q


def part(k, t=12, m=8):
    if k == 0:
        yield ()
    elif m:
        for j in range(1, min(k, t) + 1):
            for rem in part(k - j, j, m - 1):
                yield (j,) + rem


shapes = tuple(x for k in range(13) for x in part(k))


def key(arr):
    return tuple(sorted((x for x in arr if x), reverse=True))


@cache
def splits(x):
    c = Counter()
    for u in product(*(range(k + 1) for k in x)):
        v = tuple(i - j for i, j in zip(x, u))
        c[key(u), key(v)] += prod(comb(i, j) for i, j in zip(x, u))
    return [(u, v, t) for (u, v), t in c.items()]


@cache
def one(k):
    return F(sum((2 * j * j - 43) ** k for j in range(-8, 8)), 16)


@cache
def first(u):
    return prod(one(k) for k in u)


@cache
def pair(x):
    return sum(c * first(u) * first(v) for u, v, c in splits(x))


@cache
def rootceil(x):
    x = F(x)
    z = isqrt(x.numerator // x.denominator)
    return z + (z * z < x)


def localerror(x, cov):
    if not x:
        return 0
    gap = F(99, Q)
    n = sum(x)
    spent = 4 * gap * 85**n
    for u, v, c in splits(x):
        if u and v:
            if n == 2:
                spent += c * cov * 4
            else:
                a = first(tuple(2 * i for i in u))
                b = first(tuple(2 * i for i in v))
                spent += c * ((1 + gap) * rootceil(a * b) + abs(first(u) * first(v)))
    return spent


DEN = 2**64


def add(a, b):
    return {
        x: (sum(c * a[u] * b[v] for u, v, c in splits(x)) + DEN - 1) // DEN
        for x in shapes
    }


def sum64(a):
    b = add(a, a)
    b = add(b, b)
    b = add(b, b)
    b = add(b, b)
    u = {x: v * 2 ** sum(x) for x, v in b.items()}
    return add(add(u, u), add(b, u))


@cache
def ensemble(cov):
    exact = {x: pair(x) for x in shapes}
    assert min(exact.values()) >= 0
    start = {x: ceil(v * DEN) for x, v in exact.items()}
    pure = sum64(start)
    full = sum64({x: ceil((exact[x] + localerror(x, cov)) * DEN) for x in shapes})
    return (
        {x: F(pure[x], DEN * 800 ** sum(x)) for x in shapes},
        {x: F(full[x] - pure[x], DEN * 800 ** sum(x)) for x in shapes},
    )


coeffs = (
    (364449842473, 114127452044, 15042460219, 1007761968, 32328084),
    (212966067335, 59505508419, 7260410543, 458190698, 21983534),
    (156343692543, 56055983181, 8711112934, 707806167, 34233712),
    (150011867241, 54080190891, 8468750757, 692213209, 34361309),
)
mu = (379401844, 220199474, 165055335, 158484524)
wts = [
    (F(84296800, 23047809599), [2, 3]),
    (F(162804297, 46095619198), [3]),
    (F(336818195, 46095619198), [0, 1, 3]),
    (F(87289022, 23047809599), [1, 2]),
]
h = F(3, 1030124260072)
p = F(200, 199) * F(37, 25000) * 509958579976 * h * F(5, 3)
cost = F(200, 199) * F(37, 25000) * 512000000000 * h * F(25, 9)


def multiply(x, y):
    v = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            v[i + j] += a * b
    return v


def ev(a, x):
    return sum(z * x**k for k, z in enumerate(a))


J = (-1330, -1007, 4092, 816, -1418, -98, 100)
J2 = multiply(J, J)
tri = multiply(multiply([F(19, 200), 1], [F(-1, 10), 1]), [F(-43, 200), 1])
quad = multiply(tri, tri)


def coeff(i):
    a = list(coeffs[i])
    a[0] -= 1000 * mu[i]
    d, e = a[3:]
    rem = multiply([-5, 11, -7, 1], [d + 7 * e, e])
    b = [x - y for x, y in zip(a, rem)]
    assert b[3:] == [0, 0]
    x = F(6980 - 4816, 400)
    k = ev(rem, x) / ev(J2, x)
    return tuple(a), tuple(b[:3]), k


def polypowers(a, n):
    p = {(): 1}
    yield p
    for _ in range(n):
        t = Counter()
        for x, v in p.items():
            for j, a0 in enumerate(a):
                if j == 0:
                    t[x] += v * 8 * a0
                else:
                    if len(x) < 8:
                        t[key(x + (j,))] += v * (8 - len(x)) * a0
                    for m, s in enumerate(x):
                        t[key(x[:m] + x[m + 1 :] + (s + j,))] += v * a0
        p = t
        yield p


def dotpoly(mom, z, err=False):
    return sum((abs(v) if err else v) * mom[x] for x, v in z.items())


d = F(1003291, 10**6)
eps = F(1, 2**97)
eta = F(913, 10**7)
density = F(Q, Q - 99 * 128)
spec = tuple(
    F(224 * m, 400000)
    for m in [390656, 659910, 461232, 412203, 363817, 315534, 267366, 217111]
)


def mag(a):
    return sum(ev(tuple(map(abs, a)), x) for x in spec)


def abs_sum(u, z):
    return sum(abs(v) * z[key((j,))] for j, v in enumerate(u))


def root(x):
    return F(rootceil(x * 10**30), 10**15)


def report():
    exact, restricted = ensemble(F(41, 10))
    assert exact[(2,)] * 400**2 == 157352
    assert exact[(1,)] == 0 and len(shapes) == len(set(shapes))
    for j in range(13):
        assert first((j,)) * 16 == sum((2 * x * x - 43) ** j for x in range(-8, 8))
    zero = d * (F(Q + 99, 16 * Q) ** 6 + eps * 2200**6)
    assert zero < F(1, 10**7)
    print("single-plane zero bound in trillionths", ceil(zero * 10**12))
    anc = d * (
        density * 157352 + 400**2 * (2 * eta * restricted[(2,)] + eps * max(spec) ** 2)
    )
    print("one live centered energy squared <=", ceil(anc))
    plane = d * (density * 4816 + eps * (4816 + 400 * max(spec)))
    print("one energy mean <=", ceil(plane))
    masses = {}
    allowance = {}
    meanpos = {}
    for weight, bands in wts:
        for i in bands:
            a, b, k = coeff(i)
            sc = h / weight / 1000
            ya = list(polypowers(a, 2))
            yb = list(polypowers(b, 6))
            assert -1000 < dotpoly(exact, ya[1]) / 8 <= 0
            ref = p + cost * (
                sc * dotpoly(exact, ya[1]) + F(4, 3) * sc**2 * dotpoly(exact, ya[2])
            )
            ref += F(9, 5) * sum(
                v * sc**j * dotpoly(exact, z) for j, (v, z) in enumerate(zip(quad, yb))
            )
            ref += 7 * 8 * k * sc * sum(v * exact[key((j,))] for j, v in enumerate(J2))
            assert ref >= p + F(9, 5) * quad[0]
            mass = cost * (
                sc * dotpoly(restricted, ya[1], True)
                + F(4, 3) * sc**2 * dotpoly(restricted, ya[2], True)
            )
            mass += F(9, 5) * sum(
                abs(v) * sc**j * dotpoly(restricted, z, True)
                for j, (v, z) in enumerate(zip(quad, yb))
            )
            mass += 7 * 8 * k * sc * abs_sum(J2, restricted)
            v, u = sc * mag(a), sc * mag(b)
            allmass = (
                p
                + cost * (v + F(4, 3) * v**2)
                + F(9, 5) * ev(tuple(map(abs, quad)), u)
                + 7 * k * sc * mag(J2)
            )
            assert allmass < 2**75
            bill = d * weight * (2 * eta * mass + eps * allmass)
            squared = (
                (h / 1000) ** 2
                * d
                * (
                    density * dotpoly(exact, ya[2])
                    + 2 * eta * dotpoly(restricted, ya[2], True)
                    + eps * mag(a) ** 2
                )
            )
            sd = root(squared) + 8 * root(zero) * h * abs(ev(a, F(-4816, 400))) / 1000
            print(
                "band",
                i,
                "weight",
                weight,
                "one sign mass (millionths)",
                ceil(mass * 10**6),
                "bill (trillionths)",
                ceil(bill * 10**12),
                "sd (billionths)",
                ceil(sd * 10**9),
            )
            masses[i] = max(masses.get(i, 0), bill)
            allowance[i] = sd
            delta = 2 * eta * dotpoly(restricted, ya[1], True) + eps * mag(a)
            offset = density * root((1 - 1 / density) * dotpoly(exact, ya[2]))
            meanpos[i] = (
                root(d * squared) + d * h * (offset + delta) / 1000
            ) / 2 + 8 * zero * h * abs(ev(a, F(-4816, 400))) / 1000
    total = sd = rows = up = 0
    for b in BLOCKS:
        n = 2 if b in (0, 3) else 3
        rows += n
        bands = []
        for r in range(10):
            (band,) = {
                sum((3312 + 80 * b + 8 * r + j) % 512 >= t for t in (80, 240, 272))
                for j in range(8)
            }
            bands.append(band)
        up += sum(sorted((meanpos[i] for i in bands), reverse=True)[:n])
        total += sum(sorted((masses[i] for i in bands), reverse=True)[:n])
        sd += sum(sorted((allowance[i] for i in bands), reverse=True)[:n])
    assert rows == 22
    print("upper positive contribution in billionths", ceil(up * 10**9))
    print("raw price units", ceil(up / h))
    print("all 22 additional fees ppb", ceil(total * 10**9))
    print("all 22 centered multiplier norm (billionths)", ceil(sd * 10**9))
    print("centered multiplier squared (billionths)", ceil(sd**2 * 10**9))
    print(
        "older selection margin ppb before selection.md", 100174 - ceil(total * 10**9)
    )


if __name__ == "__main__":
    report()

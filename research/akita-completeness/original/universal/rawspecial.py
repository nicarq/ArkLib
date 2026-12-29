from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, gcd, log2

from rawface import q


def mat(p):
    a, b, c, d = p
    return [
        (a, 2 * b, 2 * c, 2 * d),
        (b, a + c, b + d, c),
        (c, b + d, a, b - d),
        (d, c, b - d, a - c),
    ]


def mul(p, y):
    return tuple(sum(a * b for a, b in zip(row, y)) for row in mat(p))


def norm(p):
    a, b, c, d = p
    t = a * a + 2 * (c * c - b * b - d * d)
    u = 2 * a * c - b * b - 2 * b * d + d * d
    return abs(t * t - 2 * u * u)


def amp(x):
    return sum(abs(i) for i in x)


@cache
def interval(x, w):
    a = [1]
    for i in x:
        b = [0] * (len(a) + 15 * i)
        for j, c in enumerate(a):
            for k in range(16):
                b[j + i * k] += c
        a = b
    z = sum(a[: w + 1])
    best = z
    for i in range(w + 1, len(a)):
        z += a[i] - a[i - w - 1]
        best = max(best, z)
    return F(best, 16 ** len(x))


def forms(lam, b):
    return [list(x) + list(y) for x, y in zip(mat(lam), mat(mul(lam, b)))]


one = (1, 0, 0, 0)


def inverse(x):
    a, b, c, d = x
    t = a * a + 2 * (c * c - b * b - d * d)
    u = 2 * a * c - b * b - 2 * b * d + d * d
    n = t * t - 2 * u * u
    y = mul((a, -b, c, -d), (t, 0, -u, 0))
    assert mul(y, x) == (n, 0, 0, 0) and n % q
    return y, n


def energies(v):
    v %= q
    if v > 7 * (2**32 - 1) // 15:
        v -= q
    a = []
    for i in range(8):
        r = (v + 8) % 16 - 8
        a.append(r * r)
        v = (v - r) // 16
    assert v == 0
    return sorted(a, reverse=True)


def safe(x, b, l, w):
    y, n = inverse((1 - x[0], -x[1], -x[2], -x[3]))
    g = gcd(n, *y)
    y = [i // g for i in y]
    n = n // g
    k = sum(abs(i) * j for i, j in zip(mat(y)[l], w)) + 16 * abs(n)
    return tuple(
        max(sum(energies(z * pow(n, -1, q))[:m]) for z in range(-k, k + 1))
        for m in range(3, 9)
    )


CAP = (192, 196, 196, 196, 214, 239)


def charge(b, l):
    widths = [15 * amp(r) for r in forms(one, b)]
    full = widths
    if b[2]:
        alt = (-b[0], 0, 1, 0)
        full = widths + [15 * amp(r) for r in forms(alt, b)]
        assert mul(alt, b) == one
    assert max(full) <= 60
    bad = F(0)
    for x in product(range(-8, 9), *(range(-4, 5) for i in range(3))):
        if x in (one, (0,) * 4):
            continue
        rows = forms(x, b)
        if b[2]:
            rows += forms(mul(x, alt), b)
        if any(max(map(abs, r)) * 7 > w for r, w in zip(rows, full)):
            continue
        p = min(
            interval(tuple(sorted(abs(i) for i in r if i)), w)
            for r, w in zip(rows, full)
        )
        if p > F(63, 100) and (
            norm((1 - x[0], *(-v for v in x[1:]))) in (1, 2, 4, 8, 16)
            or x == (-2, 0, 0, 0)
        ):
            assert all(z <= v for z, v in zip(safe(x, b, l, widths), CAP))
        else:
            bad += 64 * p**63
    return bad


def projections():
    def base(i):
        return tuple(int(j == i) for j in range(4))

    for l in range(8):
        for i in range(8):
            f, g = base(i), base(i - 4)
            p = (
                [f[0]]
                + [f[j] + g[4 - j] for j in range(1, 4)]
                + [g[0]]
                + [g[j] - f[4 - j] for j in range(1, 4)]
            )

            def get(j, p=p):
                return p[j % 8] * (1 if j // 8 % 2 == 0 else -1)

            y = [2 * get(l)] + [get(l + j) + get(l - j) for j in range(1, 4)]
            k = min(l, 8 - l)
            if k == 0:
                z = tuple(2 * a for a in f)
            elif k == 4:
                z = tuple(2 * a for a in g)
            else:
                b = [None, (-1, 0, 1, 0), one, (1, 0, 1, 0)][k]
                u = tuple(a + (1 if l <= 4 else -1) * d for a, d in zip(f, mul(b, g)))
                z = tuple((1 if l <= 4 else -1) * d for d in mul(base(k), u))
            assert tuple(y) == z, (l, i, y, z)


def review():
    projections()
    assert __debug__ and 2 * 420**2 < q and 120**4 < 2**28
    first = comb(15, 3) * F(1, 16) ** 12
    prime = 15 * F(1, 2) ** 48 + 28 * comb(48, 3) * F(6, 16) ** 45
    large = 121**4 * 61**4 * F(4, 16) ** 48
    small = 31 * 15**3 * 64 * F(7, 16) ** 63
    prices = [
        charge(b, l)
        for b, l in [((0,) * 4, 0), (one, 2), ((1, 0, 1, 0), 3), ((-1, 0, 1, 0), 1)]
    ]
    per = 2 * sum(prices) + 8 * (first + prime + large + small)
    assert per < F(1, 2**19)
    return per


if __name__ == "__main__":
    print(-log2(review()))

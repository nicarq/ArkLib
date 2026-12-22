from fractions import Fraction as F
from functools import cache
from math import ceil, comb, gcd, isqrt, log2

from rowlimits import BOTH, ONE
from rowwidths import TAX

Q = 2**32 - 99
DEN = 2**256
W = tuple(
    F(x, 1000)
    for x in (
        1000,
        760,
        452,
        333,
        180,
        246,
        261,
        219,
        180,
        219,
        261,
        246,
        180,
        333,
        452,
        760,
    )
)
V = tuple(
    F(x, 1000)
    for x in (1000, 910, 725, 460, 0, 460, 650, 460, 0, 460, 650, 460, 0, 460, 725, 910)
)
SCORE = (F(1, 2**97), F(913, 10**7))


def upper_root(x, n=2, den=DEN):
    y = ceil(x * den**n)
    if not y:
        return F()
    if n == 1:
        return F(y, den)
    if n == 2:
        return F(isqrt(y - 1) + 1, den)
    a = 1 << (-(-y.bit_length() // n))
    while True:
        b = (a * (n - 1) + y // a ** (n - 1)) // n
        if b >= a:
            break
        a = b
    a += int(a**n < y)
    assert (a - 1) ** n < y <= a**n
    return F(a, den)


def bits(x):
    return log2(x.numerator) - log2(x.denominator)


def check_digits():
    unit = F(1, DEN)
    u = upper_root(F(2))
    low1 = upper_root(2 + u - unit) / 2 - unit
    low3 = upper_root(2 - u) / 2 - unit
    upper1 = upper_root(2 + u) / 2
    upper3 = upper_root(2 - u + unit) / 2
    edges = (1, upper1, u / 2, upper3, 0, -low3, -(u - unit) / 2, -low1, -1)

    def absolute(items, den):
        items = tuple(items)
        return (
            upper_root(
                sum(edges[abs((x - y + 8) % 16 - 8)] for x in items for y in items)
            )
            / den
        )

    for t in range(1, 16):
        f = absolute((t * x for x in range(-4, 4)), 8)
        g = absolute((t * x for x in range(-4, 0)), 8)
        assert f <= F(845, 1000) * W[t] and g + F(1, 8) <= W[t], (t, float(f), float(g))
    for c in range(1, 16):
        d = absolute((c * x for x in range(4)), 4) if c % 4 else F()
        assert d <= V[c]
        delta = absolute((0, c + 8), 8)
        for t in range(1, 16):
            a = max(
                absolute((t * x + c * (x < s) for x in range(-4, 4)), 8) for s in (0, 1)
            )
            assert d * max(a, F(845, 1000) * a + delta) <= V[c] * W[t], (
                c,
                t,
                float(a * d),
                float(V[c] * W[t]),
            )
    for n in (3, 4):
        assert 5 * sum(16**j for j in range(n)) >= 3 * sum(4**j for j in range(n)) ** 2
    assert F(2**32, Q) ** (8 * 12 * 256) < 2
    assert gcd(16, Q) == 1
    assert 2 * (2**32 - Q) * 190464 <= 2**32
    assert F(1, 2**129) + F(2**130, 4**TAX) < SCORE[0]
    assert (
        F(118453795965701925162118850689, 1298074214633706907132624082305024)
        + F(8 * 3**32, 4**TAX)
        < SCORE[1]
    )
    assert F(1, 2**98) + F(2 ** (130 + 8 * 640), 2**5888) < SCORE[0]


@cache
def code(n, r):
    assert 0 <= r <= n
    if r == n:
        return (1,) + (0,) * n
    if r == 0:
        return tuple(comb(n, i) for i in range(n + 1))
    out = [0] * (n + 1)
    k = n // 2
    if r >= k:
        for i, a in enumerate(code(k, r - k)):
            out[2 * i] = a
    else:
        for i, a in enumerate(code(k, r)):
            for j in range(k - i + 1):
                out[i + 2 * j] += (a << i) * comb(k - i, j)
    assert sum(out) == 2 ** (n - r)
    return tuple(out)


@cache
def collision(v):
    a = code(128, v)
    total = sum(
        a[j + j] * comb(j + j, j) * comb(128 - j - j, 31 - j) for j in range(32)
    )
    return min(F(1), F(total, 2**196), F(2 ** (128 - v), 2**98))


@cache
def sparse_kernel(v, lanes, h):
    values = [(i, x) for i, x in enumerate(code(128, 128 - v)) if x]

    def value(a, d=1024):
        p = sum(x * a**i * d ** (128 - i) for i, x in values)
        u = ceil(F(p << 48, d**128))
        return ceil(F(u**lanes * d**h, (1 << (48 * lanes)) * a**h))

    def increasing(a, d=1024):
        return sum((i * lanes - h) * x * a**i * d ** (128 - i) for i, x in values) >= 0

    lo, hi = 1, 1024
    while lo < hi:
        mid = (lo + hi) // 2
        if increasing(mid):
            hi = mid
        else:
            lo = mid + 1
    return min(value(lo), value(max(1, lo - 1)))


@cache
def mass(h, a, b=1):
    def cost(w):
        return sum(upper_root(x**a, b) for x in w[::h])

    u, v = cost(W), cost(V)
    return upper_root(u**112 * max(u, v) ** 16, 1)


@cache
def distribution(signs, merged):
    vals = []
    if signs:
        for a in range(32):
            j = 0 if merged else a
            vals.append((comb(128, a) << j, F(comb(128 - a, 31 - a), 2 ** (129 + j))))
    else:
        for a in range(32):
            for b in range(32 - a):
                c = 31 - a - b
                j = b if merged else 0
                count = (comb(128, b) * comb(128 - b, 2 * c)) << (b + 2 * c - j)
                prob = F((comb(2 * c, c) * comb(128 - b - 2 * c, a)) << (a + j), 2**258)
                vals.append((count, prob))
    return vals


@cache
def norm(signs, merged, a, b):
    den = 2 ** (200 * a)
    z = sum(n * upper_root(x**a, b, den) for n, x in distribution(signs, merged))
    return upper_root(z**b, a)


def holder(signs, merged, t, a, b):
    h = 2 ** (signs + merged)
    x = mass(h, t * a, a - b)
    return norm(signs, merged, a, b) * upper_root(x ** (a - b), a)


@cache
def maximum(t, signs=False):
    if not t:
        return F(1)
    if signs:
        t = min(2, t)
        a, b = (5, 4) if t == 1 else (3, 2)
        return max(holder(True, False, t, a, b), holder(True, True, t, 2, 1))
    t = min(16, t)
    a, b = [
        (6, 5),
        (3, 2),
        (2, 1),
        (5, 2),
        (5, 2),
        (3, 1),
        (4, 1),
        (4, 1),
        (5, 1),
        (5, 1),
        (5, 1),
        (6, 1),
        (6, 1),
        (6, 1),
        (6, 1),
        (6, 1),
    ][t - 1]
    return max(holder(False, False, t, a, b), holder(False, True, t, 3, 1))


@cache
def ball(n, t, h):
    return sum(comb(n, j) * t**j for j in range(h + 1))


def tally(n, h, t):
    return comb(n // 128, t) * sum(
        comb(t * 128, i) * 15**i * ball(n - t * 128, 3, h - i) for i in range(t, h + 1)
    )


def minkowski(lanes, h, t, s, cap):
    trivial = upper_root(cap, s)
    small = upper_root((1 + 3 * W[4] ** s) ** (128 * (lanes - t)), 1)
    upper = comb(lanes, t) * mass(1, s) ** t * small
    bound = F(1, 2**98) * trivial
    for v in range(1, 126):
        ballsize = sparse_kernel(v, lanes, h)
        bound += collision(v) * min(trivial, upper_root(upper * ballsize, s))
    return bound**s


def moment(n, c, t):
    d = ceil(c - F(3 * c * c, 5 * n))
    a, b = 1, 0
    for u in range(2, t + 1):
        a, b = b, 2 * (u - 1) * (d * a + b)
    return F(b, c**t)


@cache
def weak(n, h):
    assert h <= 12 and sum(code(128, 113)[1 : h + 1]) == 0
    eligible = F(sum(comb(16, t) * comb(8 * t, 31) for t in range(17)), 2**114)
    lanes = n // 128
    single = lanes * sum(
        comb(128, t) * 7**t * ball(512, 1, h - t) for t in range(1, h + 1)
    )

    def clustered(m):
        if m < 2:
            return 0
        return sum(comb(lanes, i) * comb(128 * i, m) for i in range(1, 1 + m // 2))

    zero = sum(clustered(m) for m in range(2, h + 1))
    one = lanes * sum(
        comb(128, t)
        * 7**t
        * sum(clustered(m) * ball(512, 1, h - t - m) for m in range(2, h + 1 - t))
        for t in range(1, h - 1)
    )
    return single, zero + one, eligible


@cache
def spectral(n, k, j, rows):
    h = 4 * j
    lanes = n // 128
    assert sum(code(128, 126)[1:63]) == 0
    if k == 2:
        assert j == 2
        single, clusters, eligible = weak(n, h)
        return (
            single * maximum(1, True) ** rows
            + clusters * eligible**rows
            + ball(n, 7, h) * (maximum(2, True) ** rows + F(1, 2 ** (31 * rows)))
        )
    total = F()
    for t in range(min(lanes, h) + 1):
        cap = tally(n, h, t)
        value = cap * maximum(t) ** rows
        if t <= 5:
            for s in range(6, 11):
                value = min(
                    value, minkowski(lanes, h, t, s, cap) * maximum(t) ** (rows - s)
                )
        total += upper_root(value, 1)
    return total


def cost(n, c, j, spec):
    return moment(n, c, 2 * j) + upper_root(2 * spec * moment(n, c, 4 * j))


def check(L, k, r, j, T):
    n = L * 2048
    rows = 12 if k == 1 else 8
    spec = spectral(n, k, j, rows)
    exceptional = F()
    if T:
        second = 85 if k == 1 else 21
        assert T > second
        exceptional = cost(n, n, j, spec) * F(second, T - second) ** (2 * j)
    assert exceptional < SCORE[k - 1]
    a, b = 0, n - 1
    while b > a + 1:
        c = (a + b) // 2
        if cost(n, c, j, spec) + exceptional >= SCORE[k - 1]:
            a = c
        else:
            b = c
    s = (n - b - 1) // k + 1
    c = n - k * (s - 1) - 1
    m = (128 if k == 1 else 31) * rows + 1
    height = T * n if T else 64 * k * s
    power = 32 if T and k == 1 else 16
    assert m + r // k < s <= n // k
    assert Q ** (2 * (s - m - r // k)) * power ** (2 * k * (s - m)) > height ** (k * s)
    bound = cost(n, c, j, spec) + exceptional
    assert bound < SCORE[k - 1]
    print(k, L, r, j, T, c, s, *(round(bits(x), 5) for x in (spec, bound)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError()
    check_digits()
    assert F(1, 2**98) + F(2**130 * 31**853, 2**5888) < SCORE[0]
    print("k L r j T c s log2(spectrum) log2(bound)")
    for k, grid in ((2, ONE), (1, BOTH)):
        for L, args in grid.items():
            check(L, k, *args)

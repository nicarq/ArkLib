"""Push two correlated digit statistics through the L3 column-price bound."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, isqrt

from earlier import BUDGET
from spectral_test import TABLE
from tiles import UNIT, quantile, square_cdf

assert __debug__
STEP = 100
STOP = 57344
CLIP = 6300
BITS = 74
ONE = 1 << BITS


def up(a, b):
    return -(-a // b)


def sqrt_up(a):
    return isqrt(a - 1) + 1 if a else 0


def roots():
    q = 2 * ONE
    out = []
    for _ in range(28):
        t = sqrt_up(q * ONE)
        assert t * t >= q * ONE
        q = t
        out.append(t)
    return out


ROOTS = roots()


@cache
def exp2up(x):
    high, low = divmod(ceil((1 << len(ROOTS)) * x), 1 << len(ROOTS))
    v = ONE
    for i, t in enumerate(reversed(ROOTS)):
        if (low >> i) & 1:
            v = up(v * t, ONE)
    return v << high


@cache
def even_cdf():
    r = [1]
    for i in range(128):
        offsets = [(k // 2) ** 2 * (1 if i < 32 else 2) for k in range(-8, 8, 2)]
        y = [0] * (len(r) + max(offsets))
        for u in offsets:
            for j, v in enumerate(r):
                y[u + j] += v
        r = y
    assert sum(r) == 1 << 384 and len(r) == 14336 // 4 + 1
    assert sum(4 * j * v for j, v in enumerate(r)) == 4928 << 384
    return r


@cache
def mix(m):
    _, _, _, mu, v = BUDGET[m]
    end = 14336 + CLIP
    d = end - mu
    base = d * d + v
    w = base << 384
    freq = [0] * (up(28672, 10) + 1)
    assert d * mu > v > 0
    freq[up(mu * d - v, d * 10)] += d * d << 384
    freq[up(end, 10)] += v << 384
    for i, f in enumerate(even_cdf()):
        if i * 4 > CLIP:
            freq[up(end, 10)] -= base * f
            freq[up(14336 + i * 4, 10)] += base * f
    assert min(freq) >= 0 and sum(freq) == w
    nonzero = [(10 * i, x) for i, x in enumerate(freq) if x]
    cross = [0] * (20 * (len(freq) - 1) + 1)
    for a, x in nonzero:
        for b, y in nonzero:
            cross[a + b] += x * y
    assert sum(cross) == w * w
    return w * w, [(i, r) for i, r in enumerate(cross) if r]


@cache
def counts(n):
    k = quantile(n)
    x = square_cdf(n)
    r = [0] * (up(k, 50) + 1)
    for j in range(k + 1):
        r[up(j, 50)] += x[j] - (x[j - 1] if j else 0)
    assert sum(r) == x[k] and min(r) >= 0
    return r


@cache
def kernel(n, a):
    p = [exp2up(Q(x, UNIT) * a) for x in TABLE]
    grid = counts(n)
    end = (STOP + 31000 + STEP * 3) // 50
    p.extend([p[-1]] * max(0, end + len(grid) + 1 - len(p)))
    return [
        up(
            sum(v * b for v, b in zip(grid, p[j : j + len(grid)], strict=True)),
            1 << (n * 512),
        )
        for j in range(end + 1)
    ]


def reduced(n, r, a, groups):
    k = kernel(n, a)

    def take(t):
        u = k[up(t + r, 50)]
        b = groups
        while b > 1:
            assert b % 2 == 0
            u = sqrt_up(u * ONE)
            b //= 2
        return u

    return take


@cache
def spline(n, r, a, groups, stop=STOP + 20):
    at = reduced(n, r, a, groups)
    a0 = at(STEP)
    a1 = at(2 * STEP)
    d = 2 * up(a1 - a0, 2)
    y = a0
    c = 0
    co = []
    for j in range(0, stop + 1, STEP):
        assert d >= 0 and y >= a0 and y + d >= a1
        a2 = at(j + 3 * STEP)
        c = max(c, up(a2 - 2 * a1 + a0, 2))
        co.append((y + d // 2, d, c))
        y += d
        d += 2 * c
        a0, a1 = a1, a2
    return co


def average(m, n, r, a, groups):
    co = spline(n, r, a, groups)
    w, z = mix(m)
    t = 0
    for x, q in z:
        i, l = divmod(x, STEP)
        y, d, c = co[i]
        t += (y * STEP**2 + l * d * STEP + l * l * c) * q
    return up(t, w * STEP**2)


def test(m, g, a, A, B):
    groups = 512 // g
    rows = [(80, 5, A), (160, 4, A + 224), (32, 5, B + 224), (240, 5, B)]
    t = 1
    costs = []
    for weight, n, r in rows:
        e = average(m, n, r, a, groups)
        costs.append(e)
        t *= e**weight
    power = Q(39, 40) * a * g + BITS * 512
    bits = int(power) - (t - 1).bit_length()
    print("m", m, "g", g, "tilt", a, "caps", A, B, "bits", bits, flush=True)
    assert bits >= 146
    return bits, costs


def check():
    for m, A in [(10, 10500), (11, 11000), (12, 11750), (13, 11750)]:
        test(m, 64, Q(5), A, 3250)
    for m, A in [(11, 10000), (12, 10000), (13, 10500)]:
        test(m, 32, Q(9), A, 3250)
    for m, A in [(10, 11750), (11, 11750), (12, 11750), (13, 13250)]:
        test(m, 512, Q(4, 5), A, 3250)
    density = Q(2**32, 2**32 - 99)
    assert density ** (2048 * 110) < Q(101, 100)
    assert density ** (128 * 300) < Q(1001, 1000)
    coin = Q(101, 100) * Q(1001, 1000) * Q(101, 100)
    # carry/argument.md, First passing draws at L0, L1 and L2
    assert Q(10000000000, 10000000000 - 47198061) < Q(101, 100)
    assert sum(Q(112) ** k / factorial(k) for k in range(240)) > 2**161
    total = (
        Q(1, 2**152)
        + coin
        * (Q(1, 2**155) + Q(512, 2**161) + Q(1, 2**146) + Q(1, 2**148) + Q(512, 2**160))
        + Q(39, 40) ** 4096
    )
    assert total < Q(1, 2**145)
    print("fraction of 2^-145", float(total * 2**145))


if __name__ == "__main__":
    check()

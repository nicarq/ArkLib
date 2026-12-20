import sys
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "highcost"))
import high
from high import BETA, FACTOR, GRID, PROB, SELECT, M, N, P, Q, S, cos_bound

if not __debug__:
    raise RuntimeError("Run with assertions.")
UNIT = 10**14
EXP = 10**28
SUB = 32
ONE = (UNIT, 0, 0, 0, 0)
ZERO = (0, 0, 0, 0, 0)
TRANS = F(201, 200)
NPT = 157353
COSS = [cos_bound(4 * k) for k in range(128)]


def up(a, b):
    return -(-a // b)


def euclid(a, b):
    return isqrt(a * a + b * b) + 1 if a or b else 0


def component(y, k, i=0):
    a = b = 0
    for r, j in enumerate(y):
        l, h = COSS[(k * r - i) % 128]
        a += j * (l if j >= 0 else h)
        b += j * (h if j >= 0 else l)
    return max(-a, b)


def raw_fourier(y, k):
    return euclid(component(y, k), component(y, k, 32))


@cache
def digit_phi():
    return tuple(
        min(UNIT, up(raw_fourier([1] * 16, k) * UNIT, GRID * 16)) for k in range(128)
    )


@cache
def transform(low):
    out = [[0] * 5 for _ in range(65)]
    for parity in (0, 1):
        for r in range(5):
            if low:
                y = [
                    (2 * (((2 * t + parity + 8) % 16) - 8) ** 2 - 44 + 2 * parity) ** r
                    for t in range(128)
                ]
            else:
                y = [
                    (2 * ((((2 * t + parity + 8) // 16 + 8) % 16) - 8) ** 2 - 43) ** r
                    for t in range(128)
                ]
            for k in range(65):
                if k == 0:
                    v = up(abs(sum(y)) * UNIT, 128 * 2**r * factorial(r))
                elif low == (k % 16 == 0) and r:
                    v = up(
                        (1 + (k < 64)) * UNIT * raw_fourier(y, k),
                        128 * 2**r * factorial(r) * GRID,
                    )
                else:
                    v = 0
                out[k][r] = max(out[k][r], v)
    assert out[0][0] == UNIT and out[0][1] == 0
    return tuple(map(tuple, out))


def kernel_point(a, b, load):
    lo = up(load * 49 * (GRID - a) * EXP, 400 * GRID * 2**SUB)
    hi = load * 49 * (GRID - b) * EXP // (400 * GRID * 2**SUB)
    x, y = EXP - lo, up(EXP**2, EXP + hi)
    assert 0 <= x <= y <= EXP
    for _ in range(SUB):
        x = x * x // EXP
        y = up(y * y, EXP)
    return x, y


@cache
def kernel(load):
    e = [kernel_point(a, b, load) for a, b in COSS]
    out = []
    for k in range(128):
        high_sum = 0
        for j, (l, h) in enumerate(e):
            c = COSS[(j * k) % 128][1]
            high_sum += c * (h if c >= 0 else l)
        out.append(up(high_sum * UNIT, EXP * GRID * 128))
    assert all(v >= 0 for v in out) and UNIT <= sum(out) <= UNIT + 10**8
    return out


def ceilsqrt(n):
    return isqrt(n - 1) + 1 if n else 0


@cache
def gridroot(x, q):
    assert 0 < x <= UNIT
    n = x * UNIT ** (q - 1)
    a = ceil(UNIT * (x / UNIT) ** (1 / q))
    while a**q < n:
        a += 1
    while (a - 1) ** q >= n:
        a -= 1
    assert (a - 1) ** q < n <= a**q
    return a


@cache
def vectors(m):
    vals = digit_phi()

    def row(k):
        return [up(vals[k * j % 128] ** m, UNIT ** (m - 1)) for j in range(128)]

    return [row(k) for k in range(65)]


def fold(k):
    return min(k % 128, (-k) % 128)


@cache
def singles(load, m):
    f = kernel(load)
    return tuple(
        min(UNIT, up(sum(a * b for a, b in zip(row, f)), UNIT)) for row in vectors(m)
    )


@cache
def matched(load, m, low):
    p = singles(load, m)
    labels = [k for k in range(1, 65) if low == (k % 16 == 0)]
    out = [UNIT] * 65
    for k in labels:
        out[k] = max(ceilsqrt(p[fold(k + t)] * p[fold(k - t)]) for t in labels)
    return out


@cache
def phase(m, mx, h, p, l, low, j):
    load = h * mx * p
    denom = 2 * load * m
    a = singles(load, m)
    b = singles(load, 2 * m)
    c = matched(load, m, low)
    out = [0]
    for k in range(1, 65):
        counts = [(a[k], 32), (b[k], 32 * (4 - j)), (c[k], 32 * (j - 1))]
        terms = sorted((v, t) for v, t in counts if t)
        assert sum(t for v, t in terms) == 128
        x = UNIT
        for u, (v, t) in enumerate(terms):
            power = l * (t - 4 * (u == 0))
            x = up(x * gridroot(v, denom) ** power, UNIT**power)
        out.append(x)
    return tuple(out)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def times(a, b):
    return tuple(up(sum(a[i] * b[r - i] for i in range(r + 1)), UNIT) for r in range(5))


def inner(a, b):
    return tuple(up(sum(x * y for x, y in zip(a, row)), UNIT) for row in zip(*b))


@cache
def group(m, mx, h, p, l, low, w):
    raw = transform(low)
    out = []
    for j in range(5):
        if j > mx:
            out.append(ZERO)
            continue
        c = ONE
        for _ in range(4 - j):
            c = times(c, raw[0])
        if j:
            v = inner(phase(m, mx, h, p, l, low, j), raw)
            for _ in range(j):
                c = times(c, v)
        out.append(tuple(comb(4, j) * x * w**i for i, x in enumerate(c)))
    return tuple(out)


def bimult(a, b):
    out = [ZERO] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b[: 5 - i]):
            out[i + j] = plus(out[i + j], times(x, y))
    return tuple(out)


def power(a, n):
    v = (ONE, ZERO, ZERO, ZERO, ZERO)
    while n:
        if n % 2:
            v = bimult(v, a)
        a = bimult(a, a)
        n //= 2
    return v


@cache
def cell(m, mx, h, p, l, low):
    return bimult(
        power(group(m, mx, h, p, l, low, 1), 8),
        power(group(m, mx, h, p, l, low, 2), 24),
    )


@cache
def moments(l, h, p, blow):
    out = [ZERO] * 5
    types = (False, False) + (True,) * blow
    for row in product(range(5), repeat=len(types)):
        m = sum(row)
        if m > 4:
            continue
        mx = max(row)
        v = ONE
        for j, k in zip(row, types):
            v = times(v, cell(m, mx, h, p, l, k)[j])
        out[m] = plus(out[m], v)
    return [[F(factorial(r) * x, UNIT) for r, x in enumerate(v)] for v in out]


def fourth(v, point):
    if not point:
        return v[4]
    return (
        v[4]
        + F(4, 1000) * v[3]
        + 6 * NPT * v[2]
        + 8 * NPT * 397 * v[1]
        + 3 * NPT**2 * v[0]
    )


@cache
def slope(i, d, blow, point):
    shift = d + 224 * bool(blow)
    top = 19040 + 18816 * bool(blow) + 9520 * point
    assert top + shift <= high.WALLEND
    a = high.wall(i)
    assert a[shift][0] == 0
    best = 0
    den = 1
    for k in range(1, top + 1):
        u, v = a[k + shift]
        if u * den > best * v * k**4:
            best, den = u, v * k**4
    return F(best, den) / BETA


@cache
def offered(l, h, p, blow, point):
    vals = moments(l, h, p, blow)
    return fourth(vals[0], point), sum(fourth(v, point) for v in vals[1:])


def charge(l, h, d, theta, blow=0, proj=False, extra=0):
    total = F(0)
    exponents = []
    for i, n in enumerate(N):
        point = bool(proj and i < 2)
        v = slope(i, d, blow, point)
        offers = []
        for p in range(2, 11):
            mu, s = offered(l, h, p, blow, point)
            r = theta - mu * v
            if r <= 0:
                continue
            delta = TRANS * (v * s) ** p * F((p - 1) ** (p - 1), p**p) / r ** (p - 1)
            offers.append((delta, p))
        if not offers:
            return None
        delta, p = min(offers)
        exponents.append(p)
        total += n * M[i] * P[i][-1] * BETA * delta
    return ceil((total + S * extra) * FACTOR * PROB), tuple(exponents)


def output():
    assert SELECT * F(2**32, Q) ** (14 * 4 * 128) < TRANS
    assert NPT <= 397**2 and 9856 + 18816 == 28672
    for low in [False, True]:
        print(
            "twice parity grid channel reference divided by factorials",
            low,
            *transform(low)[0],
            flush=True,
        )
    for l, h, blow, extra in [
        (12, 2, 0, F(1, 2**100)),
        (12, 1, 0, F(1, 2**100)),
        (12, 1, 2, F(1, 2**100)),
        (11, 1, 2, F(1, 2**100)),
        (14, 1, 2, 0),
    ]:
        for proj in (False, True):
            print(
                "blocks, groups, low channels, projected", l, h, blow, proj, flush=True
            )
            for d in (0, 200, 400, 600, 800):
                line = []
                for t in (4, 6, 8, 10):
                    candidate = charge(l, h, d, F(t, 10), blow, proj, extra)
                    if candidate is None:
                        assert t < 10
                        line.append("-")
                        continue
                    cost, ps = candidate
                    line.append(str(cost) + "/" + ",".join(map(str, ps)))
                print("guard, ppb/exponents at .4 .6 .8 1", d, *line, flush=True)


if __name__ == "__main__":
    output()

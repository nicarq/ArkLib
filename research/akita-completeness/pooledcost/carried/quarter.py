from fractions import Fraction as Q
from functools import cache
from itertools import product
import json, sys
from guide import root
from math import ceil

sys.path.insert(0, str(root / "pooledcost/coupled/middle"))
from angles import C, R, up, exp_minus
from analytic import power

assert __debug__

PPM = 10**6
BANDS = json.load(open("pairbands.json"))
KNOTS = [
    int(v) for v in (root / "pooledcost/coupled/middle/hinges.txt").read_text().split()
]


def rotate(a):
    return a[1:] + (-a[0],)


def orbit(v):
    for z in [v, v[::-1]]:
        for _ in range(8):
            yield z
            z = rotate(z)


def cap(v):
    def q(v):
        a, b, c, d = map(abs, v)
        return max(a + c + 2 * max(b, d), 2 * max(a, d) + 2 * max(b, c))

    return 8 * max(map(q, orbit(v)))


def norm(v):
    return sum(map(abs, v))


def modes(K):
    return [
        v
        for k in range(1, K + 1)
        for v in sorted(
            {
                max(orbit(v))
                for v in product(range(-k, k + 1), repeat=4)
                if norm(v) == k and cap(v) <= 64
            }
        )
    ]


@cache
def rates(n):
    a = min((R - C[t] - 1) * 245000 // (R * t * t) for t in range(1, n + 1))
    b = 0
    if n < 64:
        b = 74
        while exp_minus(b * n * n, 246000)[1] > C[n] - 1:
            b += 1
        assert all(exp_minus(b * t * t, 246000)[1] <= C[t] - 1 for t in range(1, n + 1))
    return a, b


@cache
def exponential(a):
    return exp_minus(a, PPM)


@cache
def pwr(a, n, sign):
    assert n >= 0
    if a * n > 40 * PPM:
        return 1 if sign == -1 else 0
    return power(exponential(a)[sign < 0], n, sign)


@cache
def bound(k, g, z, U, V, r, s):
    h, l = rates(k)
    lo = U * (g * 1000 + 2 * min(z * r, z * s)) // 1000
    hi = up(V * (g * 1000 + 2 * max(z * r, z * s)), 1000)
    L = min(lo, up(537 * 30 * k * k, 245))
    top = pwr(h, lo, -1)
    if L:
        assert 3 * lo <= 160 * L
        v = pwr(h, lo - L, -1)
        top += up(3 * lo * (v - top), 160 * L)
    bot = pwr(l, hi, 1) if l else 0
    assert 0 <= bot <= top <= R
    return (bot * PPM // R, up(top * PPM, R))


def feature(key):
    a, b, c, d = key
    return cap(key), a * a + b * b + c * c + d * d, a * b + b * c + c * d - d * a


def ranges(U0=0, U1=430250, Y0=0, Y1=708):
    for a, b, w in BANDS:
        a = max(a, U0)
        b = min(b, U1)
        if a >= b:
            continue
        for u in range(a, b, 1000 if b <= 80000 else 5000):
            h = min(b, u + (1000 if b <= 80000 else 5000))
            for l, r in [(0, 400), (400, 600), (600, 680), (680, 700), (700, 708)]:
                l = max(l, Y0)
                r = min(r, Y1)
                if l >= r:
                    continue
                step = (
                    50
                    if r <= 400
                    else 20
                    if r <= 600
                    else 10
                    if r <= 680
                    else 5
                    if r <= 700
                    else 2
                )
                for x in range(l, r, step):
                    yield u, h, x, min(r, x + step), w


def grid(keys, bins):
    fs = list(map(feature, keys))
    for u, h, x, y, w in bins:
        yield [bound(*p, u, h, x, y) for p in fs], [up(v, 224) for v in w]


def sink(keys, bins):
    print(len(keys), len(bins))
    for v in keys:
        print(*v)
    for a, w in grid(keys, bins):
        print(*[x for p in a for x in p], *w)


if __name__ == "__main__":
    sink(modes(int(sys.argv[1])), list(ranges(*map(int, sys.argv[2:]))))

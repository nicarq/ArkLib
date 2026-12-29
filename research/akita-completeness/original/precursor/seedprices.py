from functools import cache
from math import ceil, comb, factorial

from l5 import P, cosine
from law import F, exp
from zprice import logup

assert __debug__
SCALE = 10**6
UNIT = 10**18
SIGMA = F(1365, 2)
WIDTH = 224
RADIUS = 22
MAX_POWER = 60


def first(r):
    y = (99 * r) % 64
    return 1 + 15 * min(1, F(22 * min(y, 64 - y), 7 * 64))


def positive(j, r):
    n = 64**j
    a = F(r, 64)
    h = 1 + (6 * j - 1) * F(694, 1000)
    q = F(22, 7) * min(a, 1 - a)
    sine = min(1, q - q**3 / 6 + q**5 / 120)
    v = 1 + 15 * min(1, 312 * a / n)
    return sine * ((v / a + h + 15 * F(61, 10)) / F(314, 100) + 2 + F(8, n))


@cache
def aliases(j, r):
    x = first(r) if j == 0 else positive(j, r) + positive(j, 64 - r)
    return ceil(UNIT * x)


@cache
def series(t):
    assert 0 < t * 1024 <= 2
    vals = []
    error = 2 * F(2**36, factorial(36))
    assert UNIT * error < 1
    for x in range(-32, 32):
        term = (x * x) * t
        y = sum(term**k / factorial(k) for k in range(36))
        vals.append(ceil(UNIT * (y + error)))
    den = (sum(vals) - 128) * P
    modes = []
    for r in range(1, 64):
        upper = sum(cosine(r * i)[1] * w + 2 * P for i, w in enumerate(vals))
        assert upper >= 0
        modes.append(-(-upper * UNIT // den))
    return modes


@cache
def log_pair(j, s):
    if not s:
        return 0
    a = 0
    for w, n in ((1, 32), (2, 96)):
        c = series(w * s / SCALE)
        num = UNIT**2 + sum(u * aliases(j, r) for r, u in enumerate(c, 1))
        a += n * logup(num, UNIT**2)
    return a


def opening_slopes(it):
    result = {m: [set() for _ in range(MAX_POWER + 1)] for m in (1, 2)}
    for f in (it.faces.MAIN, it.faces.BROAD, it.faces.EARLY):
        for m, h in it.faces.layout(f):
            if m not in result:
                continue
            for j in range(4):
                r0 = s0 = 0
                result[m][0].add(F(0))
                for r, pairs in it.terms(m, h, j).items():
                    _, s = min((a, z) for z, a in pairs if z <= RADIUS * r)
                    for i in range(r0 + 1, r + 1):
                        z = F((s0 * (r - i) + s * (i - r0)), r - r0)
                        assert 0 <= z <= RADIUS * i
                        result[m][i].add(z)
                    r0, s0 = r, s
                assert r0 == MAX_POWER
    return result


def charge(which, slopes):
    both = F(3, 2)
    cost = [0] * (MAX_POWER + 1)
    for k in range(18, 24):
        w = both if (k < 20) == (which == 1) else 1
        price = []
        for i, ls in enumerate(slopes[1 + (k >= 21)]):
            vals = []
            for s in ls:
                opening = 0 if which == 2 and k < 21 else log_pair((k % 3) * 2, s)
                vals.append(opening + (s * w - i * both * RADIUS) * WIDTH * SIGMA)
            price.append(max(vals))
        cost = [
            max(cost[r - i] + price[i] for i in range(r + 1))
            for r in range(MAX_POWER + 1)
        ]
    return (max(cost) + MAX_POWER * RADIUS * both * WIDTH * SIGMA) / SCALE


def verify(it):
    assert exp(F(693, 1000), True) < 2 < exp(F(694, 1000), False)
    assert exp(F(51, 10), False) > 156
    assert 64 * 128 == 8192 and 128 * 32 == 4096
    assert 1 + F(3, 2**24) < exp(F(1, 100), False)
    assert F(463 + 300, 1000) * (1 + F(3, 2**24)) + F(1, 2**22) + F(4, 2**27) < F(
        764, 1000
    )
    assert F(4096 * 2 * (comb(64, 1) + comb(64, 2)), 2 ** (2048 - 100 - 635)) < F(
        1, 2**170
    )
    assert 440 < 635 * F(693, 1000)
    for u in it.GRID[1:]:
        assert min(v for row in it.Z[u] for v in row) >= 76496 * u
    trial_count = comb(124, 64) * 3 * 4 * 141
    assert trial_count < 2**134
    alpha = F(693, 1000)
    t = 74 * (1 + F(28, 3 * 4096))
    energy = WIDTH * (t * SIGMA * 80 + 2 * 74 * 13000) / SCALE
    print("energy exponents", float(energy / alpha), flush=True)
    assert energy < 1933 * alpha
    assert 1933 + 90 + 24 < 2048
    slopes = opening_slopes(it)
    for which in (1, 2):
        cost = charge(which, slopes)
        print("range exponents", which, float(cost / alpha), flush=True)
        assert cost < 1860 * alpha
    assert 1860 + 160 + 24 < 2048
    assert 2 * F(comb(64, 1) + comb(64, 2), 2**200) + F(9, 2**180) + F(
        3 * trial_count, 2**320
    ) < F(1, 4096 * 2**160)

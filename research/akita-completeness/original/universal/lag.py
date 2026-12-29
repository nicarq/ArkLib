import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / z) for z in ("l3", "terminal", "rank")
)
from math import comb

import frequency as fq
import scorewide as s
from earlier import abs_hat
from scorewide import (
    ONE,
    UNIT,
    B,
    F,
    Q,
    base,
    cache,
    exp2up,
    high,
    mm,
    square_cdf,
    target,
    up,
)

assert __debug__
QO = 10
PH = Q(1, 20)
PL = Q(18, 100)
PM = 1 - PH - PL
P = Q(QO, QO - 1)
J = P * B * Q(512, 510)
assert PM >= PL > 0 and PH > 0


@cache
def even():
    c = [1]
    for j in range(256):
        h = [(k // 2) ** 2 * (1 if j < 64 else 2) for k in range(-8, 8, 2)]
        y = [0] * (len(c) + max(h))
        for t in h:
            for i, a in enumerate(c):
                y[i + t] += a
        c = y
    assert sum(c) == 1 << 768
    v = [0] * 575
    for i, x in enumerate(c):
        v[up(4 * i, 50)] += x
    return [(i, x) for i, x in enumerate(v) if x]


@cache
def parity():
    full = range(-8, 8)
    even = range(-8, 8, 2)
    for h in range(193):
        assert (
            sum(
                max(0, x * x + 2 * y * y - h) - max(0, y * y + 2 * x * x - h)
                for x in full
                for y in even
            )
            >= 0
        )
    for h in range(65):
        assert sum(max(0, x * x - h) - max(0, (x + 1) ** 2 - h) for x in even) >= 0
    counts = [1]
    for j in range(256):
        weight = 1 if j < 64 else 2
        inc = [weight * x * x for x in (full if j < 160 else even)]
        y = [0] * (len(counts) + max(inc))
        for i, k in enumerate(counts):
            if k:
                for d in inc:
                    y[i + d] += k
        counts = y
    assert sum(counts) == 1 << 928
    v = [0] * 575
    for i, k in enumerate(counts):
        v[up(i, 50)] += k
    return [(i, x) for i, x in enumerate(v) if x]


@cache
def openbase(n, opening):
    d = base(n)[1]
    if not opening:
        return [exp2up(Q(y, UNIT) * J / PH) for y in d]
    assert n == 4 or n[0] == 4
    cdf = square_cdf(1)
    c = [cdf[min(j * 50, 14336)] - (cdf[j * 50 - 50] if j else 0) for j in range(288)]
    assert sum(c) == 1 << 512
    z = [exp2up(Q(y, UNIT) * 2 * QO * B) for y in d]
    return [
        exp2up(
            Q(high(sum(a * b for a, b in zip(c, z[i : i + 288])), ONE << 512), F)
            * J
            / (2 * QO * B * PH)
        )
        for i in range(len(d) - 287)
    ]


TIGHT = False


@cache
def highcurve(n, opening, N, K, mixed=False):
    z = openbase(n, opening)
    mm.setup(600, K)
    den, h = mm.carry(N, 11 if mixed else 10)
    from collections import Counter

    c = Counter()
    for x, w in h:
        c[up(min(x, 28672) if mixed else x, 50)] += w
    assert max(c) + 1460 <= len(z)
    if not TIGHT:
        return [
            exp2up(
                Q(high(sum(z[i + j] * w for j, w in c.items()), ONE * den), F) * PH / PM
            )
            for i in range(1460)
        ]
    assert z == sorted(z)
    k = min(c)
    assert k > 1
    mean = up(N * N + (1018 if mixed else 1110) * N + 7600000, 65536)
    d = (k - 1) * 50
    mass = list(c.items())

    def value(i):
        g = z[i + 1]
        s = z[i + k] - g
        opt = s * mean * den
        u = 1
        best = (k - 1) * g
        for j, w in mass:
            while u < j:
                best = max(best, (k - 1) * z[i + u + 1] - u * s)
                u += 1
            opt += w * 50 * best
        a = min(opt, d * sum(z[i + j] * w for j, w in mass))
        return exp2up(Q(high(a, d * ONE * den), F) * PH / PM)

    return [value(i) for i in range(1460)]


def knots(z):
    h = z[1]
    s = up(z[21] - z[1], 20)
    coeff = {-1: h, -2: s}
    X = h
    U = s
    P = 0
    last = 0
    for i in range(1445):
        if i % 20 == 10 and i + 30 < len(z):
            m = up(z[i + 30] - 2 * z[i + 10] + z[i - 10], 800) - last
            if m > 0:
                last += m
                coeff[i] = m
                X += m * i * i
                U -= 2 * m * i
                P += m
        d = z[i + 1] - X - U * i - P * i * i
        if d <= 0:
            continue
        if i < 350:
            coeff[-1] += d
            X += d
        else:
            j = max(0, i - 120 if i < 640 else i - 60 if i < 790 else i - 22)
            m = up(d, (i - j) ** 2)
            coeff[j] = coeff.get(j, 0) + m
            X += m * j * j
            U -= 2 * m * j
            P += m
    assert min(coeff.values()) >= 0
    x = coeff[-1]
    d = coeff[-2]
    c = 0
    out = []
    for i in range(1445):
        c += coeff.get(i, 0)
        assert x >= z[i + 1]
        out.append((x, d, c))
        x += d + c
        d += 2 * c
    return out


def two_points(mu, v):
    assert 0 < mu < 14336
    r = 14336 - mu
    V = v * 1000
    assert 0 < V < r * mu
    return r, [(mu * r - V, r * r), (14336 * r, V)], r * r + V


@cache
def middlecurve(n, opening, N, K, mu, v, bases=None, saving=0):
    mixed = isinstance(mu, tuple)
    a, b = mu if mixed else (mu, mu)
    va, vb = v if mixed else (v, v)
    r, l, da = two_points(a, va)
    s, h, db = two_points(b, vb)
    t = knots(highcurve(n, opening, N, K, mixed))
    atoms = [(x * s + y * r, z * w) for x, z in l for y, w in h]
    den = da * db
    step = r * s
    if bases is not None:
        from packlaw import stacked

        step, atoms, den = stacked(a, b, va, vb, *bases)
    delta = 50 * step

    def evaluate(a, j):
        i, u = divmod(a, delta)
        x, y, c = t[i + j]
        return x * delta**2 + y * u * delta + c * u * u

    if saving:
        assert bases is not None and mixed and step == 1
        anchor = min(x for x, _ in atoms) - 1
        assert 0 < saving <= anchor <= a + b

    def moment(j):
        total = sum(w * evaluate(x, j) for x, w in atoms)
        if saving:
            total -= den * (evaluate(anchor, j) - evaluate(anchor - saving, j))
        assert total > 0
        return exp2up(Q(high(total, ONE * delta**2 * den), F) * PM / PL)

    return [moment(j) for j in range(868)]


@cache
def rate(n, opening, N, K, mu, v, e, bases=None, saving=0):
    z = middlecurve(n, opening, N, K, mu, v, bases, saving)
    assert 0 <= e <= 292
    law, bits = (parity(), 928) if isinstance(mu, tuple) else (even(), 768)
    return (
        high(sum(y * z[i + e] for i, y in law), ONE << bits) * PL * Q(510, 512) / P / F
    )


def check(V=400, K=700, N=3500, mu=5984):
    a = [
        rate(n, op, N, K, mu, V, up(e, 50))
        for n, op, e in [
            (5, False, 4900),
            (4, False, 5124),
            (4, True, 224),
            (5, False, 224),
            (5, False, 0),
        ]
    ]
    print(
        V,
        K,
        N,
        mu,
        [round(float(x), 5) for x in a],
        float(target() - sum(x * y for x, y in zip(a, [80, 120, 40, 32, 240]))),
        flush=True,
    )


def evaluate(data, v, K, mu=5984):
    assert len(data) == 512
    score = Q(0)
    for j, (N, o) in enumerate(data):
        assert (
            N >= 0 and 0 <= o <= 14336 and (not o or (j < 240 and not 192 <= j < 232))
        )
        score += rate(
            4 if 80 <= j < 240 else 5,
            192 <= j < 232,
            N,
            K,
            mu,
            v,
            up(o + 224 * (80 <= j < 272), 50),
        )
    return target() - score


def certify():
    s.verify()
    f = [2 * (((i + 8) // 16 + 8) % 16 - 8) ** 2 - 43 for i in range(256)]
    a = [abs_hat(f, k) / 2 for k in range(256)]
    b = [abs_hat([x * x for x in f], k) / 4 for k in range(256)]
    assert sum(f) == 0 and a[128] == 0 and sum(a) <= 112 and sum(b) <= 8460
    assert b[0] == Q(1513, 4)
    assert b[1] + b[129] <= 125 and b[2] + b[130] <= 232 and b[3] + b[131] <= 125
    assert a[1] <= Q(13054, 1000) and a[2] <= Q(3328, 1000)
    for i in range(1, 8):
        assert a[i] + a[i + 128] <= Q(fq.amp[i], 1000)
        assert a[i + 128] <= Q(fq.alias[i], 1000)
    assert 10800 - Q(43, 2) * 224 == 5984
    assert 346000 - Q(1513, 4) * 416 == 188648
    from law import Q as order
    from law import rec

    loss = Q(4 * comb(10, 2), order**2)
    for i in range(-1, 10):
        for b in range(1 if i == -1 else 2):
            start, n = {
                (6, 0): (256, 64),
                (7, 0): (256, 64),
                (8, 0): (128, 32),
                (9, 1): (960, 64),
            }.get((i, b), (448, 64))
            live = [k for k in range(start, start + n) if i == -1 or (k >> i) & 1 == b]
            assert not start % n and len(live) in (32, 64)
            assert all(
                not 192 <= (3 * k + d) % 512 < 232 for k in live for d in range(3)
            )
            assert len({k % 512 for k in live}) == len(live)
            loss += (
                (order - 1)
                * Q(order - 1, order - 2) ** 10
                * rec((1,) * len(live), 1, 16)
                / (order if i != -1 else 1)
            )
    assert loss < Q(1, 2**184)
    assert 3 * 171 % 512 == 1
    for j in range(512):
        assert sum((j - a) % 512 >= 2 for a in range(512)) == 510
    print("verified lagged middle and donor face")


if __name__ == "__main__":
    certify()
    for v in [400, 450]:
        for N in [3500, 4000]:
            check(v, 700, N)

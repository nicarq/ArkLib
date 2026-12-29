from fractions import Fraction as Q
from functools import cache
from math import comb

import steppedmiddle as base
from certificate import CYL, MASS, P, up
from dual import A, dot, letters, multiply, raised, root, scale, spectral

assert __debug__


def rounded_root(x, y, n):
    s = max(0, min(x, y).bit_length() - 144)
    return root(up(x, 1 << s), y >> s, n)


@cache
def anchor_discount(m, q, u, v, n, k):
    f = spectral(q)
    x = base.step(m, u, n, k, False)
    y = base.step(m, v, n, k, False)
    mixed = [
        min(
            P,
            up(
                sum(a * b * y[(i * h) % 64] for i, (a, b) in enumerate(zip(f, x))), P**2
            ),
        )
        for h in range(33)
    ]
    d = base.tap_prices(m, u + v, q, n, k, False)
    return [
        min(
            P,
            rounded_root(
                z ** (u + v) * P ** ((u + v) * v), d[1] ** u * d[h] ** v, (u + v) * v
            ),
        )
        for h, z in enumerate(mixed)
    ]


@cache
def original(m, r, t, n, k):
    a = base.tap_prices(m, r, t, n, k, False)
    b = base.tap_prices(m, r, 2 * t, n, k, False)
    return [
        root(max(x, y) ** 32 * y ** (n - 32) * P ** (m * r), P**n, m * r)
        for x, y in zip(a, b, strict=True)
    ]


@cache
def joined(m, r, t, u):
    values = [P * sum(a for n, k, f, a in CYL[6:])] * 33
    for n, k, _, c in CYL[:6]:
        x = anchor_discount(m, t, u, r - u, n, k)
        y = anchor_discount(m, 2 * t, u, r - u, n, k)
        for h, z in enumerate(original(m, r, t, n, k)):
            w = max(x[h], y[h]) ** 32 * y[h] ** (2 * n - 160)
            gain = rounded_root(w * P**m, P ** (2 * n - 128), m)
            values[h] += c * up(z * gain, P)
    return [root(x**m * P**t, (P * MASS) ** m, t) for x in values]


@cache
def joined_prices(ms, r, t, u):
    out = [P] * 33
    for m in ms:
        out = [up(a * b, P) for a, b in zip(out, joined(m, r, t, u), strict=True)]
    return out


@cache
def sampled(j, t, miss, taps):
    assert taps in (8, 16, 32)
    a, b = base.majorant(4, 121, 29)
    v = [1 - Q(u, P) for _, u in base.COS32]
    row = [base.ceiling(P * (1 - a * z + b * z * z) ** ((128 // taps) * j)) for z in v]

    def prices(q):
        w = base.parity_spectrum(q)
        return [
            min(P, up(sum(x * row[(h * i) % 32] for i, x in enumerate(w)), P))
            for h in range(33)
        ]

    return [
        root(
            max(x, y) ** (taps // 4) * y ** (3 * taps // 4 - miss) * P ** (j * t),
            P ** (taps - miss),
            j * t,
        )
        for x, y in zip(prices(t), prices(2 * t), strict=True)
    ]


@cache
def prices(ms, r, t, miss, j, taps):
    x = base.prices(ms, r, t, r, None)
    y = sampled(j, t, miss, taps)
    return [up(a * b, P) for a, b in zip(x, y, strict=True)]


def endpoint_bound(r, p0, p1, ratios):
    out = 0
    for k in range(r + 1):
        dist = [1]
        for p in [p1] * k + [p0] * (r - k):
            dist = [
                a * p + b * (P - p) for a, b in zip([0] + dist, dist + [0], strict=True)
            ]
        out = max(out, sum(dist[i] * ratios[i] ** (r - i) * P**i for i in range(r + 1)))
    return min(Q(out, P ** (2 * r)), Q(1))


@cache
def discount(ms, r, t, deg, miss, taps):
    if t < 10 or r < 4:
        return Q(1)
    p0, p1 = P, 0
    ratios = [P] + [0] * r
    for j in range(1, min(r, taps) + 1):
        w = prices(ms, r, t, miss, j, taps)
        for d in range(1, deg - r + 2):
            f = letters(d)[1]
            total = dot(f, w)
            first = f[1] * w[1]
            assert total > first
            p0 = min(p0, first * P // total)
            p1 = max(p1, up(first * P, total))
            for u in range(1, r):
                b = joined_prices(ms, r, t, u)
                aa = [
                    up(x * y, P)
                    for x, y in zip(b, sampled(j, t, miss, taps), strict=True)
                ]
                cut = dot(f, aa) - f[1] * aa[1]
                ratios[u] = max(ratios[u], up(P * cut, total - first))
    return endpoint_bound(r, p0, p1, ratios)


@cache
def cell_series(ms, t, d, miss, taps):
    out = {}
    for r in range(t + 1):
        z = {}
        for j in range(min(r, taps) + 1):
            a = {(0, 0): P}
            for i in range(1, 2 * d + 1):
                x, y = letters(i)
                if x:
                    a[i, 0] = x * P
                if j:
                    a[i, 1] = up(dot(y, prices(ms, r, t, miss, j, taps)), P)
            b = raised(a, taps, 2 * d, j)
            z.update({(i, l): v for (i, l), v in b.items() if l == j})
        s = multiply(
            raised(z, 32 // taps, 2 * d, r),
            raised(scale(z, 2), 96 // taps, 2 * d, r),
            2 * d,
            r,
        )
        gain = discount(ms, r, t, 2 * d, miss, taps)
        for j in range(d + 1):
            x = sum(
                comb(j, l) * (A if r else -A) ** (j - l) * s.get((2 * l, r), 0)
                for l in range(j + 1)
            )
            if x:
                out[j, r] = base.ceiling(abs(x) * gain)
    return out


@cache
def pullback(m, t, taps):
    beta = [base.lazy(m // 2) * 2**16, Q(1, 2**220), Q(1, 2**98)]
    return sum(
        b * x ** (taps * t) for b, x in zip(beta, base.pull_weights(), strict=True)
    )


@cache
def projected(ms, n, c, t, d, taps):
    z = base.term(ms, n, c, t, d)
    stride = 128 // taps
    counts = {}
    for N, K, _, w in CYL[:4]:
        for j in range(stride):
            miss = sum(i >= N for i in range(j, 128, stride))
            counts[miss] = counts.get(miss, 0) + w
    result = base.REST * z * stride
    for miss, w in counts.items():
        if w * 10000 < MASS:
            result += w * z
            continue
        assert miss <= 3 * taps // 4
        a = cell_series(ms, t, d, miss, taps)
        b = multiply(
            raised(scale(a, 60), c, d, t), raised(scale(a, 25), n - c, d, t), d, t
        )
        result += w * b.get((d, t), 0)
    return up(result, MASS * stride)


def score(full, d, gap):
    total = 0
    for a, n, c in base.groups():
        late = 5 + (1 <= a <= 4)
        ms = (7 + (a < 4), late) if full else (late,)
        v = 0
        for t in range(2 * d + 1):
            z = base.term(ms, n, c, t, d)
            if t:
                for taps in (8, 16, 32):
                    if taps * t > 128:
                        continue
                    y = projected(ms, n, c, t, d, taps)
                    er = pullback(48 - n // 4 - gap, t, taps) * base.term(
                        (late,), n, c, t, d
                    )
                    z = min(z, y + base.ceiling(er))
            v += z
        total += root(1001 * v, 1000 * P * 4**d, d)
    return total


if __name__ == "__main__":
    base.verify_inputs()
    for full, d, gap, centibits in (
        (False, 2, 0, 307),
        (False, 2, 10, 255),
        (True, 6, 10, 1774),
    ):
        u = score(full, d, gap)
        p = Q(u, 10600 * (1728**2 - A)) ** d
        print(full, d, gap, u, centibits, flush=True)
        assert (p + Q(1, 2**150)) ** 100 < Q(1, 2**centibits)

from collections import Counter
from decimal import Decimal as D
from functools import cache
from math import ceil

from nmom import num
from nweighted import L, chw, dtrace, exp, ln, logd, make, spec, weight

KNOTS = (4, 9, 16, 25, 32, 36, 40, 44, 49, 52, 55, 56, 57, 58, 59, 60, 62, 64)
CLASSES = ((0, 5), (2, 5), (0, 4), (1, 4), (2, 4), (3, 4))
COUNT = (10, 16, 11, 22, 16, 5)
PROFILES = ((1, 1, 1), (4, "1.5", ".75"))
TABLE = (
    (
        (450, 638),
        (500, 723),
        (525, 784),
        (540, 953),
        (550, 1206),
        (575, 1959),
        (600, 2722),
    ),
    ((275, 638), (300, 706), (310, 742), (320, 889), (330, 1324), (350, 2345)),
)
LO = D(".6931471805599453")


@cache
def params(idx):
    a = tuple(map(D, PROFILES[idx]))
    prior, endpoint = make(a)
    return cache(prior), cache(endpoint)


@cache
def changes(idx, row):
    a = tuple(map(D, PROFILES[idx]))

    def w(i):
        j = (3 * i + 2) % 512
        return a[0 if j < 80 else 1 if j < 240 else 2]

    def hist(i, j):
        return Counter(w(p) for p in range(i, j))

    def W(i, j):
        return weight(hist(i, j))

    fixed = 10 * W(0, 512)
    binary = rare = 0
    chunks = []
    if row == 23:
        fixed += W(24256, 24576)
        chunks = [hist(23552, 23616)] + [
            hist(i, i + 128) for i in range(23616, 24256, 128)
        ]
    if row == 29:
        fixed += W(29696, 29888)
        chunks = [hist(29920, 30048), hist(30080, 30112)]
        rare = (
            W(29888, 29920)
            + W(30048, 30080)
            + W(30112, 30128)
            + W(30448, 30464)
            + W(30528, 30536)
        )
        binary = W(30128, 30448) + W(30464, 30528)
    extra = 2 * sum(chw(c, spec, max(a) * 5000 * 40, 170 * L, 40) for c in chunks)
    trace = 224 * sum(
        chw(dtrace(c), logd, max(a) * 100 * 60, 170 * L, 60) for c in chunks
    )
    return ceil(7168 * fixed + 1432804 * rare + 28672 * binary + extra), ceil(
        224 * (56 * fixed + 14336 * rare + 224 * binary) + trace
    )


@cache
def scales(idx, s, q, row, kappa):
    prior, endpoint = params(idx)
    a, b, t, v = prior((q + 3) // 2 * 2)
    c, u = endpoint(min(110, (q + 8) // 2 * 2))
    y, w = changes(idx, row)
    y *= kappa - 1
    w *= kappa - 1
    o = a + b + c + y
    T = t + u + w
    W = D(8 * (v + u)) / 7 + w
    z = D(ceil(s * D(".525") * L * 10**12)) / 10**24
    za = z * a
    zo = z * o
    if zo >= 1:
        return None
    h = D(1) / (1 - za)
    r = D(1) / (1 - zo)
    delta = z * (o - a) * r * h
    f = ln(h) / a
    g = ln((1 - za) / (1 - zo)) / (o - a)
    det = exp((f * (T - W) + g * W) / 2)
    assert T >= W and g >= f
    return det, h, r, delta, W / (o - a)


from nscale import extend


@cache
def local(q, b, group, row, kappa):
    return extend(4 * (q + 1), b, CLASSES[group], group, row, kappa)


def factor(n, q, b, group, sc, row, kappa):
    det, h, r, d, w = sc
    if n == 0:
        return det
    t, s, l, x = local(q, b, group, row, kappa)
    ss = ceil(h * s + d * min(t + s, w * x))
    ll = ceil(h * l)
    return det * min(1, num(ceil(h * t), ss, ll, max(ll + 1, ceil(r * x)), n))


def envelope(m):
    q = 2**32 - 99

    def value(z, d):
        return max(m[b] * (z + d - a) / z for a, b in zip((0,) + KNOTS, KNOTS))

    return min(
        max(
            value(z, 16),
            sum(value(z, d * d) for d in range(-8, 8)) * 2**32 / (16 * q)
            + D(12) * value(z, 64) / q**4,
        )
        for z in range(2, 55)
    )


@cache
def raw(idx, s, n, group, row, kappa):
    prev = dict.fromkeys(KNOTS, D(0))
    val = prev.copy()
    end = D(0)
    last = 2**168
    for q in range(1, 161):
        sc = scales(idx, s, q, row, kappa)
        if sc is None or sc[0] > D(2) ** ((3 * q) // 4 + 20):
            break
        p = 2 ** (168 - q - 1) + 2 ** (168 - (q + 3) // 2 * 2) + 2 ** (168 - q - 4)
        for b in KNOTS:
            prev[b] = max(prev[b], factor(n, q, b, group, sc, row, kappa))
            val[b] += prev[b] * (last - p)
        last = p
        if q > 1 and (q + 7) // 2 * 2 < 110:
            end += max(prev.values()) / 2 ** ((q + 7) // 2 * 2)
    if last == 2**168:
        return D(0), D("1.10")
    for b in KNOTS:
        val[b] += prev[b] * last
    return D("1.10") * (envelope(val) / 2**168 + end), D("1.10") * (
        D(last) / 2**168 + (1 / D(2 ** ((q + 7) // 2 * 2)) if q < 104 else 0)
    )


def pow2(x):
    return exp(x * (L if x >= 0 else LO))


def price(idx, s, n, group, row, b, kappa):
    val, m = raw(idx, s, n, group, row, kappa)
    d = D(max(0, b - 2))
    overflow = min(
        exp((D(s) * u * L / 100 + (t - s) * (ln(m) - d * LO)) / t)
        for t, u in TABLE[idx]
        if t > s
    )
    return val * pow2(-(d * (kappa - 1)) / kappa) + overflow


def bits(x):
    y = ln(x)
    return ceil(100 * y / (LO if y >= 0 else L)) / 100


if __name__ == "__main__":
    for idx, s in [(1, 100), (1, 150), (1, 200), (0, 200), (0, 300)]:
        for n in (7800, 10000, 12000, 15000):
            vals = [price(idx, s, n, i, 0, 0, 1) for i in range(6)]
            print(
                idx,
                s,
                n,
                bits(max(vals)),
                bits(sum(x * k for x, k in zip(vals, COUNT))),
                flush=True,
            )

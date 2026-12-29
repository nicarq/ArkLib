from nblocks import params
from nquart import caps
from nswap import (
    KNOTS,
    D,
    cache,
    ceil,
    choices,
    envelope,
    exp,
    groups,
    layout,
    num,
    probs,
)
from ntilt import LO, L, bits, ln

TABLE = (
    (
        (200, 177),
        (300, 267),
        (400, 365),
        (500, 474),
        (550, 535),
        (575, 568),
        (600, 603),
        (630, 656),
        (650, 819),
        (675, 1381),
        (700, 2010),
        (725, 2641),
        (750, 3272),
        (775, 3903),
        (800, 4534),
    ),
    (
        (100, 138),
        (150, 204),
        (200, 275),
        (250, 351),
        (300, 434),
        (325, 480),
        (340, 509),
        (350, 529),
        (360, 549),
        (370, 571),
        (380, 594),
        (390, 619),
        (400, 668),
        (410, 852),
        (420, 1210),
        (430, 1608),
        (440, 2010),
        (450, 2412),
        (460, 2815),
        (470, 3217),
        (480, 3620),
        (500, 4426),
    ),
)


@cache
def sc(idx, s, q, J, j):
    prior, endpoint = params(idx)
    a, b, t, v = prior(((q + 9) // 2) * 2)
    c, u = endpoint(J)
    d = choices(1)[j][0]
    c, u = ceil(d * c), ceil(d * u)
    o = a + b + c
    T = t + u
    W = v + u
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
    return det, h, r, delta, D(W) / (o - a)


@cache
def series(idx, s, J, j):
    hist = {}
    for q in range(-4, 155):
        z = sc(idx, s, q, J, j)
        if z is None or z[0] > D(2) ** (max(q, 0) // 2 + 15):
            break
        hist[q] = z
    return hist, max(hist, default=-5)


@cache
def coefficient(idx, s, J, j, k, b, n):
    hist, Q = series(idx, s, J, j)
    factor = choices(sum(k[-2:]) - 2)[j][1]

    @cache
    def point(i, q):
        det, h, r, d, w = hist[q]
        a = caps(k, b, n, j, i)
        if a is None:
            return D(0)
        t, u, l, x = a
        tt = ceil(h * t)
        ll = ceil(h * l)
        ss = ceil(h * u + d * min(t + u, w * x, w * l + u))
        return factor * det * min(D(1), num(tt, ss, ll, max(ll + 1, ceil(r * x)), n))

    cap = D(0)

    def check(lo, hi):
        nonlocal cap
        q = max(-4, (hi + 3) // 4)
        v = point(hi, q) * probs(lo) / 2**256
        if v <= cap:
            return
        if hi <= lo + 1:
            cap = v
            return
        m = (lo + hi) // 2
        check(lo, m)
        check(m, hi)

    if Q >= -4:
        check(-21, 4 * Q)
    point.cache_clear()
    return cap


def price(idx, s, n, k, j):
    total = D(0)
    last = 0
    for J in [6, 10, 16, 24, 36, 56, 82, 110]:
        _, Q = series(idx, s, J, j)
        extra = min(
            exp((D(s) * u * L / 100 - (t - s) * (Q + last - 2) * LO) / t)
            for t, u in TABLE[idx]
            if t > s
        )
        p = (
            coefficient(idx, s, J, j, k, 64, n)
            if last
            else envelope({b: coefficient(idx, s, J, j, k, b, n) for b in KNOTS})
        )
        total += D("1.50") * p / 2**last + extra
        last = J
    return total


def best(idx, s, n, k):
    return min(price(idx, s, n, k, j) for j in (1, 2, 3))


if __name__ == "__main__":
    for idx, s in [(1, 100), (0, 200), (1, 150)]:
        for n in (15000, 20000, 12000, 16000):
            v = {k: best(idx, s, n, k) for k in groups}
            print(
                idx,
                s,
                n,
                bits(max(v.values())),
                bits(sum(v[k] * groups[k] for k in groups)),
                bits(sum(v[layout((171 * (j - 2)) % 512)] for j in range(80))),
                flush=True,
            )
            caps.cache_clear()

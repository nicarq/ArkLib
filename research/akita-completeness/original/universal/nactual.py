import json
import sys
from collections import Counter
from math import ceil

from ncall import num as callnum
from ncjoint import w as weight
from ncurve import clean, phased
from nfixed import affected, energy, energyT, mid
from nfixed import energy as eng
from nfixedcp import B, D, allprice, cache, choices, num, probs
from nquart import LN, A, aff, cl, cuts, exp, gg, grid, limit, log, ph
from nswap import layout

knots = (11500, *range(12000, 26000, 1000))
assert __debug__


def geo(k, R, side):
    m, f, n, cons, r, h = layout(k)
    count = 0
    a = R - 1
    mu = 10
    binary = det = scaled = partial = 0
    if 23 in side:
        f += a
        if k < 64:
            f += a
        elif k < 192:
            f += R
            n -= 1
        else:
            mu += 1
    if 29 in side:
        if k < 192:
            mu += 1
        elif k < 224:
            partial = -R
        elif k < 432:
            scaled = R
            n -= 1

        else:
            binary += 1
        if k < 240 or 256 <= k < 320:
            binary += 1
        if 240 <= k < 256 or 320 <= k < 328:
            assert h == 1
            h = 0
            partial = R
    if cons and not partial:
        partial = -1
    assert n >= h + r - 4 >= 0 and count >= 0
    return ((m, f, n, r, h, scaled, partial), count, a * mu, a * binary, a * det)


@cache
def elines(f, r, partial):
    out = []
    for j, (v, w) in enumerate(energyT()):
        s = D(50 + 25 * (j // 5)) / 10**6
        extra = energy(s, f) - energy(s, 18) + D("1e-14")
        if r:
            extra += eng(s, r)
        if partial:
            extra += eng(s, abs(partial)) + s * 3840 * abs(partial)
        out.append((v + extra / s, w))
    return out


@cache
def en(f, r, partial, n):
    c = cuts((8, 5))[0]
    p = D(max(0, (n - 13000) // 330)) * LN
    v, w = min(elines(f, r, partial), key=lambda z: z[0] + z[1] * (p + c))
    return v + w * c, w


@cache
def rem(c, r, q):
    return min(
        gg(t, 60, 1, q) + D(465**2 * r) / (c - t * r) for t in range(5000, c // r, 3000)
    )


@cache
def part(c, a, g, m, q, k, charge):
    mode, _f, n, _, _, s, p = k
    V = 4248 if g == 2 else 6904
    ab = mode & 3
    b = c - a
    if q == 0:
        y = phased(c, a, bool(mode & 4), V)
        u = clean(b, g, m, mode, n, False)
        v = (
            0
            if ab == 0
            else grid(a, m, 1)
            if ab == 1
            else mid(a, m, 8, "1.51")
            if ab == 2
            else affected(a, m)
        )
        if s:
            u += grid(b, m + 1, s)
    else:
        y = ph(c, a, bool(mode & 4), V, q)
        u = cl(b, g, m, q, mode, n, False, charge)
        v = aff(a, m, q, ab)
        if s:
            u += gg(b, m + 2, s, q)
    if g == 4:
        u -= D(22) * D(".6931471805599453")
    if p:
        u += rem(b, abs(p), 25 if not q else q)
    return y + (u * b + v * a) / c


@cache
def fn(c, m, q, k, charge):
    mode, f, _n, _, _, s, p = k
    ab = mode & 3
    tab = (
        range(
            6000 if ab == 1 else 45000, c - max(55000, 5000 * abs(p), 4760 * s), 12000
        )
        if ab
        else [0]
    )
    w = gg(c, m, f, q) if q else grid(c, m, f)
    t = D(0)
    for g, V in ((2, 4248), (4, 6904)):
        z = min(
            [
                part(c, a, g, m, q, k, charge)
                for a in tab
                if (c - a) * (c - 102296) > V * c
            ],
            default=None,
        )
        if z is None:
            return None
        t += exp(z + w + D(11 * m * m) / c)
    return t


@cache
def line(k, b, j):
    _, f, _, r, h, _s, p = k
    d, _ = choices(r + h - 2)[j]
    db = 4 * 112 * 224 * r * b
    charge = 10 if r == 5 else 0
    z = min(112 * 224 * r * b, r * A, limit(charge) - h * A)
    z2 = min(112 * 224 * r * b, r * A)
    _c0, c1, c2 = cuts((8, 5))
    X = []
    L = []
    lo = max(115000, 4760 * f, 5000 * abs(p))
    for c in range((lo // 13000 + 1) * 13000, 325000, 13000):
        if fn(c, 57, 0, k, 0) is None:
            continue
        y = fn(c, 57, 0, k, 0) + 63 * fn(c, 17, 0, k, 0)
        L.append((2 * c * (c1 + log(y)), 2 * c))
    for c in range((lo // 15000 + 1) * 15000, 330000, 15000):
        if fn(c, 57, 25, k, charge) is None:
            continue
        c2a = c * 35 // 24
        x = ceil(d * (z + h * A))
        x2 = ceil(d * (z2 + h * A) * 24 * (10 if charge else 9) / (35 * 9))
        y = fn(c, 57, 25, k, charge) + fn(c, 21, 25, k, charge) * (
            D(db) / z + 63 * exp(-D(int(d * z)) * 4 / (7 * c))
        )
        y2 = fn(c2a, 57, 1, k, charge) * (
            D(db) / (4 * z2) + 16 * exp(-D(int(d * z2)) * 24 * 4 / (35 * 7 * c))
        )
        X.append(
            (
                D(7 * c)
                / 4
                * (
                    c2
                    + log(y * exp(D(4 * x) / (7 * c)) + y2 * exp(D(4 * x2) / (7 * c)))
                ),
                D(7 * c) / 4,
            )
        )
    return L, X


@cache
def par(key, b, n, j):
    u, f, _, r, h, s, p = key
    d, _ = choices(r + h - 2)[j]
    L, X = line(key, b, j)
    v, w = en(f, s, p, n)
    a = D(max(0, (n - 13000) // 330)) * LN
    ii = lambda z: z[0] + z[1] * a
    p, c = min(L, key=ii)
    y, u = min(X, key=ii)
    return v, w, p, c, y, u, ceil(d * (224**2 * r * b + 3211264 * h))


@cache
def onecap(key, b, n, j, i):
    v, w, p, c, y, u, sec = par(key, b, n, j)
    q = D(i) * (LN if i >= 0 else D(".6931471805599453")) / 4
    t, l, x = ceil(v + w * q + D("1e-12")), ceil(p + c * q), ceil(y + u * q)
    if min(t, l, x) <= 0:
        return None
    return 224 * t + 110000, sec, l + 58000, max(l + 1, x) + 58000


def single(n, k, j, stop=False):
    T = callnum if stop else num
    C = 1008000000 if stop else 1
    key, a, mu, binary, det = k
    factor = choices(sum(key[3:5]) - 2)[j][1]
    dt = 3211264 * a + 12544 * mu + 50176 * binary
    dl = 1432804 * a + 7168 * mu + 28672 * binary

    def one(b):
        @cache
        def point(i):
            t = onecap(key, b, n, j, i)
            if t is None:
                return D(0)
            t, s, l, x = t
            return min(
                D(C),
                factor
                * T(t + dt, s + 3211264 * det, l + dl, x + dl + 1432804 * det, n),
            )

        best = D(C) / 2**162

        def check(lo, hi):
            nonlocal best
            z = point(hi) * probs(lo) / 2**256
            if z <= best:
                return
            if hi <= lo + 1:
                best = z
                return
            mid = (lo + hi) // 2
            check(lo, mid)
            check(mid, hi)

        check(-21, 648)
        return D("1.04") * best

    return [one(b) for b in B]


def calc(R, side, out):
    geo0 = [geo(k, R, side) for k in range(512)]
    groups = Counter(geo0)
    print(R, side, len(groups), flush=True)
    counts = [sum(weight(t) for t, g in enumerate(geo0) if g == k) for k in groups]
    rows, tail = {}, {}
    for n in knots:
        tail[n] = [[ceil(D(2**192) * x) for x in single(n, k, 2)] for k in groups]
        u = allprice([[D(x) / 2**192 for x in row] for row in tail[n]], groups)
        print(n, u, flush=True)
        rows[n] = [[ceil(D(2**160) * x) for x in single(n, k, 2, True)] for k in groups]
        onecap.cache_clear()
    with open(out, "w") as f:
        json.dump([geo0, list(groups.values()), counts, tail, rows], f)


if __name__ == "__main__":
    R = int(sys.argv[1])
    side = [int(x) for x in sys.argv[2].split(",")]
    calc(R, side, sys.argv[3])

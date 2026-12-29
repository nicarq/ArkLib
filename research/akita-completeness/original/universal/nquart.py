from nswap import (
    KNOTS,
    LN,
    A,
    D,
    cache,
    ceil,
    choices,
    cuts,
    energyT,
    envelope,
    exp,
    grid,
    limit,
    log,
    mid,
    num,
    plus,
    probs,
)
from ntiny import geometry, groups


@cache
def gg(c, m, r, q):
    return grid(c, m, r) + 3 * log(D(q * c) / (q * c - 4760 * r))


@cache
def aff(a, m, q, ab):
    if not ab:
        return 0
    if ab == 1:
        return gg(a, m, 1, q)
    z = min(
        log(D(a) / (a - v))
        + 3 * log(D(q * a) / (q * a - v))
        + D(m * m) / (a - v)
        + (114 * D("1.51")) ** 2 / (v - 38080)
        for v in range(39000, a, 3000)
    )
    if q == 25 and a >= 49000:
        z = min(z, mid(25 * a // 28, 57, 8, "1.51"))
    return z + (gg(a, m, 8, q) + D(".01") if ab == 3 else 0)


@cache
def cl(c, g, m, q, mode, n, cons, charge):
    v = 16605 if g == 2 else 48299
    u = D(".876") if g == 2 else D("1.026")
    m2 = m + 2
    return (
        (8 - bool(mode & 1)) * gg(c, m, 1, q)
        + (n - bool(charge)) * gg(c, m2, 1, q)
        + (gg(c, m2, charge, q) if charge else 0)
        + (gg(26000, 60, 1, q) + D(465**2) / (c - 26000) if cons else 0)
        + (8 - bool(mode & 2))
        * (
            log(D(c) / (c - v))
            + 3 * log(D(q * c) / (q * c - v))
            + (m + 114 * u) ** 2 / (c - v)
        )
        + D(".004")
    )


@cache
def ph(c, a, C, V, q):
    b = c - a
    return min(
        D(b)
        / c
        * (
            (
                log(D(t) / (t - V))
                + 15 * log(D(t) / (t - 1592))
                + 48 * log(D(q * t) / (q * t - 1592))
            )
            / 2
            + D(15410 if C else 2291) / (b - t)
        )
        + log(D((t - V) * c) / ((t - V) * c - 102296 * b)) / 2
        for t in range(V + 102296 * b // c + 1, b, 1600)
    )


@cache
def both(c, g, m, q, key, charge):
    mode, f, n, cons = key
    ab = mode & 3
    V = 4248 if g == 2 else 6904
    return (
        gg(c, m, f, q)
        + D(11 * m * m) / c
        + min(
            ph(c, a, bool(mode & 4), V, q)
            + (
                (
                    -D(0 if g == 2 else 22) * D(".6931471805599453")
                    + cl(c - a, g, m, q, mode, n, cons, charge)
                )
                * (c - a)
                + a * aff(a, m, q, ab)
            )
            / c
            for a in (range(6000 if ab == 1 else 45000, c - 55000, 5000) if ab else [0])
            if (c - a) * (c - 102296) > V * c
        )
    )


@cache
def bothplus(c, m, q, key, charge):
    return sum(exp(both(c, g, m, q, key, charge)) for g in (2, 4))


@cache
def lines(k, b, d, charge):
    r, h = k[-2:]
    db = 4 * 112 * 224 * r * b
    z = min(112 * 224 * r * b, r * A, limit(charge) - h * A)
    z2 = min(112 * 224 * r * b, r * A)
    for_c = []
    for c in range(115500 if (k[0] & 3) < 2 else 126000, 285000, 10500):
        c2 = c * 35 // 24
        p = bothplus(c, 57, 25, k[:4], charge)
        w = bothplus(c, 21, 25, k[:4], charge)
        a = bothplus(c2, 57, 1, k[:4], charge)
        x = ceil(d * (z + h * A))
        x2 = ceil(d * (z2 + h * A) * 24 * (10 if charge else 9) / (35 * 9))
        y = p + w * (D(db) / z + 63 * exp(-D(int(d * z)) * 4 / (7 * c)))
        y2 = a * (D(db) / (4 * z2) + 16 * exp(-D(int(d * z2)) * 24 * 4 / (35 * 7 * c)))
        for_c.append(
            (
                c,
                D(7 * c)
                / 4
                * log(y * exp(D(4 * x) / (7 * c)) + y2 * exp(D(4 * x2) / (7 * c))),
            )
        )
    return for_c


@cache
def line(k, b, n, j, op=(8, 5)):
    r, h = k[-2:]
    m = r + h - 2
    d, _ = choices(m)[j]
    c0, c1, c2 = cuts(op)
    q = D(max(0, (n - 13000) // 330)) * LN
    v, w = min(energyT(), key=lambda row: row[0] + row[1] * (q + c0))
    u, l = min(
        ((c, 2 * c * (c1 + log(y + 63 * z))) for c, y, z in plus(k[:4], 0)),
        key=lambda row: row[1] + row[0] * 2 * q,
    )
    a, x = min(
        (
            (c, D(7 * c) / 4 * c2 + y)
            for charge in ([0] if r == 4 else [10])
            for c, y in lines(k, b, d, charge)
        ),
        key=lambda row: row[1] + row[0] * D(7) / 4 * q,
    )
    return v + w * c0, w, l, 2 * u, x, D(7 * a) / 4


@cache
def caps(k, b, n, j, i):
    cons, r, h = k[-3:]
    d, _coef = choices(r + h - 2)[j]
    v, w, p, c, y, u = line(k, b, n, j)
    q = D(i) * (LN if i >= 0 else D(".6931471805599453")) / 4
    t, l, x = ceil(v + w * q + D("1e-12")), ceil(p + c * q), ceil(y + u * q)
    if min(t, l, x) <= 0:
        return None
    return (
        224 * t + 110000 + 224 * 3840 * cons,
        ceil(d * (224**2 * r * b + 3211264 * h)),
        l + 58000,
        max(l + 1, x) + 58000,
    )


@cache
def mass(n, k, b, j):
    coef = choices(sum(k[-2:]) - 2)[j][1]

    @cache
    def point(i):
        val = caps(k, b, n, j, i)
        return D(0) if val is None else min(D(1), coef * num(*val, n))

    cap = D(1) / 2**162

    def check(lo, hi):
        nonlocal cap
        z = point(hi) * probs(lo) / 2**256
        if z <= cap:
            return
        if hi <= lo + 1:
            cap = z
            return
        q = (lo + hi) // 2
        check(lo, q)
        check(q, hi)

    check(-21, 648)
    point.cache_clear()
    return D("1.04") * cap


def whole(n, k):
    return (
        D("1.10")
        * envelope({b: min(mass(n, k, b, j) for j in range(1, 5)) for b in KNOTS})
        + D(1) / 2**168
    )


def run():
    print(groups, flush=True)
    for n in (
        8000,
        9000,
        10000,
        11000,
        12000,
        13000,
        14000,
        15000,
        16000,
        18000,
        20000,
        22000,
        24000,
    ):
        res = {
            k: whole(n, k) + (D(1) / 2**126 if n < 20000 else D(1) / 2**168)
            for k in groups
        }

        def bits(p):
            return int(-100 * log(p) / LN) - 1

        print(
            n,
            *map(bits, res.values()),
            "max",
            bits(sum(v * groups[k] for k, v in res.items())),
            "80",
            bits(sum(res[geometry((171 * (j - 2)) % 512)] for j in range(80))),
            flush=True,
        )
        caps.cache_clear()


if __name__ == "__main__":
    run()

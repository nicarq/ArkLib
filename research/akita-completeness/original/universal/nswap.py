from ncurve import (
    KNOTS,
    LN,
    D,
    affected,
    cache,
    ceil,
    choices,
    clean,
    cuts,
    energyT,
    envelope,
    exp,
    grid,
    groups,
    layout,
    log,
    mid,
    phased,
    probs,
)
from nfixed import root
from npairmom import num

A = 1432804


@cache
def boost(c, g, m, key, charge):
    if charge == 0:
        from ncurve import both

        return both(c, g, m, key)
    mode, f, n, cons = key
    V = 4248 if g == 2 else 6904
    ab = mode & 3
    return (
        grid(c, m, f)
        + D(11 * m * m) / c
        + min(
            phased(c, a, bool(mode & 4), V)
            + (
                (
                    -D(0 if g == 2 else 22) * D(".6931471805599453")
                    + clean(c - a, g, m, mode, n - 1, cons)
                    + grid(c - a, m + 1, charge)
                )
                * (c - a)
                + (
                    a * grid(a, m, 1)
                    if ab == 1
                    else a * mid(a, m, 8, "1.51")
                    if ab == 2
                    else a * affected(a, m)
                    if ab == 3
                    else 0
                )
            )
            / c
            for a in (range(6000 if ab == 1 else 45000, c - 55000, 5000) if ab else [0])
            if (c - a) * (c - 102296) > V * c
        )
    )


@cache
def plus(key, charge):
    return [
        (
            c,
            exp(boost(c, 2, 57, key, charge)) + exp(boost(c, 4, 57, key, charge)),
            exp(boost(c, 2, 17, key, charge)) + exp(boost(c, 4, 17, key, charge)),
        )
        for c in range([115000, 115000, 120000, 120000][key[0] & 3], 290000, 5000)
    ]


@cache
def limit(charge):
    if not charge:
        return 5 * A
    z = D(charge) / (charge - 1)
    return ceil(A * (4 + z + root(16 + z * z)) / 2)


@cache
def lines(k, b, d, charge):
    r, h = k[-2:]
    a = min(112 * 224 * r * b, limit(charge) - h * A, r * A)
    return [
        (
            c,
            2
            * c
            * log(
                v
                + (D(4 * 112 * 224 * r * b) / a + 63 * exp(-D(int(d * a)) / (2 * c)))
                * z
            )
            + ceil(d * (a + h * A)),
        )
        for c, v, z in plus(k[:4], charge)
    ]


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
            (c, 2 * c * c2 + y)
            for charge in ([0] if r == 4 else [7, 10])
            for c, y in lines(k, b, d, charge)
        ),
        key=lambda row: row[1] + row[0] * 2 * q,
    )
    return v + w * c0, w, l, 2 * u, x, 2 * a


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
        * envelope({b: min(mass(n, k, b, j) for j in range(1, 4)) for b in KNOTS})
        + D(1) / 2**168
    )


def run():
    print(groups, flush=True)
    for n in (15000, 20000, 12000, 16000, 10000, 24000, 11000, 13000):
        res = {k: whole(n, k) for k in groups}

        def bits(p):
            return int(-100 * log(p) / LN) - 1

        print(
            n,
            *map(bits, res.values()),
            "max",
            bits(sum(v * groups[k] for k, v in res.items())),
            "80",
            bits(sum(res[layout((171 * (j - 2)) % 512)] for j in range(80))),
            flush=True,
        )
        caps.cache_clear()


if __name__ == "__main__":
    run()

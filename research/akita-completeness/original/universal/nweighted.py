from collections import Counter
from decimal import ROUND_CEILING, getcontext
from decimal import Decimal as D
from functools import cache
from math import ceil

getcontext().prec = 32
getcontext().rounding = ROUND_CEILING
assert __debug__


def ln(x):
    return D(x).ln().next_plus()


def root(x):
    return D(x).sqrt().next_plus()


def exp(x):
    return D(x).exp().next_plus()


L = ln(2)


def upbits(x):
    return x / D(".6931471805599453")


@cache
def logd(t):
    return ln(sum(exp(t * d * d) for d in range(-8, 8)) / 16)


@cache
def spec(t):
    r = 1 - 4760 * t - D("1e-24")
    return ln(1 / r) + 3584 * t / r


def chw(c, f, step, p, scale=1):
    return min(
        (p + sum(n * f(s * u) for u, n in c.items())) / s
        for s in [D(i) / step for i in range(1, scale + 1)]
    )


def weight(c):
    return sum(n * u for u, n in c.items())


def dtrace(c):
    return Counter(
        {i: 32 * c[i] + 96 * c[i / 2] for i in (set(c) | {2 * j for j in c})}
    )


def make(a):
    def w(i):
        j = (3 * i + 2) % 512
        return a[0 if j < 80 else 1 if j < 240 else 2]

    def hist(l, h):
        return Counter(w(i) for i in range(l, h))

    def W(l, h):
        return weight(hist(l, h))

    raw = Counter()
    for i in range(15808, 29888, 128):
        included = [j for j in range(i, i + 128) if j // 1024 not in range(24, 29)]
        if included:
            raw[tuple(sorted(Counter(w(j) for j in included).items()))] += 1
    oc = hist(14336 + 64, 14336 + 45 * 32)
    ymax = max(a)
    p = 170 * L
    fixed = [oc, hist(29920, 30048), hist(30080, 30112)]
    fs = sum(chw(c, spec, ymax * 5000 * 40, p, 40) for c in fixed)
    tracec = raw.copy()
    for c in fixed:
        tracec[tuple(sorted(c.items()))] += 1
    fe = sum(
        n * chw(dtrace(Counter(dict(c))), logd, ymax * 100 * 60, p, 60)
        for c, n in tracec.items()
    )
    means = W(24 * 1024, 29 * 1024) + W(0, 512)
    rare = (
        W(14336, 14400)
        + W(15776, 15808)
        + W(29888, 29920)
        + W(30048, 30080)
        + W(30112, 30128)
        + W(30448, 30464)
        + W(30528, 30536)
    )
    binary = W(30128, 30448) + W(30464, 30528)
    fo = 7168 * means + 1432804 * rare + 28672 * binary
    ft = 224 * (fe + 56 * means + 14336 * rare + 224 * binary)

    def zcounts(d, skip=False):
        return Counter(
            w(48 * c + 16 * d + i)
            for c in range(256)
            if (129 <= c <= 140) == skip
            for i in range(16)
        )

    bad = sum(weight(zcounts(d, True)) for d in (0, 1))

    wc = Counter(max(w(48 * c + 32 + i) for i in range(16)) for c in range(256))
    X = D(66 * 28 * 106260) * weight(wc) + 1750 * 10**6 * ymax
    T = D(110 * 3584 * 16 * 128) * weight(wc)
    Hnum = 224 * weight(zcounts(2) + zcounts(2, True))
    geom = Counter(
        max(w(48 * c + i), w(48 * c + i + 16))
        for c in range(256)
        if not 129 <= c <= 140
        for i in range(16)
    )
    base = 1432804 * bad
    et = (
        weight(geom) * 224 * D("50.191")
        + root(115 * 31 * 416 * 128**2 * sum(u * u * n for u, n in geom.items()) / 2)
        + 14336 * bad
    )
    km = beta = None

    def mids(t):
        r = 1 - (4760 * km + 57**2) * 48 * t - D("1e-24")
        x = (D(114) * beta) ** 2 * 48 * t / r
        return (
            ln(1 / r)
            + ln(1 + root(x) * exp(x) * (D("1.773") + min(D("1.773"), 2 * root(x))))
        ) / 48

    def prior(i):
        nonlocal km, beta
        km, beta = next(
            (k, D(b))
            for x, k, b in [
                (20, 2, "1.081"),
                (45, 2, "1.291"),
                (100, 4, "1.212"),
                (180, 8, "1.325"),
            ]
            if i + 12 <= x
        )
        p = (i + 3) * L
        h = D(int(min(D(".99"), 1 - D("1.5") / (p + 3)) * 10**6)) / 10**6
        y = ((T * ln(1 / (1 - h))) / 2 + p * X) * D(".525") / h
        high = min(
            (
                y
                + Hnum
                * max(0, max(b * t * t - (256 * t - 136) ** 2 for t in range(1, 9)))
            )
            / b
            for b in range(36000, 65000, 250)
        )
        fextra = 2 * sum(
            n * chw(dict(c), spec, ymax * 5000 * 40, p + 13 * L, 40)
            for c, n in raw.items()
        )
        lo = 2 * (
            chw(
                zcounts(0),
                lambda t: spec(t * 48) / 48,
                48 * 4760 * ymax * 80,
                p + 6 * L + D(".001"),
                79,
            )
            + chw(
                zcounts(1),
                mids,
                48 * (4760 * km + 57**2) * ymax * 80,
                p + 6 * L + D(".001"),
                79,
            )
        )
        return (
            ceil(fextra + lo + 2 * fs),
            ceil(fo + base + 112 * high),
            ceil(ft + 224 * (et + high)),
            ceil(224 * (means * 56 + rare * 14336 + binary * 224 + bad * 14336 + high)),
        )

    groups = Counter(
        tuple(sorted(hist(i, i + 32).items())) for i in range(12288, 14336, 32)
    )
    we = W(12288, 14336)

    @cache
    def eg(s):
        return sum(
            n
            * weight(dict(c))
            / we
            * sum(k * logd(z * s * we / weight(dict(c))) for z, k in c)
            for c, n in groups.items()
        )

    def early(j):
        e = (
            min(
                D(64 * we),
                min(
                    (j * L + D(".01") + eg(D(r) / 100000)) / D(r) * 100000
                    for r in range(1, 401, 2)
                ),
            )
            if j < 110
            else 64 * we
        )
        return ceil(min(D(1432804 * we), 112 * 224 * e)), ceil(224**2 * e)

    return prior, early


def certificate(profile, slopes):
    p, e = make(tuple(map(D, profile)))
    levels = list(range(2, 163, 2))
    A = [p(i) for i in levels]
    B = [e(i) for i in levels[:55]]
    total = {s: 0 for s in slopes}
    for i, (a, b, t, v) in zip(levels, A):
        for j, (c, u) in zip(levels, B):
            r = i + j - 4
            if r >= 162:
                continue
            o = a + b + c

            def ratio(s, o=o):
                return D(ceil(s * o * D("5.25e-13") * L * 10**15)) / 10**15

            hmax = ratio(slopes[-1])
            y = min(hmax, D(".993"))

            def chord(h, o=o, t=t, u=u, a=a, v=v):
                assert 0 < h < 1 and o < 10**14
                return (
                    upbits(
                        D(t + u) * ln(o / (o - h * a)) / a
                        + D(8 * (v + u))
                        * ln((o - h * a) / ((1 - h) * o))
                        / (7 * (o - a))
                    )
                    / 2
                )

            def value(h, hmax=hmax, r=r, chord=chord):
                return hmax / h * (162 - r + chord(h))

            y = min(
                {
                    y,
                    *[
                        D(z) / 1000
                        for z in (
                            850,
                            900,
                            930,
                            950,
                            960,
                            970,
                            975,
                            980,
                            983,
                            986,
                            989,
                            992,
                            995,
                        )
                        if z / 1000 < y
                    ],
                },
                key=value,
            )
            charge = chord(y)
            for s in slopes:
                h = ratio(s)
                z = chord(h) - r if h <= y else h / y * (162 - r + charge) - 162
                total[s] += exp(z * (L if z >= 0 else D(".6931471805599453")))
    assert 1.10 * 10000 < 2**14
    print(
        profile,
        [(s, ceil(100 * upbits(ln(total[s] * D("1.10")))) / 100) for s in slopes],
        flush=True,
    )


if __name__ == "__main__":
    certificate([1, 1, 1], [300, 400, 450, 500, 525, 540, 550, 560, 575, 600])
    certificate([4, "1.5", ".75"], [200, 250, 275, 300, 310, 320, 325, 330, 335, 350])

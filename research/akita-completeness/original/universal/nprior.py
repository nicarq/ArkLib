from ntilt import PROFILES
from nweighted import (
    Counter,
    D,
    L,
    cache,
    ceil,
    chw,
    dtrace,
    exp,
    ln,
    logd,
    root,
    spec,
    weight,
)
from nweighted import make as oldmake


@cache
def lower(t, m):
    r = 1 - 4760 * t - D("1e-24")
    return ln(1 / r) + m * m * t / r


@cache
def middle(t, m, k, b, mu, v):
    r = 1 - (4760 * k + m * m) * t - D("1e-24")
    c = D("Infinity")
    if r > 0:
        x = (D(114) * D(b)) ** 2 * t / r
        c = ln(1 / r) + ln(
            1 + root(x) * exp(x) * (D("1.773") + min(D("1.773"), 2 * root(x)))
        )
    if v:
        r = 1 - v * t - D("1e-24")
        if r > 0:
            c = min(c, ln(1 / r) + (m + 114 * D(mu)) ** 2 * t / r)
    assert c.is_finite()
    return c


def make(a):
    a = tuple(map(D, a))
    _, endpoint = oldmake(a)

    def w(i):
        j = (3 * i + 2) % 512
        return a[0 if j < 80 else 1 if j < 240 else 2]

    def hist(l, h):
        return Counter(w(i) for i in range(l, h))

    def W(l, h):
        return weight(hist(l, h))

    raw = Counter()
    for i in range(15808, 29888, 128):
        if i // 1024 not in range(24, 29):
            raw[tuple(sorted(hist(i, i + 128).items()))] += 1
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

    @cache
    def zcounts(d, skip=False):
        return Counter(
            w(48 * c + 16 * d + i)
            for c in range(256)
            if (129 <= c <= 140) == skip
            for i in range(16)
        )

    bad = sum(weight(zcounts(d, True)) for d in (0, 1))
    wc = Counter(max(w(48 * c + 32 + i) for i in range(16)) for c in range(256))
    wh = weight(zcounts(2) + zcounts(2, True))
    t = D("0.000001") / ymax
    rawX = ceil(
        (
            122
            + sum(
                D(44 * n * 3300)
                / (3 * 106260)
                * (
                    4 * (exp(3 * t * u * 106260) - 1)
                    + 12 * (exp(6 * t * u * 106260) - 1)
                )
                for u, n in wc.items()
            )
        )
        / t
    )
    X = 66 * 28 * 106260 * weight(wc) + rawX
    W0 = 3584 * 44 * weight(wc)
    R2 = 44 * 16 * 416 * sum(n * u * u for u, n in wc.items())
    rawtrace = ceil(128 * (D("5.5") * W0 + root(122 * 11 * 256 * R2 / 2)))
    T = 66 * 224 * 16 * 128 * wh + rawtrace
    highnum = 224 * wh
    geom = Counter(
        max(w(48 * c + i), w(48 * c + i + 16))
        for c in range(256)
        if not 129 <= c <= 140
        for i in range(16)
    )
    et = (
        weight(geom) * 224 * D("50.191")
        + root(115 * 31 * 416 * 128**2 * sum(u * u * n for u, n in geom.items()) / 2)
        + 14336 * bad
    )
    highcost = [
        (
            b,
            highnum
            * max(0, max(b * t * t - (256 * t - 136) ** 2 for t in range(1, 9))),
        )
        for b in range(35000, 65001, 250)
    ]

    @cache
    def choices(d, k, b, mu, v, affected, m):
        h = zcounts(d, affected)
        r = 192 if not d and affected else 48 if affected else 16
        denom = 4760 if not d else max(4760 * k + m * m, v)
        out = []
        for j in range(1, 100):
            t = D(j) / (denom * 100 * ymax * r)
            y = sum(
                n
                * (middle(r * t * u, m, k, b, mu, v) if d else lower(r * t * u, m))
                / r
                for u, n in h.items()
            )
            out.append((t, y))
        return out

    @cache
    def prior(i):
        grades = [
            (45, 2, "1.291", ".893", 16605),
            (100, 4, "1.212", ".968", 26356),
            (180, 8, "1.325", "1.056", 48299),
        ]
        p = (i + 4) * L
        h = D(int(min(D(".99"), 1 - D("1.5") / (p + 3)) * 10**6)) / 10**6
        chord = T * ln(1 / (1 - h)) / 2
        rr = rawX
        native = 67 * 224 * 16 * 128 * wh
        if X > rr and T > native:
            x = 1 - h * rr / X - D("1e-24")
            chord = min(
                chord,
                (
                    (T - native) * ln(1 / x) * X / rr
                    + native * ln((x + D("2e-24")) / (1 - h)) * X / (X - rr)
                )
                / 2
                + D("1e-9"),
            )
        y = (chord + p * X) * D(".525") / h
        high = min((y + c) / b for b, c in highcost)
        fextra = 2 * sum(
            n * chw(dict(c), spec, ymax * 5000 * 40, p + 13 * L, 40)
            for c, n in raw.items()
        )

        def plane(d, affected):
            def one(options, offset):
                return max(
                    min(
                        (p + (cost + offset) * L + D(".001") + y) / t
                        for t, y in choices(d, *options, affected, m)
                    )
                    for cost, m in [(1, 57), (7, 17)]
                )

            if affected:
                return one((8, "1.51", 0, 0), 0)
            if d == 0:
                return one(grades[0][1:], 0)
            bound = []
            for g, k, b, mu, v in grades:
                offset = {45: 2, 100: -33, 180: -88}[g]
                bound.append(one((k, b, mu, v), offset))
                if i + 13 <= g:
                    break
            return max(bound)

        reg = plane(0, False) + plane(1, False)
        mix = min(1432804 * bad, 2 * (plane(0, True) + plane(1, True)))
        return (
            ceil(fextra + 2 * reg + 2 * fs),
            ceil(fo + mix + 112 * high),
            ceil(ft + 224 * (et + high)),
            ceil(224 * (means * 56 + rare * 14336 + binary * 224 + bad * 14336 + high)),
        )

    return prior, cache(endpoint)


@cache
def params(idx):
    return make(PROFILES[idx])


if __name__ == "__main__":
    for idx in range(2):
        p, e = params(idx)
        for i in (2, 6, 12, 20, 30, 40, 60, 80, 110, 140):
            a, b, t, v = p(i)
            c, u = e(i)
            print(
                idx,
                i,
                *[round(x / 1e9, 3) for x in (a, b, c, t + u, v + u, a + b + c)],
                flush=True,
            )
